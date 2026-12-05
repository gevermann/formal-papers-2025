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

public import Papers.arxiv_2504_11976.LiteratureRules
public import Papers.arxiv_2504_11976.TetrahedronRules
public import Papers.arxiv_2504_11976.TetrahedronP2Rules
public import Papers.arxiv_2504_11976.TaylorZero
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Tetrahedral Master $C^3$ Error Bound, Five-Tetrahedra Mesh, and 3D Variance Rates

Formalizes the remaining three-dimensional tetrahedral results from Jamie M. Taylor and David
Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural Networks* (`arXiv:2504.11976`),
proved under standard Lean axioms:

1. **Master-element uniform error bounds (Proposition A.1 in 3D, lines 1242–1276)**:
   - Exact diameter `diam_refTetrahedron` ($2\sqrt{2}$) and `p1Tet_master_error_bound` ($C^2(T)$
     bound with constant $64 / 3$) for `p1TetRule` via Proposition B.1.
   - `p2Tet_master_error_bound`: uniform $C^3(T)$ error bound for `p2TetRule` with explicit
     constant $8\sqrt{3}/5$, cancelling the $1 / \|x\|^2$ weight singularity via degree-2 Taylor
     expansion at zero (`taylorMvPolyZero`), plus `p2TetRule_not_forall_isExactOrder_three`
     witnessing failure of universal order-3 exactness.
2. **Five-tetrahedra Kuhn/Coxeter cube partition (Section 6.3, lines 746, 761–822)**:
   - Public `symmCubeFiveTet` partition of `[-1, 1]^3` with condition number $\kappa \le 2$ and
     diameter $\le 2\sqrt{2}$, and `fiveTetUnitCubeElem` on `[0, 1]^3` matching the central
     tetrahedron $\{p_1, p_2, p_3, p_4\}$ (volume $1 / 3$) and four complement corner tetrahedra
     swapping one $p_i$ with $\bar{p}_i$ (volume $1 / 6$).
3. **Uniform $5 m^3$ tetrahedral mesh and global error/variance bounds (Section 6.3, 7.3)**:
   - `tetMeshElem m hm` decomposing `(0, 1)^3` / `[0, 1]^3` into `5 * m^3` affine elements with
     uniform condition number $\le 2$, diameter $\le \sqrt{2} / m$, and volume $\le 1 / (3 m^3)$.
   - `p1Tet_mesh_error_and_variance`: $O(N^{-2/3})$ uniform error and $O(N^{-7/3})$ variance for
     $P_1^{\mathrm{tet}}$ ($p = 1, d = 3$).
   - `p2Tet_mesh_error_and_variance` and `p2Tet_mesh_variance_neg_eight_thirds`: $O(N^{-1})$
     uniform error and $O(N^{-3})$ variance (implying the printed $O(N^{-8/3})$ bound at
     line 733 for all $N \ge 1$) for $P_2^{\mathrm{tet}}$ ($p = 2, d = 3$), plus
     `tetMesh_m3_quadrature_points` for the Section 7.3 $m = 3$ mesh ($135$ tetrahedra and
     $1,755$ quadrature points).

## Source correspondence

`UnbiasedLossV9.tex`:
* Proposition A.1 in 3D (`\label{subsecUnifEstimatesP2}`, lines 1242–1276):
  `p2Tet_master_error_bound`, `p2TetRule_not_forall_isExactOrder_three`.
* Kuhn/Coxeter five-tetrahedra cube partition (`\label{subsub.p2.3d}`, line 746;
  `\label{subfigTetrahedraMesh}`, lines 761–822): `symmCornerElem`, `symmCubeFiveTet`,
  `kuhnVertex`, `kuhnComplement`, `fiveTetUnitCubeElem`, `fiveTetUnitCubeElem_regions_convexHull`.
* Uniform $5 m^3$ mesh, $P_1^{\mathrm{tet}}$/$P_2^{\mathrm{tet}}$ global convergence rates
  (lines 731–734, 743), and Section 7.3 (`\label{subsec_3D_DRM}`, line 1075): `tetMeshElem`,
  `p1Tet_mesh_error_and_variance`, `p2Tet_mesh_error_and_variance`,
  `p2Tet_mesh_variance_neg_eight_thirds`, `tetMesh_m3_quadrature_points`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory Quadrature
open scoped BigOperators Topology ContDiff ENNReal ProbabilityTheory Matrix

local notation3 "E³" => EuclideanSpace ℝ (Fin 3)

private def vec3 (x y z : ℝ) : E³ := WithLp.toLp 2 ![x, y, z]

@[simp] private lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] private lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] private lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

private lemma ext_fin3 {x y : E³} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_eq_coords (x : E³) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma volume_linearEq_eq_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (d : ℝ) :
    volume {y : E³ | a * y 0 + b * y 1 + c * y 2 = d} = 0 := by
  let n : E³ := vec3 a b c
  have hn : n ≠ 0 := fun hn0 ↦ by
    have h0 : a = 0 := by simpa [n] using congrArg (· 0) hn0
    have h1 : b = 0 := by simpa [n] using congrArg (· 1) hn0
    have h2 : c = 0 := by simpa [n] using congrArg (· 2) hn0
    rcases h with h | h | h <;> exact h (by assumption)
  let L : E³ →L[ℝ] ℝ := innerSL ℝ n
  have hker_ne : LinearMap.ker L.toLinearMap ≠ ⊤ := fun htop ↦ by
    have h0 : inner ℝ n n = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    exact hn (inner_self_eq_zero.mp h0)
  let y₀ : E³ := (d / ‖n‖ ^ 2) • n
  have hpre : {y : E³ | a * y 0 + b * y 1 + c * y 2 = d} =
      (fun y : E³ ↦ -y₀ + y) ⁻¹' (LinearMap.ker L.toLinearMap : Set E³) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
    change a * y 0 + b * y 1 + c * y 2 = d ↔ inner ℝ n (-y₀ + y) = 0
    have hn_norm : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    rw [inner_add_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ d hn_norm]
    have hinn : inner ℝ n y = a * y 0 + b * y 1 + c * y 2 := by
      simp [n, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
    rw [hinn]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hpre, measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hker_ne

private lemma volume_coord_eq_zero (i : Fin 3) (c : ℝ) : volume {y : E³ | y i = c} = 0 := by
  fin_cases i
  · exact (show {y : E³ | y 0 = c} = {y : E³ | 1 * y 0 + 0 * y 1 + 0 * y 2 = c} by
      ext y; simp) ▸ volume_linearEq_eq_zero (by norm_num) c
  · exact (show {y : E³ | y 1 = c} = {y : E³ | 0 * y 0 + 1 * y 1 + 0 * y 2 = c} by
      ext y; simp) ▸ volume_linearEq_eq_zero (by norm_num) c
  · exact (show {y : E³ | y 2 = c} = {y : E³ | 0 * y 0 + 0 * y 1 + 1 * y 2 = c} by
      ext y; simp) ▸ volume_linearEq_eq_zero (by norm_num) c

private lemma affineMap_of_elem_region_convexHull {d : ℕ} (A : Quadrature.AffineElement d)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    A.region (convexHull ℝ s) = convexHull ℝ (A.toMap '' s) := by
  let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := A.toMap
      linear := A.linear.toLinearMap
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, Quadrature.AffineElement.toMap_apply, map_add]
        exact add_left_comm _ _ _ }
  exact AffineMap.image_convexHull f s

/-! ### 1. Master-Element Uniform Error Bounds (Proposition A.1 in 3D) -/

private lemma diam_convexHull_four_le {v₀ v₁ v₂ v₃ : E³} {r : ℝ} (hr : 0 ≤ r)
    (h01 : dist v₀ v₁ ≤ r) (h02 : dist v₀ v₂ ≤ r) (h03 : dist v₀ v₃ ≤ r)
    (h12 : dist v₁ v₂ ≤ r) (h13 : dist v₁ v₃ ≤ r) (h23 : dist v₂ v₃ ≤ r) :
    Metric.diam (convexHull ℝ ({v₀, v₁, v₂, v₃} : Set E³)) ≤ r := by
  have hsub : ∀ v ∈ ({v₀, v₁, v₂, v₃} : Set E³),
      convexHull ℝ ({v₀, v₁, v₂, v₃} : Set E³) ⊆ Metric.closedBall v r := fun v hv ↦ by
    refine convexHull_min (fun w hw ↦ ?_) (convex_closedBall v r)
    rw [Metric.mem_closedBall]
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | simp [hr] | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
        rwa [dist_comm]
  refine Metric.diam_le_of_forall_dist_le hr fun x hx y hy ↦ Metric.mem_closedBall.mp ?_
  refine (convexHull_min (fun v hv ↦ ?_) (convex_closedBall y r)) hx
  rw [Metric.mem_closedBall, dist_comm]
  exact Metric.mem_closedBall.mp (hsub v hv hy)

/-- Exact Euclidean diameter $\mathrm{diam}(T) = 2\sqrt{2}$ of `refTetrahedron`. -/
@[simp] theorem diam_refTetrahedron : Metric.diam refTetrahedron = 2 * Real.sqrt 2 := by
  have hsq8 : ∀ {a b : E³}, ‖a - b‖ ^ 2 = 8 → dist a b = 2 * Real.sqrt 2 := fun h ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), h, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have d01 : dist tetVertex0 tetVertex1 = 2 * Real.sqrt 2 :=
    hsq8 (by rw [norm_sq_eq_coords]; simp; norm_num)
  have hle : Metric.diam refTetrahedron ≤ 2 * Real.sqrt 2 := by
    rw [refTetrahedron_def]
    refine diam_convexHull_four_le (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      exact (hsq8 (by rw [norm_sq_eq_coords]; simp; norm_num)).le
  have hv0 : tetVertex0 ∈ refTetrahedron := refTetrahedron_def ▸ subset_convexHull ℝ _ (by simp)
  have hv1 : tetVertex1 ∈ refTetrahedron := refTetrahedron_def ▸ subset_convexHull ℝ _ (by simp)
  exact le_antisymm hle (d01 ▸ Metric.dist_le_diam_of_mem isBounded_refTetrahedron hv0 hv1)

/-- Probability measure `p1TetMeasure` on 4-point 3D rules induced by uniform sampling on
`refTetrahedron` along `p1TetRule`. -/
def p1TetMeasure : Measure (Quadrature.QuadratureRule 3 4) :=
  (ProbabilityTheory.cond volume refTetrahedron).map p1TetRule

theorem p1TetMeasure_def :
    p1TetMeasure = (ProbabilityTheory.cond volume refTetrahedron).map p1TetRule := by rfl

/-- `p1TetMeasure` is a probability measure. -/
instance instIsProbabilityMeasureP1TetMeasure : IsProbabilityMeasure p1TetMeasure := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume refTetrahedron) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (by rw [volume_refTetrahedron]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      (by rw [volume_refTetrahedron]; exact ENNReal.ofReal_ne_top)
  exact ⟨by rw [p1TetMeasure_def, Measure.map_apply measurable_p1TetRule .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Stochastic order 1 of `p1TetMeasure` on `refTetrahedron`. -/
theorem isStochasticOrder_p1TetMeasure :
    Quadrature.IsStochasticOrder p1TetMeasure refTetrahedron 1 :=
  isStochasticOrder_map_p1TetRule_one _

/-- Unbiasedness of `p1TetMeasure` on `refTetrahedron`. -/
theorem isUnbiasedRule_p1TetMeasure : Quadrature.IsUnbiasedRule p1TetMeasure refTetrahedron :=
  isUnbiasedRule_map_p1TetRule

/-- Uniform $C^2(T)$ master-element error bound for `p1TetRule` on `refTetrahedron`, obtained via
Proposition B.1 (`prop_appendixB1_master_error_bound`). -/
theorem p1Tet_master_error_bound {x : E³} (hx : x ∈ refTetrahedron) {f : E³ → ℝ}
    (hf : ContDiffOn ℝ 2 f refTetrahedron) :
    |(p1TetRule x).eval f - ∫ y in refTetrahedron, f y| ≤
      (64 / 3 : ℝ) * Quadrature.derivSupNormOn refTetrahedron 2 f := by
  have hB1 := prop_appendixB1_master_error_bound convex_refTetrahedron isBounded_refTetrahedron
    interior_refTetrahedron_nonempty measurableSet_refTetrahedron
    (closure_refTetrahedron.symm ▸ supportedIn_p1TetRule hx) (hasNonnegWeights_p1TetRule x)
    (isExactOrder_p1TetRule_one x) (closure_refTetrahedron.symm ▸ hf)
  rw [closure_refTetrahedron, volume_refTetrahedron_toReal, diam_refTetrahedron,
    show (2 * Real.sqrt 2) ^ (1 + 1) = 8 by
      rw [show (1 + 1 : ℕ) = 2 by rfl, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] at hB1
  exact hB1.trans_eq (by ring)

/-- **Proposition A.1 in 3D (`UnbiasedLossV9.tex:1242-1276`)**: uniform $C^3(T)$ master-element
error bound for `p2TetRule x` ($x \in T \setminus \{0\}$) with explicit constant $8\sqrt{3}/5$,
cancelling the $1 / \|x\|^2$ weight singularity via degree-2 Taylor expansion at $0$. -/
theorem p2Tet_master_error_bound {x : E³} (hx0 : x ≠ 0) (hx : x ∈ refTetrahedron) {f : E³ → ℝ}
    (hf : ContDiffOn ℝ 3 f refTetrahedron) :
    |(p2TetRule x).eval f - ∫ y in refTetrahedron, f y| ≤
      (8 * Real.sqrt 3 / 5) * Quadrature.derivSupNormOn refTetrahedron 3 f := by
  let P := taylorMvPolyZero 2 refTetrahedron f
  let R : E³ → ℝ := fun y ↦ f y - Quadrature.evalMvPoly P y
  let M : ℝ := Quadrature.derivSupNormOn refTetrahedron 3 f
  have hM : 0 ≤ M := Quadrature.derivSupNormOn_nonneg refTetrahedron 3 f
  have hU : UniqueDiffOn ℝ refTetrahedron :=
    uniqueDiffOn_convex convex_refTetrahedron interior_refTetrahedron_nonempty
  have h0 : (0 : E³) ∈ refTetrahedron := interior_subset zero_mem_interior_refTetrahedron
  have hf_int : IntegrableOn f refTetrahedron volume :=
    hf.continuousOn.integrableOn_compact isCompact_refTetrahedron
  have hP_int : IntegrableOn (Quadrature.evalMvPoly P) refTetrahedron volume :=
    (Quadrature.continuous_evalMvPoly P).continuousOn.integrableOn_compact isCompact_refTetrahedron
  have hP_exact : (p2TetRule x).eval (Quadrature.evalMvPoly P) =
      ∫ y in refTetrahedron, Quadrature.evalMvPoly P y :=
    isExactOrder_p2TetRule_two hx0 P (totalDegree_taylorMvPolyZero_le 2 refTetrahedron f)
  have herr : (p2TetRule x).eval f - ∫ y in refTetrahedron, f y =
      (p2TetRule x).eval R - ∫ y in refTetrahedron, R y := by
    linarith [(p2TetRule x).eval_sub f (Quadrature.evalMvPoly P), integral_sub hf_int hP_int,
      hP_exact]
  have hR0 : R 0 = 0 := by simp [R, P, evalMvPoly_taylorMvPolyZero_zero]
  have hR_le : ∀ y ∈ refTetrahedron, |R y| ≤ M / 6 * ‖y‖ ^ 3 := fun y hy ↦ by
    have hb := abs_sub_evalMvPoly_taylorMvPolyZero_le isCompact_refTetrahedron
      convex_refTetrahedron hU hf h0 hy
    simpa [R, P, M, Nat.factorial] using hb
  have h_eval_R : (p2TetRule x).eval R = p2TetWeight x * ∑ g : Fin 12, R (tetGroupIso g x) := by
    rw [p2TetRule_eval, hR0]; ring
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx_le : ‖x‖ ≤ Real.sqrt 3 := norm_le_sqrt_three_of_mem_refTetrahedron hx
  have hsum_R : |∑ g : Fin 12, R (tetGroupIso g x)| ≤ 2 * M * ‖x‖ ^ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ g ∈ (Finset.univ : Finset (Fin 12)),
        |R (tetGroupIso g x)| ≤ M / 6 * ‖x‖ ^ 3 := fun g _ ↦ by
      have hg_mem : tetGroupIso g x ∈ refTetrahedron :=
        tetGroupIso_image_refTetrahedron g ▸ Set.mem_image_of_mem _ hx
      simpa [(tetGroupIso g).norm_map x] using hR_le _ hg_mem
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hQ_bound : |(p2TetRule x).eval R| ≤ (4 * Real.sqrt 3 / 15) * M := by
    rw [h_eval_R, abs_mul, abs_of_nonneg (p2TetWeight_nonneg x)]
    have h2 : p2TetWeight x * (2 * M * ‖x‖ ^ 3) = (4 / 15 : ℝ) * ‖x‖ * M := by
      rw [p2TetWeight_def]; field_simp [hnorm_pos.ne']; ring
    have h3 : (4 / 15 : ℝ) * ‖x‖ * M ≤ (4 * Real.sqrt 3 / 15) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM
    exact (mul_le_mul_of_nonneg_left hsum_R (p2TetWeight_nonneg x)).trans (h2.symm ▸ h3)
  have hInt_bound : |∫ y in refTetrahedron, R y| ≤ (4 * Real.sqrt 3 / 3) * M := by
    have hR_point : ∀ y ∈ refTetrahedron, ‖R y‖ ≤ (Real.sqrt 3 / 2) * M := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      have hy3 : ‖y‖ ^ 3 ≤ 3 * Real.sqrt 3 := by
        have hs : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
          rw [pow_succ', Real.sq_sqrt (by norm_num)]; ring
        exact hs ▸ pow_le_pow_left₀ (norm_nonneg y) (norm_le_sqrt_three_of_mem_refTetrahedron hy) 3
      exact (hR_le y hy).trans ((mul_le_mul_of_nonneg_left hy3 (by positivity)).trans_eq (by ring))
    have hmono := setIntegral_mono_on (hf_int.sub hP_int).norm
      (integrableOn_const (C := (Real.sqrt 3 / 2) * M) isBounded_refTetrahedron.measure_lt_top.ne)
      measurableSet_refTetrahedron hR_point
    refine (norm_integral_le_integral_norm R).trans (hmono.trans_eq ?_)
    rw [setIntegral_const, Measure.real, volume_refTetrahedron_toReal, smul_eq_mul]; ring
  exact herr ▸ (abs_sub _ _).trans ((add_le_add hQ_bound hInt_bound).trans_eq (by ring))

/-! ### 2. Five-Tetrahedra Kuhn/Coxeter Decomposition of $[-1, 1]^3$ and $[0, 1]^3$ -/

/-- Composition `B ∘ A` of affine quadrature elements `B` and `A`. -/
def tetAffineComp {d : ℕ} (B A : Quadrature.AffineElement d) : Quadrature.AffineElement d where
  linear := A.linear.trans B.linear
  shift := B.shift + B.linear A.shift
  det_pos := by
    change 0 < LinearMap.det (B.linear.toLinearMap.comp A.linear.toLinearMap)
    rw [LinearMap.det_comp]; exact mul_pos B.det_pos A.det_pos

theorem tetAffineComp_def {d : ℕ} (B A : Quadrature.AffineElement d) :
    tetAffineComp B A =
      ⟨A.linear.trans B.linear, B.shift + B.linear A.shift, by
        change 0 < LinearMap.det (B.linear.toLinearMap.comp A.linear.toLinearMap)
        rw [LinearMap.det_comp]; exact mul_pos B.det_pos A.det_pos⟩ := by rfl

theorem tetAffineComp_toMap {d : ℕ} (B A : Quadrature.AffineElement d)
    (z : EuclideanSpace ℝ (Fin d)) :
    (tetAffineComp B A).toMap z = B.toMap (A.toMap z) := by
  simp [tetAffineComp, Quadrature.AffineElement.toMap_apply, add_assoc]

@[simp] theorem tetAffineComp_det {d : ℕ} (B A : Quadrature.AffineElement d) :
    (tetAffineComp B A).det = B.det * A.det :=
  LinearMap.det_comp B.linear.toLinearMap A.linear.toLinearMap

theorem tetAffineComp_region {d : ℕ} (B A : Quadrature.AffineElement d)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) :
    (tetAffineComp B A).region Ω₀ = B.toMap '' (A.region Ω₀) := by
  ext y
  simp only [Quadrature.AffineElement.region_def, Set.mem_image, tetAffineComp_toMap]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨A.toMap z, ⟨z, hz, rfl⟩, h⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h⟩⟩

private lemma aeDisjoint_image_affineElement {d : ℕ} (A : Quadrature.AffineElement d)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (h : AEDisjoint volume S₁ S₂) :
    AEDisjoint volume (A.toMap '' S₁) (A.toMap '' S₂) := by
  change volume (A.toMap '' S₁ ∩ A.toMap '' S₂) = 0
  have hinj : Function.Injective A.toMap := by
    rw [← A.coe_toHomeomorph]; exact A.toHomeomorph.injective
  rw [← Set.image_inter hinj]
  change volume (A.region (S₁ ∩ S₂)) = 0
  rw [A.volume_region, show volume (S₁ ∩ S₂) = 0 from h, mul_zero]

private lemma condNumber_tetAffineComp_scaled {d : ℕ} {s : ℝ} (hs : 0 < s)
    (sh : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hsh : ∀ x, sh x = s • x) (hsh_symm : ∀ x, sh.symm x = s⁻¹ • x)
    (shift : EuclideanSpace ℝ (Fin d)) (hdet : 0 < LinearMap.det sh.toLinearMap)
    (A : Quadrature.AffineElement d) :
    (tetAffineComp ⟨sh, shift, hdet⟩ A).condNumber = A.condNumber := by
  let B : Quadrature.AffineElement d := ⟨sh, shift, hdet⟩
  let E := EuclideanSpace ℝ (Fin d)
  have h1 : ‖((tetAffineComp B A).linear : E →L[ℝ] E)‖ = s * ‖(A.linear : E →L[ℝ] E)‖ := by
    rw [show ((tetAffineComp B A).linear : E →L[ℝ] E) = s • (A.linear : E →L[ℝ] E) from by
      ext x i; simp [tetAffineComp, B, hsh], norm_smul, Real.norm_of_nonneg hs.le]
  have h2 : ‖((tetAffineComp B A).linear.symm : E →L[ℝ] E)‖ =
      s⁻¹ * ‖(A.linear.symm : E →L[ℝ] E)‖ := by
    rw [show ((tetAffineComp B A).linear.symm : E →L[ℝ] E) =
        s⁻¹ • (A.linear.symm : E →L[ℝ] E) from by
      ext x i; simp [tetAffineComp, B, hsh_symm], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  rw [Quadrature.AffineElement.condNumber_def, Quadrature.AffineElement.condNumber_def, h1, h2]
  calc _ = (s * s⁻¹) * (‖(A.linear : E →L[ℝ] E)‖ * ‖(A.linear.symm : E →L[ℝ] E)‖) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hs.ne', one_mul]

private lemma kleinDiag_diag (k : Fin 4) (i : Fin 3) :
    kleinDiagMatrices k i i = match k, i with
      | 0, _ => 1
      | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => -1
      | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1
      | 3, 0 => -1 | 3, 1 => 1 | 3, 2 => -1 := by
  rw [kleinDiagMatrices_def]; fin_cases k <;> fin_cases i <;> simp

private lemma det_kleinIsometry (k : Fin 4) :
    LinearMap.det (kleinIsometry k).toLinearMap = 1 := by
  let eb := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix eb.toBasis]
  have hM : LinearMap.toMatrix eb.toBasis eb.toBasis (kleinIsometry k).toLinearMap =
      kleinDiagMatrices k := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    change eb.repr (kleinIsometry k (eb j)) i = kleinDiagMatrices k i j
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      kleinIsometry_apply_coord, kleinDiagMatrices_def]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
  rw [hM, det_kleinDiagMatrices]

private lemma kleinIsometry_involutive (k : Fin 4) (x : E³) :
    kleinIsometry k (kleinIsometry k x) = x := by
  ext i; rw [kleinIsometry_apply_coord, kleinIsometry_apply_coord, kleinDiag_diag]
  fin_cases k <;> fin_cases i <;> simp

private lemma kleinIsometry_zero_apply (x : E³) : kleinIsometry 0 x = x := by
  ext i; rw [kleinIsometry_apply_coord, kleinDiag_diag]; fin_cases i <;> simp

private lemma kleinIsometry_mem_symmCube_iff (k : Fin 4) (y : E³) :
    kleinIsometry k y ∈ Quadrature.symmCube 3 ↔ y ∈ Quadrature.symmCube 3 := by
  simp only [Quadrature.mem_symmCube_iff, Set.mem_Icc, kleinIsometry_apply_coord]
  refine forall_congr' fun i ↦ ?_
  rw [kleinDiag_diag]
  fin_cases k <;> fin_cases i <;> dsimp <;>
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma kleinIsometry_preimage_refTetrahedron (k : Fin 4) :
    kleinIsometry k ⁻¹' refTetrahedron = refTetrahedron := by
  ext x; rw [Set.mem_preimage]; constructor
  · intro hx
    have hmem : kleinIsometry k (kleinIsometry k x) ∈ kleinIsometry k '' refTetrahedron :=
      Set.mem_image_of_mem _ hx
    rwa [kleinIsometry_involutive, kleinIsometry_image_refTetrahedron] at hmem
  · intro hx
    exact (kleinIsometry_image_refTetrahedron k ▸ Set.mem_image_of_mem _ hx)

/-- Affine element induced by a Klein four-group rotation `kleinIsometry k`. -/
def kleinAffineElem (k : Fin 4) : Quadrature.AffineElement 3 where
  linear := (kleinIsometry k).toContinuousLinearEquiv
  shift := 0
  det_pos := by
    change 0 < LinearMap.det (kleinIsometry k).toLinearMap
    rw [det_kleinIsometry]; exact zero_lt_one

theorem kleinAffineElem_def (k : Fin 4) :
    kleinAffineElem k = ⟨(kleinIsometry k).toContinuousLinearEquiv, 0, by
      change 0 < LinearMap.det (kleinIsometry k).toLinearMap
      rw [det_kleinIsometry]; exact zero_lt_one⟩ := by rfl

theorem kleinAffineElem_toMap (k : Fin 4) (z : E³) :
    (kleinAffineElem k).toMap z = kleinIsometry k z := by
  simp [kleinAffineElem, Quadrature.AffineElement.toMap_apply]

@[simp] theorem kleinAffineElem_det (k : Fin 4) : (kleinAffineElem k).det = 1 :=
  det_kleinIsometry k

private lemma condNumber_tetAffineComp_klein (k : Fin 4) (A : Quadrature.AffineElement 3) :
    (tetAffineComp (kleinAffineElem k) A).condNumber ≤ A.condNumber := by
  rw [Quadrature.AffineElement.condNumber_def, Quadrature.AffineElement.condNumber_def]
  have h1 : ‖((tetAffineComp (kleinAffineElem k) A).linear : E³ →L[ℝ] E³)‖ ≤
      ‖(A.linear : E³ →L[ℝ] E³)‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    change ‖kleinIsometry k (A.linear x)‖ ≤ _
    rw [(kleinIsometry k).norm_map]
    exact A.linear.toContinuousLinearMap.le_opNorm x
  have h2 : ‖((tetAffineComp (kleinAffineElem k) A).linear.symm : E³ →L[ℝ] E³)‖ ≤
      ‖(A.linear.symm : E³ →L[ℝ] E³)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖A.linear.symm ((kleinIsometry k).symm x)‖ ≤ _
      simpa [(kleinIsometry k).symm.norm_map] using
        A.linear.symm.toContinuousLinearMap.le_opNorm ((kleinIsometry k).symm x)
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- Matrix for the $(-1, -1, -1)$-corner simplex affine element `symmCornerElem`. -/
def symmCornerMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2], ![-1 / 2, 1 / 2, -1 / 2]]

theorem symmCornerMatrix_def :
    symmCornerMatrix =
      Matrix.of ![![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2], ![-1 / 2, 1 / 2, -1 / 2]] :=
  by rfl

@[simp] theorem det_symmCornerMatrix : symmCornerMatrix.det = 1 / 2 := by
  rw [symmCornerMatrix_def, Matrix.det_fin_three]; simp; norm_num

/-- Corner affine element mapping `refTetrahedron` onto the $(-1,-1,-1)$-corner simplex of
$[-1, 1]^3$ with determinant $1 / 2$. -/
def symmCornerElem : Quadrature.AffineElement 3 where
  linear := symmCornerMatrix.toEuclideanCLE (by rw [det_symmCornerMatrix]; norm_num)
  shift := WithLp.toLp 2 ![-1 / 2, -1 / 2, -1 / 2]
  det_pos := by rw [Matrix.det_toEuclideanCLE, det_symmCornerMatrix]; norm_num

theorem symmCornerElem_def :
    symmCornerElem =
      ⟨symmCornerMatrix.toEuclideanCLE (by rw [det_symmCornerMatrix]; norm_num),
        WithLp.toLp 2 ![-1 / 2, -1 / 2, -1 / 2],
        by rw [Matrix.det_toEuclideanCLE, det_symmCornerMatrix]; norm_num⟩ := by rfl

private lemma symmCornerElem_linear_coords (x : E³) :
    symmCornerElem.linear x 0 = (x 0 - x 1 - x 2) / 2 ∧
      symmCornerElem.linear x 1 = (-x 0 - x 1 + x 2) / 2 ∧
      symmCornerElem.linear x 2 = (-x 0 + x 1 - x 2) / 2 := by
  have hc : ∀ i : Fin 3, symmCornerElem.linear x i = ∑ j : Fin 3, symmCornerMatrix i j * x j :=
    fun i ↦ by
      change ((symmCornerMatrix.toEuclideanCLE _ : E³ →L[ℝ] E³) x) i = _
      rw [Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_apply_apply]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hc, Fin.sum_univ_three, symmCornerMatrix_def]; norm_num; ring

/-- Coordinate formulas for `symmCornerElem.toMap`. -/
theorem symmCornerElem_apply (x : E³) :
    symmCornerElem.toMap x 0 = (x 0 - x 1 - x 2 - 1) / 2 ∧
      symmCornerElem.toMap x 1 = (-x 0 - x 1 + x 2 - 1) / 2 ∧
      symmCornerElem.toMap x 2 = (-x 0 + x 1 - x 2 - 1) / 2 := by
  obtain ⟨h0, h1, h2⟩ := symmCornerElem_linear_coords x
  refine ⟨?_, ?_, ?_⟩
  · rw [Quadrature.AffineElement.toMap_apply, PiLp.add_apply, h0]
    change -1 / 2 + _ = _; ring
  · rw [Quadrature.AffineElement.toMap_apply, PiLp.add_apply, h1]
    change -1 / 2 + _ = _; ring
  · rw [Quadrature.AffineElement.toMap_apply, PiLp.add_apply, h2]
    change -1 / 2 + _ = _; ring

/-- Determinant of `symmCornerElem` equals $1 / 2$. -/
@[simp] theorem symmCornerElem_det : symmCornerElem.det = 1 / 2 := by
  change LinearMap.det (symmCornerMatrix.toEuclideanCLE _ : E³ →ₗ[ℝ] E³) = 1 / 2
  rw [Matrix.det_toEuclideanCLE, det_symmCornerMatrix]

private lemma symmCornerElem_linear_norm_sq (x : E³) :
    4 * ‖symmCornerElem.linear x‖ ^ 2 = 4 * ‖x‖ ^ 2 - (x 0 + x 1 + x 2) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := symmCornerElem_linear_coords x
  rw [norm_sq_eq_coords, norm_sq_eq_coords, h0, h1, h2]; ring

/-- Condition number of `symmCornerElem` is at most $2$. -/
theorem symmCornerElem_condNumber_le : symmCornerElem.condNumber ≤ 2 := by
  rw [Quadrature.AffineElement.condNumber_def]
  have h1 : ‖(symmCornerElem.linear : E³ →L[ℝ] E³)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      have hid := symmCornerElem_linear_norm_sq x
      change ‖symmCornerElem.linear x‖ ≤ 1 * ‖x‖
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp
        (by nlinarith [sq_nonneg (x 0 + x 1 + x 2)])
  have h2 : ‖(symmCornerElem.linear.symm : E³ →L[ℝ] E³)‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ by
      let x := symmCornerElem.linear.symm y
      have hxy : symmCornerElem.linear x = y := symmCornerElem.linear.apply_symm_apply y
      have hid := symmCornerElem_linear_norm_sq x; rw [hxy] at hid
      have hdiff : 4 * ‖y‖ ^ 2 - ‖x‖ ^ 2 = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 :=
        by rw [hid, norm_sq_eq_coords]; ring
      change ‖x‖ ≤ 2 * ‖y‖
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        (by linarith [show 0 ≤ (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 by positivity])
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (by norm_num)

private lemma mem_symmCornerElem_region_iff {y : E³} :
    y ∈ symmCornerElem.region refTetrahedron ↔
      y ∈ Quadrature.symmCube 3 ∧ 1 ≤ -y 0 - y 1 - y 2 := by
  rw [Quadrature.AffineElement.region_def]; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, h2⟩ := symmCornerElem_apply x
    rcases mem_refTetrahedron_iff.mp hx with ⟨hx1, hx2, hx3, hx4⟩
    have hc0 : symmCornerElem.toMap x 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc1 : symmCornerElem.toMap x 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc2 : symmCornerElem.toMap x 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨fun i ↦ ?_, by linarith⟩
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  · rintro ⟨hy_cube, hy_sum⟩
    have hy0 := hy_cube 0; have hy1 := hy_cube 1; have hy2 := hy_cube 2
    rw [Set.mem_Icc] at hy0 hy1 hy2
    let x := vec3 (-1 - y 1 - y 2) (-1 - y 0 - y 1) (-1 - y 0 - y 2)
    refine ⟨x, mem_refTetrahedron_iff.mpr ⟨by simp [x]; linarith, by simp [x]; linarith,
      by simp [x]; linarith, by simp [x]; linarith⟩, ?_⟩
    obtain ⟨h0, h1, h2⟩ := symmCornerElem_apply x
    simp only [x, vec3_zero, vec3_one, vec3_two] at h0 h1 h2
    exact ext_fin3 (by linarith) (by linarith) (by linarith)

/-- Standard five-tetrahedra partition of `Quadrature.symmCube 3 = [-1, 1]^3` into one central
tetrahedron (`refTetrahedron`) and four corner tetrahedra mapped from `refTetrahedron`. -/
def symmCubeFiveTet : Fin 5 → Quadrature.AffineElement 3
  | 0 => kleinAffineElem 0
  | 1 => symmCornerElem
  | 2 => tetAffineComp (kleinAffineElem 2) symmCornerElem
  | 3 => tetAffineComp (kleinAffineElem 3) symmCornerElem
  | 4 => tetAffineComp (kleinAffineElem 1) symmCornerElem

theorem symmCubeFiveTet_def (j : Fin 5) :
    symmCubeFiveTet j = match j with
      | 0 => kleinAffineElem 0
      | 1 => symmCornerElem
      | 2 => tetAffineComp (kleinAffineElem 2) symmCornerElem
      | 3 => tetAffineComp (kleinAffineElem 3) symmCornerElem
      | 4 => tetAffineComp (kleinAffineElem 1) symmCornerElem := by
  fin_cases j <;> rfl

/-- Exact half-space descriptions of the five regions in `symmCubeFiveTet`. -/
theorem symmCubeFiveTet_regions :
    (symmCubeFiveTet 0).region refTetrahedron = refTetrahedron ∧
      (symmCubeFiveTet 1).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ -y 0 - y 1 - y 2} ∧
      (symmCubeFiveTet 2).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ y 0 + y 1 - y 2} ∧
      (symmCubeFiveTet 3).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ y 0 - y 1 + y 2} ∧
      (symmCubeFiveTet 4).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ -y 0 + y 1 + y 2} := by
  have himg : ∀ (k : Fin 4) (y : E³),
      y ∈ (tetAffineComp (kleinAffineElem k) symmCornerElem).region refTetrahedron ↔
        y ∈ Quadrature.symmCube 3 ∧
          1 ≤ -kleinIsometry k y 0 - kleinIsometry k y 1 - kleinIsometry k y 2 := fun k y ↦ by
    rw [tetAffineComp_region]; simp only [kleinAffineElem_toMap, Set.mem_image]
    have heq : (∃ z ∈ symmCornerElem.region refTetrahedron, kleinIsometry k z = y) ↔
        kleinIsometry k y ∈ symmCornerElem.region refTetrahedron :=
      ⟨fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, kleinIsometry_involutive],
        fun hy ↦ ⟨kleinIsometry k y, hy, kleinIsometry_involutive k y⟩⟩
    rw [heq, mem_symmCornerElem_region_iff, kleinIsometry_mem_symmCube_iff]
  refine ⟨?_, Set.ext fun _ ↦ mem_symmCornerElem_region_iff, ?_, ?_, ?_⟩
  · ext y; rw [symmCubeFiveTet_def, Quadrature.AffineElement.region_def]
    simp only [Set.mem_image, kleinAffineElem_toMap, kleinIsometry_zero_apply, exists_eq_right]
  all_goals
    ext y; rw [symmCubeFiveTet_def]; refine (himg _ y).trans (and_congr_right fun _ ↦ ?_)
    rw [kleinIsometry_apply_coord, kleinIsometry_apply_coord, kleinIsometry_apply_coord,
      kleinDiag_diag, kleinDiag_diag, kleinDiag_diag]; dsimp; ring_nf

/-- The five regions of `symmCubeFiveTet` cover `Quadrature.symmCube 3`. -/
theorem symmCubeFiveTet_iUnion :
    (⋃ m : Fin 5, (symmCubeFiveTet m).region refTetrahedron) = Quadrature.symmCube 3 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := symmCubeFiveTet_regions
  ext y; simp only [Set.mem_iUnion]; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨m, hm⟩; fin_cases m
    · exact refTetrahedron_subset_symmCube (h0 ▸ hm)
    · exact (h1 ▸ hm).1
    · exact (h2 ▸ hm).1
    · exact (h3 ▸ hm).1
    · exact (h4 ▸ hm).1
  · by_cases ha : 1 ≤ -y 0 - y 1 - y 2
    · exact ⟨1, h1.symm ▸ ⟨hy, ha⟩⟩
    · by_cases hb : 1 ≤ y 0 + y 1 - y 2
      · exact ⟨2, h2.symm ▸ ⟨hy, hb⟩⟩
      · by_cases hc : 1 ≤ y 0 - y 1 + y 2
        · exact ⟨3, h3.symm ▸ ⟨hy, hc⟩⟩
        · by_cases hd : 1 ≤ -y 0 + y 1 + y 2
          · exact ⟨4, h4.symm ▸ ⟨hy, hd⟩⟩
          · exact ⟨0, h0.symm ▸ mem_refTetrahedron_iff.mpr
              ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- The five regions of `symmCubeFiveTet` are pairwise `AEDisjoint` for Lebesgue measure. -/
theorem symmCubeFiveTet_aeDisjoint :
    Pairwise fun m n : Fin 5 ↦ AEDisjoint volume
      ((symmCubeFiveTet m).region refTetrahedron)
      ((symmCubeFiveTet n).region refTetrahedron) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := symmCubeFiveTet_regions
  let P1 : Set E³ := {y | -1 * y 0 + -1 * y 1 + -1 * y 2 = 1}
  let P2 : Set E³ := {y | 1 * y 0 + 1 * y 1 + -1 * y 2 = 1}
  let P3 : Set E³ := {y | 1 * y 0 + -1 * y 1 + 1 * y 2 = 1}
  let P4 : Set E³ := {y | -1 * y 0 + 1 * y 1 + 1 * y 2 = 1}
  have hp_null : volume (P1 ∪ P2 ∪ P3 ∪ P4) = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (volume_linearEq_eq_zero (by norm_num) 1) (volume_linearEq_eq_zero (by norm_num) 1))
      (volume_linearEq_eq_zero (by norm_num) 1)) (volume_linearEq_eq_zero (by norm_num) 1)
  intro m n hmn
  refine measure_mono_null (fun y ⟨hym, hyn⟩ ↦ ?_) hp_null
  have hy_cube : y ∈ Quadrature.symmCube 3 :=
    symmCubeFiveTet_iUnion ▸ Set.mem_iUnion.mpr ⟨m, hym⟩
  have c0 := (hy_cube 0).1; have c0' := (hy_cube 0).2
  have c1 := (hy_cube 1).1; have c1' := (hy_cube 1).2
  have c2 := (hy_cube 2).1; have c2' := (hy_cube 2).2
  have hfin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  simp only [P1, P2, P3, P4, Set.mem_union, Set.mem_ofPred_eq]
  rcases hfin5 m with rfl | rfl | rfl | rfl | rfl <;>
    rcases hfin5 n with rfl | rfl | rfl | rfl | rfl <;>
    try exact absurd rfl hmn
  all_goals
    simp only [h0, h1, h2, h3, h4, mem_refTetrahedron_iff, Set.mem_sep_iff] at hym hyn
    first
    | exact Or.inl (Or.inl (Or.inl (by linarith)))
    | exact Or.inl (Or.inl (Or.inr (by linarith)))
    | exact Or.inl (Or.inr (by linarith))
    | exact Or.inr (by linarith)

/-- Determinants of `symmCubeFiveTet`: $1$ for the central element and $1 / 2$ for the four
corners. -/
@[simp] theorem symmCubeFiveTet_det :
    (symmCubeFiveTet 0).det = 1 ∧ (symmCubeFiveTet 1).det = 1 / 2 ∧
      (symmCubeFiveTet 2).det = 1 / 2 ∧ (symmCubeFiveTet 3).det = 1 / 2 ∧
      (symmCubeFiveTet 4).det = 1 / 2 := by
  simp [symmCubeFiveTet_def]

/-- Order-2 sharpness witness for `p2TetRule`: `p2TetRule x` does not satisfy polynomial exactness
of order 3 uniformly over $x \in T \setminus \{0\}$, witnessed on $y_0 y_1 y_2$ at
$x = (1/2, 1/2, 1/2)$ where `(p2TetRule x).eval = 4 / 15` while `∫_T y_0 y_1 y_2 = 8 / 45`. -/
theorem p2TetRule_not_forall_isExactOrder_three :
    ¬ ∀ x ∈ refTetrahedron, x ≠ 0 → (p2TetRule x).IsExactOrder refTetrahedron 3 := by
  intro hall
  let x₂ : E³ := vec3 (1 / 2) (1 / 2) (1 / 2)
  have hx₂_mem : x₂ ∈ refTetrahedron := by rw [mem_refTetrahedron_iff]; simp [x₂]; norm_num
  have hx₂_ne : x₂ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : E³ ↦ z 0) h; simp [x₂] at this
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  have hdeg : P.totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans
      ((add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_X 2).le).trans ?_)
    have h0 := MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 3)
    have h1 := MvPolynomial.totalDegree_X (R := ℝ) (1 : Fin 3)
    omega
  have heq₂ := hall x₂ hx₂_mem hx₂_ne P hdeg
  have hP_eval : Quadrature.evalMvPoly P = fun y : E³ ↦ y 0 * y 1 * y 2 := by
    ext y; simp [P, Quadrature.evalMvPoly_def]
  rw [hP_eval] at heq₂
  have hvertex_prod : ∀ g : Fin 12,
      tetGroupIso g tetVertex0 0 * tetGroupIso g tetVertex0 1 * tetGroupIso g tetVertex0 2 =
        1 := fun g ↦ by
    let w := tetGroupIso g tetVertex0
    have hw_mem : w ∈ refTetrahedron :=
      tetGroupIso_image_refTetrahedron g ▸ Set.mem_image_of_mem _
        (refTetrahedron_def ▸ subset_convexHull ℝ _ (by simp))
    have hw_norm : ‖w‖ ^ 2 = 3 := by
      dsimp only [w]; rw [(tetGroupIso g).norm_map, norm_sq_eq_coords]; simp; norm_num
    have hw_cube := refTetrahedron_subset_symmCube hw_mem
    have hle : ∀ i : Fin 3, w i ^ 2 ≤ 1 := fun i ↦ by nlinarith [(hw_cube i).1, (hw_cube i).2]
    rw [norm_sq_eq_coords] at hw_norm
    have hs0 : w 0 = 1 ∨ w 0 = -1 := sq_eq_one_iff.mp (by linarith [hle 0, hle 1, hle 2])
    have hs1 : w 1 = 1 ∨ w 1 = -1 := sq_eq_one_iff.mp (by linarith [hle 0, hle 1, hle 2])
    have hs2 : w 2 = 1 ∨ w 2 = -1 := sq_eq_one_iff.mp (by linarith [hle 0, hle 1, hle 2])
    rcases mem_refTetrahedron_iff.mp hw_mem with ⟨f1, f2, f3, f4⟩
    rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
      (rw [h0, h1, h2] at f1 f2 f3 f4 ⊢; first | (norm_num; done) | linarith)
  have hval₂ : (p2TetRule x₂).eval (fun y : E³ ↦ y 0 * y 1 * y 2) = 4 / 15 := by
    have hnorm : ‖x₂‖ ^ 2 = 3 / 4 := by rw [norm_sq_eq_coords]; simp [x₂]; norm_num
    have h2x : (2 : ℝ) • x₂ = tetVertex0 :=
      ext_fin3 (by simp [x₂]) (by simp [x₂]) (by simp [x₂])
    have hterm : ∀ g : Fin 12,
        tetGroupIso g x₂ 0 * tetGroupIso g x₂ 1 * tetGroupIso g x₂ 2 = 1 / 8 := fun g ↦ by
      have hw : (2 : ℝ) • tetGroupIso g x₂ = tetGroupIso g tetVertex0 := by rw [← map_smul, h2x]
      have hc : ∀ i : Fin 3, tetGroupIso g x₂ i = tetGroupIso g tetVertex0 i / 2 := fun i ↦ by
        have := congrArg (fun z : E³ ↦ z i) hw
        simp only [PiLp.smul_apply, smul_eq_mul] at this; linarith
      rw [hc 0, hc 1, hc 2]; linarith [hvertex_prod g]
    rw [p2TetRule_eval, p2TetWeight_def, hnorm]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hint_cube : ∫ y in Quadrature.symmCube 3, y 0 * y 1 * y 2 = 0 := by
    let R0 : E³ ≃ₗᵢ[ℝ] E³ :=
      { toFun := fun y ↦ vec3 (-y 0) (y 1) (y 2)
        map_add' := fun _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp)
        map_smul' := fun _ _ ↦ ext_fin3 (by simp) (by simp) (by simp)
        invFun := fun y ↦ vec3 (-y 0) (y 1) (y 2)
        left_inv := fun y ↦ ext_fin3 (by simp) (by simp) (by simp)
        right_inv := fun y ↦ ext_fin3 (by simp) (by simp) (by simp)
        norm_map' := fun y ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_coords, norm_sq_eq_coords]
          simp }
    have hpre : R0 ⁻¹' Quadrature.symmCube 3 = Quadrature.symmCube 3 := by
      ext y; simp only [Set.mem_preimage, Quadrature.mem_symmCube_iff]
      refine forall_congr' fun i ↦ ?_
      fin_cases i
      · change (-y 0 ∈ Set.Icc (-1 : ℝ) 1) ↔ (y 0 ∈ Set.Icc (-1 : ℝ) 1)
        simp only [Set.mem_Icc]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      · exact Iff.rfl
      · exact Iff.rfl
    have hmp : MeasurePreserving R0 (volume.restrict (Quadrature.symmCube 3))
        (volume.restrict (Quadrature.symmCube 3)) := by
      simpa [hpre] using R0.measurePreserving.restrict_preimage_emb
        R0.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Quadrature.symmCube 3)
    have heq := hmp.integral_comp R0.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y : E³ ↦ y 0 * y 1 * y 2)
    have hneg : (fun y : E³ ↦ R0 y 0 * R0 y 1 * R0 y 2) = fun y ↦ -(y 0 * y 1 * y 2) := by
      ext y; simp [R0]
    rw [hneg, integral_neg] at heq; linarith
  have hint_tet : ∫ y in refTetrahedron, y 0 * y 1 * y 2 = 8 / 45 := by
    have hf_cube : IntegrableOn (fun y : E³ ↦ y 0 * y 1 * y 2) (Quadrature.symmCube 3) volume :=
      ((((EuclideanSpace.proj 0).continuous.mul (EuclideanSpace.proj 1).continuous).mul
        (EuclideanSpace.proj 2).continuous).continuousOn).integrableOn_compact
        (Quadrature.isCompact_symmCube 3)
    have hmeas : ∀ m : Fin 5, NullMeasurableSet
        ((symmCubeFiveTet m).region refTetrahedron) volume := fun m ↦
      ((symmCubeFiveTet m).measurableSet_region measurableSet_refTetrahedron).nullMeasurableSet
    have hsum := integral_iUnion_ae hmeas symmCubeFiveTet_aeDisjoint
      (symmCubeFiveTet_iUnion.symm ▸ hf_cube)
    rw [symmCubeFiveTet_iUnion, hint_cube, tsum_fintype] at hsum
    simp_rw [(symmCubeFiveTet _).setIntegral_region] at hsum
    rw [Fin.sum_univ_five] at hsum
    obtain ⟨d0, d1, d2, d3, d4⟩ := symmCubeFiveTet_det
    rw [d0, d1, d2, d3, d4] at hsum
    have h_id : ∫ z in refTetrahedron,
        (symmCubeFiveTet 0).toMap z 0 * (symmCubeFiveTet 0).toMap z 1 *
          (symmCubeFiveTet 0).toMap z 2 = ∫ z in refTetrahedron, z 0 * z 1 * z 2 :=
      setIntegral_congr_fun measurableSet_refTetrahedron fun z _ ↦ by
        rw [symmCubeFiveTet_def]; simp only [kleinAffineElem_toMap, kleinIsometry_zero_apply]
    have h_ck : ∀ j : Fin 4,
        (∫ z in refTetrahedron,
          (tetAffineComp (kleinAffineElem j) symmCornerElem).toMap z 0 *
            (tetAffineComp (kleinAffineElem j) symmCornerElem).toMap z 1 *
            (tetAffineComp (kleinAffineElem j) symmCornerElem).toMap z 2) =
          ∫ z in refTetrahedron,
            symmCornerElem.toMap z 0 * symmCornerElem.toMap z 1 * symmCornerElem.toMap z 2 :=
      fun j ↦ setIntegral_congr_fun measurableSet_refTetrahedron fun z _ ↦ by
        simp only [tetAffineComp_toMap, kleinAffineElem_toMap, kleinIsometry_apply_coord,
          kleinDiag_diag]
        fin_cases j <;> dsimp <;> ring
    have h_corner_avg : (∫ z in refTetrahedron,
        symmCornerElem.toMap z 0 * symmCornerElem.toMap z 1 * symmCornerElem.toMap z 2) =
        (1 / 4 : ℝ) * (∫ z in refTetrahedron, z 0 * z 1 * z 2) - 2 / 15 := by
      let g : E³ → ℝ := fun z ↦
        symmCornerElem.toMap z 0 * symmCornerElem.toMap z 1 * symmCornerElem.toMap z 2
      have hcoord : ∀ i : Fin 3, Continuous (fun z : E³ ↦ symmCornerElem.toMap z i) := fun i ↦
        (EuclideanSpace.proj i).continuous.comp symmCornerElem.continuous_toMap
      have hg_int : IntegrableOn g refTetrahedron volume :=
        (((hcoord 0).mul (hcoord 1)).mul (hcoord 2)).continuousOn.integrableOn_compact
          isCompact_refTetrahedron
      have hmp : ∀ k : Fin 4, MeasurePreserving (kleinIsometry k)
          (volume.restrict refTetrahedron) (volume.restrict refTetrahedron) := fun k ↦ by
        simpa [kleinIsometry_preimage_refTetrahedron k] using
          (kleinIsometry k).measurePreserving.restrict_preimage_emb
            (kleinIsometry k).toHomeomorph.toMeasurableEquiv.measurableEmbedding refTetrahedron
      have hgk : ∀ k : Fin 4, (∫ z in refTetrahedron, g (kleinIsometry k z)) =
          ∫ z in refTetrahedron, g z := fun k ↦
        (hmp k).integral_comp (kleinIsometry k).toHomeomorph.toMeasurableEquiv.measurableEmbedding g
      have hint_gk : ∀ k : Fin 4,
          IntegrableOn (fun z ↦ g (kleinIsometry k z)) refTetrahedron volume := fun k ↦
        ((hmp k).integrable_comp_emb
          (kleinIsometry k).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hg_int
      have havg_fun : (fun z : E³ ↦ g z + g (kleinIsometry 1 z) + g (kleinIsometry 2 z) +
          g (kleinIsometry 3 z)) = fun z ↦
          z 0 * z 1 * z 2 + (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) - 1 / 2 := by
        ext z
        obtain ⟨a0, a1, a2⟩ := symmCornerElem_apply z
        obtain ⟨b0, b1, b2⟩ := symmCornerElem_apply (kleinIsometry 1 z)
        obtain ⟨c0, c1, c2⟩ := symmCornerElem_apply (kleinIsometry 2 z)
        obtain ⟨d0, d1, d2⟩ := symmCornerElem_apply (kleinIsometry 3 z)
        dsimp only [g]
        rw [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]
        simp only [kleinIsometry_apply_coord, kleinDiag_diag]; ring
      have hint_z : ∀ g' : E³ → ℝ, Continuous g' → IntegrableOn g' refTetrahedron volume :=
        fun _ hg' ↦ hg'.continuousOn.integrableOn_compact isCompact_refTetrahedron
      have hc : ∀ i : Fin 3, Continuous (fun z : E³ ↦ z i) :=
        fun i ↦ (EuclideanSpace.proj i).continuous
      have h4 : 4 * (∫ z in refTetrahedron, g z) =
          (∫ z in refTetrahedron, z 0 * z 1 * z 2) - 8 / 15 := by
        calc 4 * (∫ z in refTetrahedron, g z)
            = ∑ k : Fin 4, ∫ z in refTetrahedron, g (kleinIsometry k z) := by
              simp_rw [hgk, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          _ = ∫ z in refTetrahedron, ∑ k : Fin 4, g (kleinIsometry k z) :=
              (integral_finsetSum Finset.univ fun k _ ↦ hint_gk k).symm
          _ = ∫ z in refTetrahedron,
                z 0 * z 1 * z 2 + (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) - 1 / 2 := by
              refine setIntegral_congr_fun measurableSet_refTetrahedron fun z _ ↦ ?_
              rw [Fin.sum_univ_four, kleinIsometry_zero_apply]
              exact congrFun havg_fun z
          _ = (∫ z in refTetrahedron, z 0 * z 1 * z 2) +
                (1 / 2 : ℝ) * ((∫ z in refTetrahedron, z 0 ^ 2) +
                  (∫ z in refTetrahedron, z 1 ^ 2) + (∫ z in refTetrahedron, z 2 ^ 2)) -
                ∫ _ in refTetrahedron, (1 / 2 : ℝ) := by
              rw [integral_sub (hint_z _ (by fun_prop)) (hint_z _ continuous_const),
                integral_add (hint_z _ (by fun_prop)) (hint_z _ (by fun_prop)),
                integral_const_mul,
                integral_add (hint_z _ (by fun_prop)) (hint_z _ (by fun_prop)),
                integral_add (hint_z _ (by fun_prop)) (hint_z _ (by fun_prop))]
          _ = (∫ z in refTetrahedron, z 0 * z 1 * z 2) - 8 / 15 := by
              rw [setIntegral_sq_coord_refTetrahedron 0, setIntegral_sq_coord_refTetrahedron 1,
                setIntegral_sq_coord_refTetrahedron 2, setIntegral_const, Measure.real,
                volume_refTetrahedron_toReal, smul_eq_mul]; ring
      linarith
    rw [h_id] at hsum
    simp only [symmCubeFiveTet_def] at hsum
    rw [h_ck 2, h_ck 3, h_ck 1, h_corner_avg] at hsum
    linarith
  rw [hval₂, hint_tet] at heq₂; norm_num at heq₂

/-- Uniform condition number bound `(symmCubeFiveTet j).condNumber ≤ 2`. -/
theorem symmCubeFiveTet_condNumber_le (j : Fin 5) : (symmCubeFiveTet j).condNumber ≤ 2 := by
  fin_cases j
  · rw [symmCubeFiveTet_def, Quadrature.AffineElement.condNumber_def]
    have h1 : ‖((kleinAffineElem 0).linear : E³ →L[ℝ] E³)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        change ‖kleinIsometry 0 x‖ ≤ 1 * ‖x‖; rw [(kleinIsometry 0).norm_map, one_mul]
    have h2 : ‖((kleinAffineElem 0).linear.symm : E³ →L[ℝ] E³)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        change ‖(kleinIsometry 0).symm x‖ ≤ 1 * ‖x‖
        rw [(kleinIsometry 0).symm.norm_map, one_mul]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num : (1 : ℝ) * 1 ≤ 2)
  · exact symmCornerElem_condNumber_le
  all_goals exact (condNumber_tetAffineComp_klein _ _).trans symmCornerElem_condNumber_le

private lemma symmCornerElem_tetVertices :
    symmCornerElem.toMap tetVertex0 = vec3 (-1) (-1) (-1) ∧
      symmCornerElem.toMap tetVertex1 = vec3 (-1) 1 (-1) ∧
      symmCornerElem.toMap tetVertex2 = vec3 (-1) (-1) 1 ∧
      symmCornerElem.toMap tetVertex3 = vec3 1 (-1) (-1) := by
  have hm (x : E³) := symmCornerElem_apply x
  refine ⟨ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_⟩ <;>
    (first | rw [(hm _).1] | rw [(hm _).2.1] | rw [(hm _).2.2]) <;>
    (simp only [tetVertex0_apply_zero, tetVertex0_apply_one, tetVertex0_apply_two,
      tetVertex1_apply_zero, tetVertex1_apply_one, tetVertex1_apply_two,
      tetVertex2_apply_zero, tetVertex2_apply_one, tetVertex2_apply_two,
      tetVertex3_apply_zero, tetVertex3_apply_one, tetVertex3_apply_two,
      vec3_zero, vec3_one, vec3_two]; norm_num)

/-- Uniform diameter bound `Metric.diam ((symmCubeFiveTet j).region refTetrahedron) ≤ 2 * √2`. -/
theorem symmCubeFiveTet_diam_le (j : Fin 5) :
    Metric.diam ((symmCubeFiveTet j).region refTetrahedron) ≤ 2 * Real.sqrt 2 := by
  have hcorner : Metric.diam (symmCornerElem.region refTetrahedron) ≤ 2 * Real.sqrt 2 := by
    rw [refTetrahedron_def, affineMap_of_elem_region_convexHull]
    obtain ⟨hv0, hv1, hv2, hv3⟩ := symmCornerElem_tetVertices
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      hv0, hv1, hv2, hv3]
    have hsq_le : ∀ {a b : E³}, ‖a - b‖ ^ 2 ≤ 8 → dist a b ≤ 2 * Real.sqrt 2 := fun h ↦ by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt h).trans_eq (by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)])
    refine diam_convexHull_four_le (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      exact hsq_le (by rw [norm_sq_eq_coords]; simp; norm_num)
  have hlie_diam : ∀ k : Fin 4,
      Metric.diam ((tetAffineComp (kleinAffineElem k) symmCornerElem).region refTetrahedron) ≤
        2 * Real.sqrt 2 := fun k ↦ by
    rw [tetAffineComp_region]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
    rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
    rw [kleinAffineElem_toMap, kleinAffineElem_toMap, (kleinIsometry k).dist_map]
    exact (Metric.dist_le_diam_of_mem
      (symmCornerElem.isBounded_region isBounded_refTetrahedron) hx hy).trans hcorner
  fin_cases j
  · simp [symmCubeFiveTet_regions.1]
  · exact hcorner
  all_goals exact hlie_diam _

/-- Kuhn/Coxeter central vertices $p_1 = (1,1,1)$, $p_2 = (0,0,1)$, $p_3 = (0,1,0)$,
$p_4 = (1,0,0)$ on $[0, 1]^3$ (`UnbiasedLossV9.tex:746`). -/
def kuhnVertex : Fin 4 → E³
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![0, 0, 1]
  | 2 => WithLp.toLp 2 ![0, 1, 0]
  | 3 => WithLp.toLp 2 ![1, 0, 0]

theorem kuhnVertex_def (i : Fin 4) :
    kuhnVertex i = match i with
      | 0 => WithLp.toLp 2 ![1, 1, 1]
      | 1 => WithLp.toLp 2 ![0, 0, 1]
      | 2 => WithLp.toLp 2 ![0, 1, 0]
      | 3 => WithLp.toLp 2 ![1, 0, 0] := by
  fin_cases i <;> rfl

/-- Complement vertices $\bar{p}_i = (1, 1, 1) - p_i$ obtained by swapping $0$ and $1$
(`UnbiasedLossV9.tex:746`). -/
def kuhnComplement (i : Fin 4) : E³ :=
  WithLp.toLp 2 (fun c : Fin 3 ↦ 1 - kuhnVertex i c)

theorem kuhnComplement_def (i : Fin 4) :
    kuhnComplement i = WithLp.toLp 2 (fun c : Fin 3 ↦ 1 - kuhnVertex i c) := by rfl

@[simp] theorem kuhnComplement_zero : kuhnComplement 0 = WithLp.toLp 2 ![0, 0, 0] := by
  ext c; fin_cases c <;> simp [kuhnComplement_def, kuhnVertex_def]
@[simp] theorem kuhnComplement_one : kuhnComplement 1 = WithLp.toLp 2 ![1, 1, 0] := by
  ext c; fin_cases c <;> simp [kuhnComplement_def, kuhnVertex_def]
@[simp] theorem kuhnComplement_two : kuhnComplement 2 = WithLp.toLp 2 ![1, 0, 1] := by
  ext c; fin_cases c <;> simp [kuhnComplement_def, kuhnVertex_def]
@[simp] theorem kuhnComplement_three : kuhnComplement 3 = WithLp.toLp 2 ![0, 1, 1] := by
  ext c; fin_cases c <;> simp [kuhnComplement_def, kuhnVertex_def]

/-- The five-tetrahedra partition of `[0, 1]^3` obtained by pushing forward `symmCubeFiveTet`
along the half-scale affine map $z \mapsto \frac{1}{2} z + (\frac{1}{2}, \frac{1}{2},
\frac{1}{2})$ (`unitGridElem 1 one_pos (fun _ ↦ 0)`). -/
def fiveTetUnitCubeElem (j : Fin 5) : Quadrature.AffineElement 3 :=
  tetAffineComp (unitGridElem 1 one_pos (fun _ ↦ 0)) (symmCubeFiveTet j)

theorem fiveTetUnitCubeElem_def (j : Fin 5) :
    fiveTetUnitCubeElem j =
      tetAffineComp (unitGridElem 1 one_pos (fun _ ↦ 0)) (symmCubeFiveTet j) := by rfl

@[simp] theorem fiveTetUnitCubeElem_det_zero : (fiveTetUnitCubeElem 0).det = 1 / 8 := by
  rw [fiveTetUnitCubeElem_def, tetAffineComp_det, unitGridElem_det, symmCubeFiveTet_det.1]
  norm_num

@[simp] theorem fiveTetUnitCubeElem_det_corner {j : Fin 5} (hj : j ≠ 0) :
    (fiveTetUnitCubeElem j).det = 1 / 16 := by
  rw [fiveTetUnitCubeElem_def, tetAffineComp_det, unitGridElem_det]
  fin_cases j
  · exact absurd rfl hj
  all_goals (simp [symmCubeFiveTet_det]; norm_num)

/-- **Exact convex-hull correspondence (`UnbiasedLossV9.tex:746`)**: `fiveTetUnitCubeElem` maps
`refTetrahedron` onto the central simplex $\mathrm{conv}\{p_1, p_2, p_3, p_4\}$ and the four
corner simplices replacing $p_i$ by $\bar{p}_i$. -/
theorem fiveTetUnitCubeElem_regions_convexHull :
    (fiveTetUnitCubeElem 0).region refTetrahedron =
        convexHull ℝ {kuhnVertex 0, kuhnVertex 1, kuhnVertex 2, kuhnVertex 3} ∧
      (fiveTetUnitCubeElem 1).region refTetrahedron =
        convexHull ℝ {kuhnComplement 0, kuhnVertex 1, kuhnVertex 2, kuhnVertex 3} ∧
      (fiveTetUnitCubeElem 2).region refTetrahedron =
        convexHull ℝ {kuhnVertex 0, kuhnComplement 1, kuhnVertex 2, kuhnVertex 3} ∧
      (fiveTetUnitCubeElem 3).region refTetrahedron =
        convexHull ℝ {kuhnVertex 0, kuhnVertex 1, kuhnComplement 2, kuhnVertex 3} ∧
      (fiveTetUnitCubeElem 4).region refTetrahedron =
        convexHull ℝ {kuhnVertex 0, kuhnVertex 1, kuhnVertex 2, kuhnComplement 3} := by
  have hpush : ∀ j : Fin 5, (fiveTetUnitCubeElem j).region refTetrahedron =
      convexHull ℝ ((fiveTetUnitCubeElem j).toMap ''
        {tetVertex0, tetVertex1, tetVertex2, tetVertex3}) := fun j ↦ by
    rw [refTetrahedron_def, affineMap_of_elem_region_convexHull]
  have hgrid : ∀ z : E³, ∀ c : Fin 3,
      (unitGridElem 1 one_pos (fun _ ↦ 0)).toMap z c = (z c + 1) / 2 := fun z c ↦ by
    rw [unitGridElem_toMap]; simp; ring
  have hcorner : ∀ (k : Fin 4) (v : E³) (c : Fin 3),
      (unitGridElem 1 one_pos (fun _ ↦ 0)).toMap
          ((tetAffineComp (kleinAffineElem k) symmCornerElem).toMap v) c =
        (kleinDiagMatrices k c c * symmCornerElem.toMap v c + 1) / 2 := fun k v c ↦ by
    rw [hgrid, tetAffineComp_toMap, kleinAffineElem_toMap, kleinIsometry_apply_coord]
  obtain ⟨sv0, sv1, sv2, sv3⟩ := symmCornerElem_tetVertices
  have h0v : (fiveTetUnitCubeElem 0).toMap tetVertex0 = kuhnVertex 0 ∧
      (fiveTetUnitCubeElem 0).toMap tetVertex1 = kuhnVertex 1 ∧
      (fiveTetUnitCubeElem 0).toMap tetVertex2 = kuhnVertex 2 ∧
      (fiveTetUnitCubeElem 0).toMap tetVertex3 = kuhnVertex 3 := by
    refine ⟨ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_⟩ <;>
      (rw [fiveTetUnitCubeElem_def, tetAffineComp_toMap, hgrid, symmCubeFiveTet_def,
        kleinAffineElem_toMap, kleinIsometry_zero_apply]; simp [kuhnVertex_def])
  have h1v : (fiveTetUnitCubeElem 1).toMap tetVertex0 = kuhnComplement 0 ∧
      (fiveTetUnitCubeElem 1).toMap tetVertex1 = kuhnVertex 2 ∧
      (fiveTetUnitCubeElem 1).toMap tetVertex2 = kuhnVertex 1 ∧
      (fiveTetUnitCubeElem 1).toMap tetVertex3 = kuhnVertex 3 := by
    refine ⟨ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_⟩ <;>
      (rw [fiveTetUnitCubeElem_def, tetAffineComp_toMap, hgrid, symmCubeFiveTet_def];
        (first | rw [sv0] | rw [sv1] | rw [sv2] | rw [sv3]); simp [kuhnVertex_def])
  have h2v : (fiveTetUnitCubeElem 2).toMap tetVertex0 = kuhnComplement 1 ∧
      (fiveTetUnitCubeElem 2).toMap tetVertex1 = kuhnVertex 3 ∧
      (fiveTetUnitCubeElem 2).toMap tetVertex2 = kuhnVertex 0 ∧
      (fiveTetUnitCubeElem 2).toMap tetVertex3 = kuhnVertex 2 := by
    refine ⟨ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_⟩ <;>
      (rw [fiveTetUnitCubeElem_def, tetAffineComp_toMap, symmCubeFiveTet_def, hcorner];
        (first | rw [sv0] | rw [sv1] | rw [sv2] | rw [sv3]);
        simp [kleinDiag_diag, kuhnVertex_def])
  have h3v : (fiveTetUnitCubeElem 3).toMap tetVertex0 = kuhnComplement 2 ∧
      (fiveTetUnitCubeElem 3).toMap tetVertex1 = kuhnVertex 0 ∧
      (fiveTetUnitCubeElem 3).toMap tetVertex2 = kuhnVertex 3 ∧
      (fiveTetUnitCubeElem 3).toMap tetVertex3 = kuhnVertex 1 := by
    refine ⟨ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_⟩ <;>
      (rw [fiveTetUnitCubeElem_def, tetAffineComp_toMap, symmCubeFiveTet_def, hcorner];
        (first | rw [sv0] | rw [sv1] | rw [sv2] | rw [sv3]);
        simp [kleinDiag_diag, kuhnVertex_def])
  have h4v : (fiveTetUnitCubeElem 4).toMap tetVertex0 = kuhnComplement 3 ∧
      (fiveTetUnitCubeElem 4).toMap tetVertex1 = kuhnVertex 1 ∧
      (fiveTetUnitCubeElem 4).toMap tetVertex2 = kuhnVertex 2 ∧
      (fiveTetUnitCubeElem 4).toMap tetVertex3 = kuhnVertex 0 := by
    refine ⟨ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_, ext_fin3 ?_ ?_ ?_⟩ <;>
      (rw [fiveTetUnitCubeElem_def, tetAffineComp_toMap, symmCubeFiveTet_def, hcorner];
        (first | rw [sv0] | rw [sv1] | rw [sv2] | rw [sv3]);
        simp [kleinDiag_diag, kuhnVertex_def])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hpush, Set.image_insert_eq, Set.image_singleton, h0v, h1v, h2v, h3v, h4v]
  all_goals (congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- Volumes of the five unit-cube tetrahedra: $1 / 3$ for the central element and $1 / 6$ for
each of the four corners (`UnbiasedLossV9.tex:746`). -/
theorem fiveTetUnitCubeElem_volumes :
    (volume ((fiveTetUnitCubeElem 0).region refTetrahedron)).toReal = 1 / 3 ∧
      ∀ j : Fin 5, j ≠ 0 →
        (volume ((fiveTetUnitCubeElem j).region refTetrahedron)).toReal = 1 / 6 := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [(fiveTetUnitCubeElem 0).volume_region_toReal, fiveTetUnitCubeElem_det_zero,
      volume_refTetrahedron_toReal]; norm_num
  · rw [(fiveTetUnitCubeElem j).volume_region_toReal, fiveTetUnitCubeElem_det_corner hj,
      volume_refTetrahedron_toReal]; norm_num

/-- `fiveTetUnitCubeElem` partitions `unitCube3 = [0, 1]^3` into five `AEDisjoint` tetrahedra. -/
theorem fiveTetUnitCubeElem_partition :
    (⋃ j : Fin 5, (fiveTetUnitCubeElem j).region refTetrahedron) = unitCube3 ∧
      Pairwise fun i j : Fin 5 ↦
        AEDisjoint volume ((fiveTetUnitCubeElem i).region refTetrahedron)
          ((fiveTetUnitCubeElem j).region refTetrahedron) := by
  have hreg_eq : ∀ j : Fin 5, (fiveTetUnitCubeElem j).region refTetrahedron =
      (unitGridElem 1 one_pos (fun _ ↦ 0)).toMap '' ((symmCubeFiveTet j).region refTetrahedron) :=
    fun j ↦ by rw [fiveTetUnitCubeElem_def, tetAffineComp_region]
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · simp_rw [hreg_eq]
    rw [← Set.image_iUnion, symmCubeFiveTet_iUnion]
    change (unitGridElem 1 one_pos (fun _ ↦ 0)).region (Quadrature.symmCube 3) = unitCube3
    rw [unitGridElem_region]; ext y; rw [mem_unitCube3_iff]; simp
  · simp_rw [hreg_eq]
    exact aeDisjoint_image_affineElement _ (symmCubeFiveTet_aeDisjoint hij)

/-! ### 3. Uniform $5 m^3$ Kuhn/Coxeter Tetrahedral Mesh on $[0, 1]^3$ -/

/-- Open unit cube $(0, 1)^3 \subset \mathbb{R}^3$. -/
def unitCubeOpen3 : Set E³ := {x | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1}

theorem unitCubeOpen3_def :
    unitCubeOpen3 = {x : E³ | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_unitCubeOpen3_iff {x : E³} :
    x ∈ unitCubeOpen3 ↔ ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Closure of `unitCubeOpen3` equals `unitCube3`. -/
@[simp] theorem closure_unitCubeOpen3 : closure unitCubeOpen3 = unitCube3 := by
  let e : E³ ≃ₜ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hpre : unitCubeOpen3 = e ⁻¹' Set.univ.pi (fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [unitCubeOpen3_def, e]
  have hpre_c : unitCube3 = e ⁻¹' Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; rw [mem_unitCube3_iff]
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
  rw [hpre, ← e.preimage_closure, closure_pi_set, hpre_c]
  ext x; simp [closure_Ioo zero_ne_one]

/-- Symmetric difference of `unitCubeOpen3` and `unitCube3` has Lebesgue measure zero. -/
theorem volume_symmDiff_unitCubeOpen3_unitCube3 :
    volume (symmDiff unitCubeOpen3 unitCube3) = 0 := by
  have hsub : unitCubeOpen3 ⊆ unitCube3 := fun x hx ↦
    mem_unitCube3_iff.mpr fun i ↦ Set.Ioo_subset_Icc_self (hx i)
  have hdiff : unitCube3 \ unitCubeOpen3 ⊆
      ⋃ i : Fin 3, ({x : E³ | x i = 0} ∪ {x : E³ | x i = 1}) := by
    intro x ⟨hx_c, hx_not⟩
    rw [mem_unitCube3_iff] at hx_c
    by_contra hmem
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hmem
    exact hx_not fun i ↦ ⟨lt_of_le_of_ne (hx_c i).1 (Ne.symm (hmem i).1),
      lt_of_le_of_ne (hx_c i).2 (hmem i).2⟩
  have hnull : volume (⋃ i : Fin 3, ({x : E³ | x i = 0} ∪ {x : E³ | x i = 1})) = 0 :=
    measure_iUnion_null fun i ↦
      measure_union_null (volume_coord_eq_zero i 0) (volume_coord_eq_zero i 1)
  rw [symmDiff_comm, symmDiff_of_ge hsub]
  exact measure_mono_null hdiff hnull

/-- Integrals over `unitCubeOpen3` and `unitCube3` agree. -/
theorem setIntegral_unitCubeOpen3_eq (f : E³ → ℝ) :
    ∫ x in unitCubeOpen3, f x = ∫ x in unitCube3, f x :=
  setIntegral_congr_set (measure_symmDiff_eq_zero_iff.mp volume_symmDiff_unitCubeOpen3_unitCube3)

/-- Index bijection decoding a linear element index `n : Fin (5 * m * m * m)` into a simplex
type `Fin 5` and grid cell coordinates `Fin 3 → Fin m`. -/
def tetMeshIdx (m : ℕ) (n : Fin (5 * m * m * m)) : Fin 5 × (Fin 3 → Fin m) :=
  let n1 := finProdFinEquiv.symm n
  let n2 := finProdFinEquiv.symm n1.1
  let n3 := finProdFinEquiv.symm n2.1
  (n3.1, ![n3.2, n2.2, n1.2])

theorem tetMeshIdx_def (m : ℕ) (n : Fin (5 * m * m * m)) :
    tetMeshIdx m n =
      let n1 := finProdFinEquiv.symm n
      let n2 := finProdFinEquiv.symm n1.1
      let n3 := finProdFinEquiv.symm n2.1
      (n3.1, ![n3.2, n2.2, n1.2]) := by rfl

private def tetMeshEquiv (m : ℕ) : Fin (5 * m * m * m) ≃ Fin 5 × (Fin 3 → Fin m) where
  toFun := tetMeshIdx m
  invFun p :=
    finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (p.1, p.2 0), p.2 1), p.2 2)
  left_inv n := by dsimp [tetMeshIdx]; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨j, k⟩
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · dsimp [tetMeshIdx]; simp
    · dsimp [tetMeshIdx]; fin_cases i <;> simp

/-- Element of the uniform $5 m^3$ Kuhn/Coxeter tetrahedral mesh of $[0, 1]^3$ obtained by
subdividing $[0, 1]^3$ into $m^3$ cubes of side $1 / m$ and partitioning each cube into 5
tetrahedra. -/
def tetMeshElem (m : ℕ) (hm : 0 < m) (n : Fin (5 * m * m * m)) : Quadrature.AffineElement 3 :=
  let p := tetMeshIdx m n
  tetAffineComp (unitGridElem m hm p.2) (symmCubeFiveTet p.1)

theorem tetMeshElem_def (m : ℕ) (hm : 0 < m) (n : Fin (5 * m * m * m)) :
    tetMeshElem m hm n =
      tetAffineComp (unitGridElem m hm (tetMeshIdx m n).2)
        (symmCubeFiveTet (tetMeshIdx m n).1) := by rfl

/-- Uniform condition number bound `(tetMeshElem m hm n).condNumber ≤ 2` independent of `m`. -/
theorem tetMeshElem_condNumber_le (m : ℕ) (hm : 0 < m) (n : Fin (5 * m * m * m)) :
    (tetMeshElem m hm n).condNumber ≤ 2 := by
  let p := tetMeshIdx m n
  let s : ℝ := 1 / (2 * (m : ℝ))
  have hs : 0 < s := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  rw [tetMeshElem_def, unitGridElem_def, condNumber_tetAffineComp_scaled hs (scaledShiftCLE s hs)
    (scaledShiftCLE_apply s hs) (scaledShiftCLE_symm_apply s hs) _ _ (symmCubeFiveTet p.1)]
  exact symmCubeFiveTet_condNumber_le p.1

/-- Uniform element diameter bound `Metric.diam ((tetMeshElem m hm n).region refTetrahedron) ≤
Real.sqrt 2 * (1 / m)`. -/
theorem tetMeshElem_diam_le (m : ℕ) (hm : 0 < m) (n : Fin (5 * m * m * m)) :
    Metric.diam ((tetMeshElem m hm n).region refTetrahedron) ≤ Real.sqrt 2 * (1 / (m : ℝ)) := by
  let p := tetMeshIdx m n
  let s : ℝ := 1 / (2 * (m : ℝ))
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < s := by positivity
  rw [tetMeshElem_def, tetAffineComp_region]
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
  rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
  have hsub : (unitGridElem m hm p.2).toMap x - (unitGridElem m hm p.2).toMap y = s • (x - y) := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitGridElem_toMap]
    dsimp only [s]; ring
  have hdist : dist ((unitGridElem m hm p.2).toMap x) ((unitGridElem m hm p.2).toMap y) =
      s * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hs.le]
  have hxy := (Metric.dist_le_diam_of_mem
    ((symmCubeFiveTet p.1).isBounded_region isBounded_refTetrahedron) hx hy).trans
    (symmCubeFiveTet_diam_le p.1)
  calc dist _ _ = s * dist x y := hdist
    _ ≤ s * (2 * Real.sqrt 2) := mul_le_mul_of_nonneg_left hxy hs.le
    _ = Real.sqrt 2 * (1 / (m : ℝ)) := by dsimp [s]; ring

/-- Uniform element volume bound `(volume ((tetMeshElem m hm n).region refTetrahedron)).toReal ≤
(1 / 3) * (1 / m) ^ 3`. -/
theorem tetMeshElem_vol_le (m : ℕ) (hm : 0 < m) (n : Fin (5 * m * m * m)) :
    (volume ((tetMeshElem m hm n).region refTetrahedron)).toReal ≤
      (1 / 3 : ℝ) * (1 / (m : ℝ)) ^ 3 := by
  rw [(tetMeshElem m hm n).volume_region_toReal, tetMeshElem_def, tetAffineComp_det,
    unitGridElem_det, volume_refTetrahedron_toReal]
  have hdet_le : (symmCubeFiveTet (tetMeshIdx m n).1).det ≤ 1 := by
    generalize (tetMeshIdx m n).1 = j; fin_cases j <;> simp <;> norm_num
  have hle := mul_le_mul_of_nonneg_right hdet_le
    (by positivity : 0 ≤ (1 / (2 * (m : ℝ))) ^ 3 * (8 / 3 : ℝ))
  calc (1 / (2 * (m : ℝ))) ^ 3 * (symmCubeFiveTet (tetMeshIdx m n).1).det * (8 / 3 : ℝ)
      = (symmCubeFiveTet (tetMeshIdx m n).1).det * ((1 / (2 * (m : ℝ))) ^ 3 * (8 / 3 : ℝ)) := by
        ring
    _ ≤ 1 * ((1 / (2 * (m : ℝ))) ^ 3 * (8 / 3 : ℝ)) := hle
    _ = (1 / 3 : ℝ) * (1 / (m : ℝ)) ^ 3 := by ring

/-- Every element region of `tetMeshElem m hm` is contained in `unitCube3`. -/
theorem tetMeshElem_region_subset_unitCube3 (m : ℕ) (hm : 0 < m) (n : Fin (5 * m * m * m)) :
    (tetMeshElem m hm n).region refTetrahedron ⊆ unitCube3 := by
  let p := tetMeshIdx m n
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [tetMeshElem_def, tetAffineComp_region]
  intro y ⟨x, hx, hxy⟩
  have hy_grid : y ∈ (unitGridElem m hm p.2).region (Quadrature.symmCube 3) :=
    hxy ▸ ⟨x, symmCubeFiveTet_iUnion ▸ Set.mem_iUnion.mpr ⟨p.1, hx⟩, rfl⟩
  rw [unitGridElem_region] at hy_grid
  rw [mem_unitCube3_iff]; intro i
  exact ⟨(by positivity : 0 ≤ (p.2 i : ℝ) / m).trans (hy_grid i).1,
    (hy_grid i).2.trans ((div_le_one hm_r).mpr (by exact_mod_cast (p.2 i).isLt))⟩

/-- Elements of `tetMeshElem m hm` are pairwise `AEDisjoint` for Lebesgue measure. -/
theorem tetMeshElem_aeDisjoint (m : ℕ) (hm : 0 < m) :
    Pairwise fun a b : Fin (5 * m * m * m) ↦
      AEDisjoint volume ((tetMeshElem m hm a).region refTetrahedron)
        ((tetMeshElem m hm b).region refTetrahedron) := by
  intro a b hab
  have hp_ne : tetMeshIdx m a ≠ tetMeshIdx m b := fun h ↦ hab ((tetMeshEquiv m).injective h)
  let pa := tetMeshIdx m a; let pb := tetMeshIdx m b
  by_cases hk : pa.2 = pb.2
  · have hj : pa.1 ≠ pb.1 := fun hjeq ↦ hp_ne (Prod.ext hjeq hk)
    rw [tetMeshElem_def, tetMeshElem_def, tetAffineComp_region, tetAffineComp_region]
    change AEDisjoint volume
      ((unitGridElem m hm pa.2).toMap '' ((symmCubeFiveTet pa.1).region refTetrahedron))
      ((unitGridElem m hm pb.2).toMap '' ((symmCubeFiveTet pb.1).region refTetrahedron))
    rw [← hk]; exact aeDisjoint_image_affineElement _ (symmCubeFiveTet_aeDisjoint hj)
  · have ⟨i, hi⟩ : ∃ i : Fin 3, pa.2 i ≠ pb.2 i := by
      by_contra h; push Not at h; exact hk (funext h)
    refine measure_mono_null (t := {y : E³ | y i = max (pa.2 i : ℝ) (pb.2 i) / m})
      (fun y ⟨hya, hyb⟩ ↦ ?_) (volume_coord_eq_zero i _)
    have hreg : ∀ c : Fin (5 * m * m * m), y ∈ (tetMeshElem m hm c).region refTetrahedron →
        ∀ j : Fin 3, y j ∈ Set.Icc ((tetMeshIdx m c).2 j / (m : ℝ))
          (((tetMeshIdx m c).2 j + 1) / (m : ℝ)) := fun c hc ↦ by
      rw [tetMeshElem_def, tetAffineComp_region] at hc
      rcases hc with ⟨x, hx, rfl⟩
      have hmem : (unitGridElem m hm (tetMeshIdx m c).2).toMap x ∈
          (unitGridElem m hm (tetMeshIdx m c).2).region (Quadrature.symmCube 3) :=
        ⟨x, symmCubeFiveTet_iUnion ▸ Set.mem_iUnion.mpr ⟨(tetMeshIdx m c).1, hx⟩, rfl⟩
      rwa [unitGridElem_region] at hmem
    exact unitInterval_subinterval_overlap hm hi (hreg a hya i) (hreg b hyb i)

/-- The union of all `5 * m^3` element regions of `tetMeshElem m hm` equals `unitCube3`. -/
theorem tetMeshElem_iUnion (m : ℕ) (hm : 0 < m) :
    (⋃ n : Fin (5 * m * m * m), (tetMeshElem m hm n).region refTetrahedron) = unitCube3 := by
  refine Subset.antisymm (Set.iUnion_subset (tetMeshElem_region_subset_unitCube3 m hm)) ?_
  intro y hy; rw [mem_unitCube3_iff] at hy
  choose k hky using fun i : Fin 3 ↦ unitInterval_subinterval_exists hm (hy i)
  have hy_grid : y ∈ (unitGridElem m hm k).region (Quadrature.symmCube 3) := by
    rw [unitGridElem_region]; exact hky
  rcases hy_grid with ⟨x, hx_cube, hxy⟩
  rcases Set.mem_iUnion.mp (symmCubeFiveTet_iUnion ▸ hx_cube) with ⟨j, hj⟩
  refine Set.mem_iUnion.mpr ⟨(tetMeshEquiv m).symm (j, k), ?_⟩
  have hidx : tetMeshIdx m ((tetMeshEquiv m).symm (j, k)) = (j, k) :=
    (tetMeshEquiv m).apply_symm_apply (j, k)
  rw [tetMeshElem_def, tetAffineComp_region, hidx]
  exact ⟨x, hj, hxy⟩

/-- Symmetric difference between `unitCubeOpen3` and the union of `tetMeshElem m hm` has Lebesgue
measure zero. -/
theorem tetMeshElem_symmDiff_unitCubeOpen3 (m : ℕ) (hm : 0 < m) :
    volume (symmDiff unitCubeOpen3
      (⋃ n : Fin (5 * m * m * m), (tetMeshElem m hm n).region refTetrahedron)) = 0 := by
  rw [tetMeshElem_iUnion]; exact volume_symmDiff_unitCubeOpen3_unitCube3

/-! ### 4. Global Mesh Error and Variance Bounds ($P_1^{\mathrm{tet}}$, $P_2^{\mathrm{tet}}$,
Section 7.3) -/

private lemma rpow_neg_third_bound {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) {c_num : ℝ}
    (hc_pos : 0 < c_num) (hc : (5 * J : ℝ) ≤ c_num ^ 3) :
    (1 / (m : ℝ)) ≤ c_num * ((J * (5 * m * m * m) : ℕ) : ℝ) ^ (-(1 : ℝ) / (3 : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < (J * (5 * m * m * m) : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hJ (by positivity))
  have h1 : ((J * (5 * m * m * m) : ℕ) : ℝ) ≤ (c_num * (m : ℝ)) ^ 3 := by
    rw [show ((J * (5 * m * m * m) : ℕ) : ℝ) = (5 * J : ℝ) * (m : ℝ) ^ 3 by push_cast; ring,
      mul_pow]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hm_pos.le 3)
  have hpow : ((J * (5 * m * m * m) : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ c_num * (m : ℝ) := by
    refine (Real.rpow_le_rpow hN_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hc_pos.le hm_pos.le)]; norm_num
  rw [show -(1 : ℝ) / (3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ hm_pos (Real.rpow_pos_of_pos hN_pos _)).mpr (by linarith)

private lemma ae_mem_image_of_leftInv {J : ℕ} [NeZero J] {μ : Measure E³} {A : Set E³}
    (hA_meas : MeasurableSet A) (hae : ∀ᵐ x ∂μ, x ∈ A)
    {rule : E³ → Quadrature.QuadratureRule 3 J} (hmeas : Measurable rule)
    (hnode0 : ∀ x : E³, (rule x).nodes 0 = x) :
    ∀ᵐ ξ ∂(μ.map rule), ξ ∈ rule '' A := by
  let pr0 : Quadrature.QuadratureRule 3 J → E³ := fun ξ ↦ ξ.nodes 0
  let S : Set (Quadrature.QuadratureRule 3 J) := {ξ | pr0 ξ ∈ A ∧ ξ = rule (pr0 ξ)}
  have hpr0 : Measurable pr0 :=
    (measurable_pi_apply 0).comp Quadrature.QuadratureRule.measurable_nodes
  have hS_meas : MeasurableSet S := (hA_meas.preimage hpr0).inter
    (isClosed_diagonal.measurableSet.preimage (measurable_id.prodMk (hmeas.comp hpr0)))
  have hpre : rule ⁻¹' S = A := by
    ext x; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, pr0, hnode0, and_true]
  have hae_S : ∀ᵐ ξ ∂(μ.map rule), ξ ∈ S := by
    rw [ae_iff]; change (μ.map rule) Sᶜ = 0
    rw [Measure.map_apply hmeas hS_meas.compl, Set.preimage_compl, hpre]
    exact ae_iff.mp hae
  exact hae_S.mono fun ξ ⟨hx, hξ⟩ ↦ ⟨pr0 ξ, hx, hξ.symm⟩

private lemma ae_mem_p1TetMeasure : ∀ᵐ ξ ∂p1TetMeasure, ξ ∈ p1TetRule '' refTetrahedron := by
  rw [p1TetMeasure_def]
  exact ae_mem_image_of_leftInv measurableSet_refTetrahedron
    (ProbabilityTheory.ae_cond_mem measurableSet_refTetrahedron) measurable_p1TetRule
    (fun x ↦ by simp [p1TetRule_nodes])

private lemma ae_mem_p2TetMeasure :
    ∀ᵐ ξ ∂p2TetMeasure, ξ ∈ p2TetRule '' (refTetrahedron \ {0}) := by
  have hzero : p2TetSampleMeasure ({0} : Set E³) = 0 := by
    rw [p2TetSampleMeasure_def]
    exact withDensity_absolutelyContinuous _ _
      (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le)
  have hae_x : ∀ᵐ x ∂p2TetSampleMeasure, x ∈ refTetrahedron \ ({0} : Set E³) := by
    refine ae_iff.mpr (measure_mono_null (t := refTetrahedronᶜ ∪ ({0} : Set E³))
      (fun x hx ↦ by
        by_cases hxt : x ∈ refTetrahedron
        · exact Or.inr (by_contra fun hx0 ↦ hx ⟨hxt, hx0⟩)
        · exact Or.inl hxt) (measure_union_null ?_ hzero))
    rw [p2TetSampleMeasure_def, withDensity_apply _ measurableSet_refTetrahedron.compl,
      Measure.restrict_restrict measurableSet_refTetrahedron.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  rw [p2TetMeasure_def]
  exact ae_mem_image_of_leftInv (measurableSet_refTetrahedron.diff (measurableSet_singleton 0))
    hae_x measurable_p2TetRule p2TetRule_nodes_zero

private lemma tetMesh_hNe_h {m : ℕ} (hm : 0 < m) :
    ((5 * m * m * m : ℕ) : ℝ) * (1 / (m : ℝ)) ^ 3 ≤ 5 := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  push_cast; rw [show ((5 : ℝ) * m * m * m) * (1 / (m : ℝ)) ^ 3 = 5 by field_simp [hm_r.ne']]

private lemma tetMesh_hcov (m : ℕ) (hm : 0 < m) :
    volume (symmDiff unitCube3
      (⋃ n : Fin (5 * m * m * m), (tetMeshElem m hm n).region refTetrahedron)) = 0 := by
  rw [tetMeshElem_iUnion m hm, symmDiff_self]; simp

/-- Global $O(N^{-2/3} |f|_{C^2})$ uniform error bound and $O(N^{-7/3} |f|_{C^2}^2)$ variance
for $P_1^{\mathrm{tet}}$ ($p = 1$, $J = 4$, $d = 3$) on the $5 m^3$ Kuhn/Coxeter tetrahedral mesh
of $[0, 1]^3$ (`UnbiasedLossV9.tex:743, 746`). -/
theorem p1Tet_mesh_error_and_variance {m : ℕ} (hm : 0 < m) {f : E³ → ℝ}
    (hf : ContDiffOn ℝ 2 f unitCube3) :
    (∀ z : Fin (5 * m * m * m) → E³, (∀ n, z n ∈ refTetrahedron) →
      |Quadrature.meshEval (tetMeshElem m hm) (fun n ↦ p1TetRule (z n)) f -
          ∫ x in unitCube3, f x| ≤
        (1000 / 3 : ℝ) * (((4 * (5 * m * m * m) : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) *
          Quadrature.derivSupNormOn unitCube3 2 f) ∧
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (tetMeshElem m hm) ξ f)
        (Quadrature.meshSampleMeasure p1TetMeasure (5 * m * m * m)) ≤
      (25000000 / 9 : ℝ) * (((4 * (5 * m * m * m) : ℕ) : ℝ) ^ (-(7 / 3 : ℝ))) *
        (Quadrature.derivSupNormOn unitCube3 2 f) ^ 2 := by
  let N_e : ℕ := 5 * m * m * m
  have hNe : 0 < N_e := by dsimp [N_e]; positivity
  have hsub : ∀ n : Fin N_e, (tetMeshElem m hm n).region refTetrahedron ⊆ closure unitCube3 :=
    fun n ↦ (tetMeshElem_region_subset_unitCube3 m hm n).trans subset_closure
  have hΩ_conv : Convex ℝ (closure unitCube3) := closure_unitCube3.symm ▸ convex_unitCube3
  have hf' : ContDiffOn ℝ (1 + 1) f (closure unitCube3) := closure_unitCube3.symm ▸ hf
  have hh_N : (1 / (m : ℝ)) ≤ 5 * ((4 * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (3 : ℝ)) :=
    rpow_neg_third_bound (J := 4) (by decide) hm (by norm_num) (by norm_num)
  have hCE : Quadrature.meshElementConst refTetrahedron 1 (64 / 3) 2 (1 / 3) (Real.sqrt 2) =
      8 / 3 := by
    rw [Quadrature.meshElementConst_def, volume_refTetrahedron_toReal, diam_refTetrahedron,
      show (1 + 1 : ℕ) = 2 by rfl, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hbound := prop_appendixB3_uniform_error_bound (p := 1) (C_M := 64 / 3)
      (ξ := fun n ↦ p1TetRule (z n)) (by decide) (by decide) hNe
      convex_refTetrahedron isBounded_refTetrahedron interior_refTetrahedron_nonempty
      measurableSet_refTetrahedron isBounded_unitCube3 hΩ_conv hsub
      (tetMeshElem_aeDisjoint m hm) (tetMesh_hcov m hm) (by norm_num) (by positivity)
      (by positivity) (by norm_num) (by norm_num) (tetMeshElem_diam_le m hm)
      (tetMeshElem_vol_le m hm) (tetMeshElem_condNumber_le m hm) (tetMesh_hNe_h hm) hh_N
      (fun n g hg ↦ by
        rw [closure_refTetrahedron]
        exact p1Tet_master_error_bound (hz n) (closure_refTetrahedron ▸ hg))
      hf'
    rwa [show Quadrature.meshElementConst refTetrahedron 1 (64 / 3) 2 (1 / 3) (Real.sqrt 2) *
        (5 : ℝ) ^ (1 + 2) = 1000 / 3 by rw [hCE]; norm_num,
      show -(((1 + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(2 / 3 : ℝ) by norm_num,
      closure_unitCube3] at hbound
  · have hae_master : ∀ᵐ ξ ∂p1TetMeasure, ∀ g : E³ → ℝ,
        ContDiffOn ℝ 2 g (closure refTetrahedron) →
        |ξ.eval g - ∫ z in refTetrahedron, g z| ≤
          (64 / 3 : ℝ) * Quadrature.derivSupNormOn (closure refTetrahedron) 2 g :=
      ae_mem_p1TetMeasure.mono fun _ ⟨x, hx, hEq⟩ g hg ↦ by
        rw [← hEq, closure_refTetrahedron]
        exact p1Tet_master_error_bound hx (closure_refTetrahedron ▸ hg)
    have hvar := prop_appendixB3_variance_bound (p := 1) (C_M := 64 / 3) (by decide) (by decide)
      hNe isUnbiasedRule_p1TetMeasure convex_refTetrahedron isBounded_refTetrahedron
      interior_refTetrahedron_nonempty isBounded_unitCube3 hΩ_conv hsub
      (by norm_num) (by positivity) (by positivity) (by norm_num) (by norm_num)
      (tetMeshElem_diam_le m hm) (tetMeshElem_vol_le m hm) (tetMeshElem_condNumber_le m hm)
      (tetMesh_hNe_h hm) hh_N hae_master hf'
    rwa [show (Quadrature.meshElementConst refTetrahedron 1 (64 / 3) 2 (1 / 3) (Real.sqrt 2)) ^ 2 *
        (5 : ℝ) ^ (3 + 2 * 1 + 3) = 25000000 / 9 by rw [hCE]; norm_num,
      show -1 - (((2 * 1 + 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(7 / 3 : ℝ) by norm_num,
      closure_unitCube3] at hvar

/-- Global $O(N^{-1} |f|_{C^3})$ uniform error bound and sharp $O(N^{-3} |f|_{C^3}^2)$ variance
for $P_2^{\mathrm{tet}}$ ($p = 2$, $J = 13$, $d = 3$) on the $5 m^3$ Kuhn/Coxeter tetrahedral
mesh of $[0, 1]^3$ (`UnbiasedLossV9.tex:731-734, 743`). Note that for $p = 2, d = 3$, the
Proposition B.3 exponent $-1 - (2p + 2)/d = -1 - 6/3 = -3$, which implies the printed
$O(N^{-8/3})$ bound (`p2Tet_mesh_variance_neg_eight_thirds`) since $N \ge 1$. -/
theorem p2Tet_mesh_error_and_variance {m : ℕ} (hm : 0 < m) {f : E³ → ℝ}
    (hf : ContDiffOn ℝ 3 f unitCube3) :
    (∀ z : Fin (5 * m * m * m) → E³, (∀ n, z n ∈ refTetrahedron) → (∀ n, z n ≠ 0) →
      |Quadrature.meshEval (tetMeshElem m hm) (fun n ↦ p2TetRule (z n)) f -
          ∫ x in unitCube3, f x| ≤
        (125 * Real.sqrt 3) * (((13 * (5 * m * m * m) : ℕ) : ℝ) ^ (-1 : ℝ)) *
          Quadrature.derivSupNormOn unitCube3 3 f) ∧
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (tetMeshElem m hm) ξ f)
        (Quadrature.meshSampleMeasure p2TetMeasure (5 * m * m * m)) ≤
      (1171875 : ℝ) * (((13 * (5 * m * m * m) : ℕ) : ℝ) ^ (-3 : ℝ)) *
        (Quadrature.derivSupNormOn unitCube3 3 f) ^ 2 := by
  let N_e : ℕ := 5 * m * m * m
  have hNe : 0 < N_e := by dsimp [N_e]; positivity
  have hsub : ∀ n : Fin N_e, (tetMeshElem m hm n).region refTetrahedron ⊆ closure unitCube3 :=
    fun n ↦ (tetMeshElem_region_subset_unitCube3 m hm n).trans subset_closure
  have hΩ_conv : Convex ℝ (closure unitCube3) := closure_unitCube3.symm ▸ convex_unitCube3
  have hf' : ContDiffOn ℝ (2 + 1) f (closure unitCube3) := closure_unitCube3.symm ▸ hf
  have hh_N : (1 / (m : ℝ)) ≤ 5 * ((13 * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / (3 : ℝ)) :=
    rpow_neg_third_bound (J := 13) (by decide) hm (by norm_num) (by norm_num)
  have hCE : Quadrature.meshElementConst refTetrahedron 2 (8 * Real.sqrt 3 / 5) 2 (1 / 3)
      (Real.sqrt 2) = Real.sqrt 3 / 5 := by
    rw [Quadrature.meshElementConst_def, volume_refTetrahedron_toReal, diam_refTetrahedron,
      show (2 * Real.sqrt 2) ^ (2 + 1) = 8 * (Real.sqrt 2) ^ (2 + 1) by rw [mul_pow]; norm_num]
    have hs2_ne : (Real.sqrt 2) ^ (2 + 1) ≠ 0 :=
      pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hs2_ne]; ring
  refine ⟨fun z hz hz0 ↦ ?_, ?_⟩
  · have hbound := prop_appendixB3_uniform_error_bound (p := 2) (C_M := 8 * Real.sqrt 3 / 5)
      (ξ := fun n ↦ p2TetRule (z n)) (by decide) (by decide) hNe
      convex_refTetrahedron isBounded_refTetrahedron interior_refTetrahedron_nonempty
      measurableSet_refTetrahedron isBounded_unitCube3 hΩ_conv hsub
      (tetMeshElem_aeDisjoint m hm) (tetMesh_hcov m hm) (by positivity) (by positivity)
      (by positivity) (by norm_num) (by norm_num) (tetMeshElem_diam_le m hm)
      (tetMeshElem_vol_le m hm) (tetMeshElem_condNumber_le m hm) (tetMesh_hNe_h hm) hh_N
      (fun n g hg ↦ by
        rw [closure_refTetrahedron]
        exact p2Tet_master_error_bound (hz0 n) (hz n) (closure_refTetrahedron ▸ hg))
      hf'
    rwa [show Quadrature.meshElementConst refTetrahedron 2 (8 * Real.sqrt 3 / 5) 2 (1 / 3)
        (Real.sqrt 2) * (5 : ℝ) ^ (2 + 2) = 125 * Real.sqrt 3 by rw [hCE]; ring,
      show -(((2 + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num,
      closure_unitCube3] at hbound
  · have hae_master : ∀ᵐ ξ ∂p2TetMeasure, ∀ g : E³ → ℝ,
        ContDiffOn ℝ 3 g (closure refTetrahedron) →
        |ξ.eval g - ∫ z in refTetrahedron, g z| ≤
          (8 * Real.sqrt 3 / 5) * Quadrature.derivSupNormOn (closure refTetrahedron) 3 g :=
      ae_mem_p2TetMeasure.mono fun _ ⟨x, hx, hEq⟩ g hg ↦ by
        rw [← hEq, closure_refTetrahedron]
        exact p2Tet_master_error_bound hx.2 hx.1 (closure_refTetrahedron ▸ hg)
    have hvar := prop_appendixB3_variance_bound (p := 2) (C_M := 8 * Real.sqrt 3 / 5)
      (by decide) (by decide) hNe isUnbiasedRule_p2TetMeasure convex_refTetrahedron
      isBounded_refTetrahedron interior_refTetrahedron_nonempty isBounded_unitCube3 hΩ_conv hsub
      (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num)
      (tetMeshElem_diam_le m hm) (tetMeshElem_vol_le m hm) (tetMeshElem_condNumber_le m hm)
      (tetMesh_hNe_h hm) hh_N hae_master hf'
    rwa [show (Quadrature.meshElementConst refTetrahedron 2 (8 * Real.sqrt 3 / 5) 2 (1 / 3)
        (Real.sqrt 2)) ^ 2 * (5 : ℝ) ^ (3 + 2 * 2 + 3) = 1171875 by
        rw [hCE, div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      show -1 - (((2 * 2 + 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = (-3 : ℝ) by norm_num,
      closure_unitCube3] at hvar

/-- $O(N^{-8/3} |f|_{C^3}^2)$ variance corollary for $P_2^{\mathrm{tet}}$ matching the printed
exponent in `UnbiasedLossV9.tex:733`, deduced from the sharper $O(N^{-3})$ bound since
$N = 13 \cdot 5 m^3 \ge 1$. -/
theorem p2Tet_mesh_variance_neg_eight_thirds {m : ℕ} (hm : 0 < m) {f : E³ → ℝ}
    (hf : ContDiffOn ℝ 3 f unitCube3) :
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (tetMeshElem m hm) ξ f)
        (Quadrature.meshSampleMeasure p2TetMeasure (5 * m * m * m)) ≤
      (1171875 : ℝ) * (((13 * (5 * m * m * m) : ℕ) : ℝ) ^ (-(8 / 3 : ℝ))) *
        (Quadrature.derivSupNormOn unitCube3 3 f) ^ 2 := by
  have hrpow : ((13 * (5 * m * m * m) : ℕ) : ℝ) ^ (-3 : ℝ) ≤
      ((13 * (5 * m * m * m) : ℕ) : ℝ) ^ (-(8 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_le_of_lt (by positivity : 0 < 13 * (5 * m * m * m)))
      (by norm_num)
  exact (p2Tet_mesh_error_and_variance hm hf).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow (by norm_num)) (sq_nonneg _))

/-- **Section 7.3 mesh point-count and variance specialization (`UnbiasedLossV9.tex:1075`)**:
for $m = 3$, the $3 \times 3 \times 3$ Kuhn/Coxeter tetrahedral mesh `tetMeshElem 3` has
$5 \cdot 3^3 = 135$ tetrahedra and $13 \cdot 135 = 1755$ total quadrature points, satisfying the
$O(1755^{-3})$ variance bound under `p2TetMeasure`. -/
theorem tetMesh_m3_quadrature_points {f : E³ → ℝ} (hf : ContDiffOn ℝ 3 f unitCube3) :
    Fintype.card (Fin (5 * 3 * 3 * 3)) = 135 ∧
      Fintype.card (Fin (5 * 3 * 3 * 3) × Fin 13) = 1755 ∧
      ProbabilityTheory.variance
          (fun ξ ↦ Quadrature.meshEval (tetMeshElem 3 (by decide)) ξ f)
          (Quadrature.meshSampleMeasure p2TetMeasure (5 * 3 * 3 * 3)) ≤
        (1171875 : ℝ) * ((1755 : ℝ) ^ (-3 : ℝ)) *
          (Quadrature.derivSupNormOn unitCube3 3 f) ^ 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hvar := (p2Tet_mesh_error_and_variance (m := 3) (by decide) hf).2
  norm_num at hvar ⊢; exact hvar

end

end Papers.arxiv_2504_11976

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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Tetrahedral Stochastic Quadrature in 3D: Reference Tetrahedron and $P_1^{\mathrm{tet}}$

Formalizes the three-dimensional reference regular tetrahedron, exact Lebesgue moments via the
five-tetrahedra cube partition, four-point order-1 rule $P_1^{\mathrm{tet}}$, Klein four-group
rule, and Devroye barycentric uniform sampler from Section 6.2.3 of Jamie M. Taylor and
David Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural Networks*
(`arXiv:2504.11976`), proved under standard Lean axioms (order-2 rule $P_2^{\mathrm{tet}}$,
symmetry group $G \subset SO(3)$, spherical rejection sampler, Proposition A.1, and $5 m^3$
mesh variance bounds are formalized in `TetrahedronP2Rules`).

## Main declarations

* Reference regular tetrahedron and moments:
  `tetVertex0`, `tetVertex1`, `tetVertex2`, `tetVertex3`, `refTetrahedron`,
  `mem_refTetrahedron_iff`, `convex_refTetrahedron`, `isCompact_refTetrahedron`,
  `zero_mem_interior_refTetrahedron`, `norm_le_sqrt_three_of_mem_refTetrahedron`,
  `volume_refTetrahedron_toReal`, `setIntegral_coord_refTetrahedron`,
  `setIntegral_mul_coord_refTetrahedron`, `setIntegral_sq_coord_refTetrahedron`,
  `setIntegral_norm_sq_refTetrahedron`.
* Four-point order-1 rule $P_1^{\mathrm{tet}}$, Klein four-group rule, and barycentric sampler:
  `tetR0Matrix`, `tetR0`, `det_tetR0Matrix`, `det_tetR0Matrix_ne_one`, `p1TetRule`,
  `isExactOrder_p1TetRule_one`, `isStochasticOrder_map_p1TetRule_one`,
  `isUnbiasedRule_map_p1TetRule`, `kleinDiagMatrices`, `kleinDiagMatrices_mul_closed`,
  `kleinTetRule`, `isExactOrder_kleinTetRule_one`, `isUnbiasedRule_map_kleinTetRule`,
  `unitCube3`, `tetBarycentricSample`, `map_tetBarycentricSample_cond_unitCube3`.
-/

public section

namespace Papers.arxiv_2504_11976

open Set Function Filter MeasureTheory Quadrature
open scoped Topology ContDiff ENNReal ProbabilityTheory Matrix

local notation3 "E³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Reference Regular Tetrahedron and Exact Lebesgue Moments -/

private noncomputable def vec3 (x y z : ℝ) : E³ := WithLp.toLp 2 ![x, y, z]
@[simp] private lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] private lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] private lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

private lemma ext_fin3 {x y : E³} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_eq_coords (x : E³) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- First vertex $(1, 1, 1)$ of the reference regular tetrahedron. -/
noncomputable def tetVertex0 : E³ := WithLp.toLp 2 ![1, 1, 1]
theorem tetVertex0_def : tetVertex0 = WithLp.toLp 2 ![1, 1, 1] := by rfl
@[simp, grind =] theorem tetVertex0_apply_zero : tetVertex0 0 = 1 := by rfl
@[simp, grind =] theorem tetVertex0_apply_one : tetVertex0 1 = 1 := by rfl
@[simp, grind =] theorem tetVertex0_apply_two : tetVertex0 2 = 1 := by rfl

/-- Second vertex $(-1, -1, 1)$ of the reference regular tetrahedron. -/
noncomputable def tetVertex1 : E³ := WithLp.toLp 2 ![-1, -1, 1]
theorem tetVertex1_def : tetVertex1 = WithLp.toLp 2 ![-1, -1, 1] := by rfl
@[simp, grind =] theorem tetVertex1_apply_zero : tetVertex1 0 = -1 := by rfl
@[simp, grind =] theorem tetVertex1_apply_one : tetVertex1 1 = -1 := by rfl
@[simp, grind =] theorem tetVertex1_apply_two : tetVertex1 2 = 1 := by rfl

/-- Third vertex $(-1, 1, -1)$ of the reference regular tetrahedron. -/
noncomputable def tetVertex2 : E³ := WithLp.toLp 2 ![-1, 1, -1]
theorem tetVertex2_def : tetVertex2 = WithLp.toLp 2 ![-1, 1, -1] := by rfl
@[simp, grind =] theorem tetVertex2_apply_zero : tetVertex2 0 = -1 := by rfl
@[simp, grind =] theorem tetVertex2_apply_one : tetVertex2 1 = 1 := by rfl
@[simp, grind =] theorem tetVertex2_apply_two : tetVertex2 2 = -1 := by rfl

/-- Fourth vertex $(1, -1, -1)$ of the reference regular tetrahedron. -/
noncomputable def tetVertex3 : E³ := WithLp.toLp 2 ![1, -1, -1]
theorem tetVertex3_def : tetVertex3 = WithLp.toLp 2 ![1, -1, -1] := by rfl
@[simp, grind =] theorem tetVertex3_apply_zero : tetVertex3 0 = 1 := by rfl
@[simp, grind =] theorem tetVertex3_apply_one : tetVertex3 1 = -1 := by rfl
@[simp, grind =] theorem tetVertex3_apply_two : tetVertex3 2 = -1 := by rfl

/-- Reference regular tetrahedron $T \subset \mathbb{R}^3$ with vertices
$(1, 1, 1)$, $(-1, -1, 1)$, $(-1, 1, -1)$, and $(1, -1, -1)$. -/
noncomputable def refTetrahedron : Set E³ :=
  convexHull ℝ {tetVertex0, tetVertex1, tetVertex2, tetVertex3}
theorem refTetrahedron_def :
    refTetrahedron = convexHull ℝ {tetVertex0, tetVertex1, tetVertex2, tetVertex3} := by rfl

private lemma mem_convex_combo4 {K : Set E³} (hK : Convex ℝ K) {v₀ v₁ v₂ v₃ : E³}
    (hv₀ : v₀ ∈ K) (hv₁ : v₁ ∈ K) (hv₂ : v₂ ∈ K) (hv₃ : v₃ ∈ K)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (habcd : a + b + c + d = 1) :
    a • v₀ + b • v₁ + c • v₂ + d • v₃ ∈ K := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; simpa using hK hv₂ hv₃ hc hd (by linarith)
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    by_cases hcd : c + d = 0
    · have hc0 : c = 0 := by linarith
      have hd0 : d = 0 := by linarith
      subst hc0 hd0; simpa [add_assoc] using hK hv₀ hv₁ ha hb (by linarith)
    · have hcd_pos : 0 < c + d := lt_of_le_of_ne (by linarith) (Ne.symm hcd)
      let p := (a / (a + b)) • v₀ + (b / (a + b)) • v₁
      let q := (c / (c + d)) • v₂ + (d / (c + d)) • v₃
      have hp : p ∈ K := hK hv₀ hv₁ (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
        (by rw [← add_div, div_self hab_pos.ne'])
      have hq : q ∈ K := hK hv₂ hv₃ (div_nonneg hc hcd_pos.le) (div_nonneg hd hcd_pos.le)
        (by rw [← add_div, div_self hcd_pos.ne'])
      have hcomb : (a + b) • p + (c + d) • q = a • v₀ + b • v₁ + c • v₂ + d • v₃ := by
        dsimp [p, q]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hab_pos.ne', mul_div_cancel₀ _ hab_pos.ne',
          mul_div_cancel₀ _ hcd_pos.ne', mul_div_cancel₀ _ hcd_pos.ne', add_assoc]
        abel
      exact hcomb ▸ hK hp hq hab_pos.le hcd_pos.le (by linarith)

private lemma tetVertices_mem_refTetrahedron :
    tetVertex0 ∈ refTetrahedron ∧ tetVertex1 ∈ refTetrahedron ∧
      tetVertex2 ∈ refTetrahedron ∧ tetVertex3 ∈ refTetrahedron := by
  rw [refTetrahedron_def]
  exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp),
    subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩

/-- Half-space characterization of `refTetrahedron` by its four facet inequalities. -/
theorem mem_refTetrahedron_iff {x : E³} :
    x ∈ refTetrahedron ↔
      x 0 + x 1 - x 2 ≤ 1 ∧ x 0 - x 1 + x 2 ≤ 1 ∧
        -x 0 + x 1 + x 2 ≤ 1 ∧ -x 0 - x 1 - x 2 ≤ 1 := by
  let H : Set E³ := {y | y 0 + y 1 - y 2 ≤ 1 ∧ y 0 - y 1 + y 2 ≤ 1 ∧
    -y 0 + y 1 + y 2 ≤ 1 ∧ -y 0 - y 1 - y 2 ≤ 1}
  have hH_conv : Convex ℝ H := by
    rintro y ⟨hy1, hy2, hy3, hy4⟩ z ⟨hz1, hz2, hz3, hz4⟩ a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  constructor
  · intro hx
    refine convexHull_min ?_ hH_conv (refTetrahedron_def ▸ hx)
    rintro v (rfl | rfl | rfl | rfl) <;> (simp [H]; norm_num)
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨hv0, hv1, hv2, hv3⟩ := tetVertices_mem_refTetrahedron
    let w0 := (1 + x 0 + x 1 + x 2) / 4
    let w1 := (1 - x 0 - x 1 + x 2) / 4
    let w2 := (1 - x 0 + x 1 - x 2) / 4
    let w3 := (1 + x 0 - x 1 - x 2) / 4
    have hx_eq : w0 • tetVertex0 + w1 • tetVertex1 + w2 • tetVertex2 + w3 • tetVertex3 = x := by
      refine ext_fin3 ?_ ?_ ?_ <;>
        (simp only [w0, w1, w2, w3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          tetVertex0_apply_zero, tetVertex1_apply_zero, tetVertex2_apply_zero,
          tetVertex3_apply_zero, tetVertex0_apply_one, tetVertex1_apply_one, tetVertex2_apply_one,
          tetVertex3_apply_one, tetVertex0_apply_two, tetVertex1_apply_two, tetVertex2_apply_two,
          tetVertex3_apply_two]; ring)
    exact hx_eq ▸ mem_convex_combo4 (convex_convexHull ℝ _) hv0 hv1 hv2 hv3
      (by dsimp [w0]; linarith) (by dsimp [w1]; linarith)
      (by dsimp [w2]; linarith) (by dsimp [w3]; linarith) (by dsimp [w0, w1, w2, w3]; ring)

/-- `refTetrahedron` is convex. -/
theorem convex_refTetrahedron : Convex ℝ refTetrahedron := convex_convexHull ℝ _
/-- `refTetrahedron` is compact. -/
theorem isCompact_refTetrahedron : IsCompact refTetrahedron := by
  rw [refTetrahedron_def]
  exact (Set.toFinite {tetVertex0, tetVertex1, tetVertex2, tetVertex3}).isCompact_convexHull
    (𝕜 := ℝ)
/-- `refTetrahedron` is closed. -/
theorem isClosed_refTetrahedron : IsClosed refTetrahedron := isCompact_refTetrahedron.isClosed
@[simp] theorem closure_refTetrahedron : closure refTetrahedron = refTetrahedron :=
  isClosed_refTetrahedron.closure_eq
/-- `refTetrahedron` is Borel measurable. -/
theorem measurableSet_refTetrahedron : MeasurableSet refTetrahedron :=
  isClosed_refTetrahedron.measurableSet
/-- `refTetrahedron` is bounded. -/
theorem isBounded_refTetrahedron : Bornology.IsBounded refTetrahedron :=
  isCompact_refTetrahedron.isBounded

/-- The origin $0 \in \mathbb{R}^3$ lies in the interior of `refTetrahedron`. -/
theorem zero_mem_interior_refTetrahedron : (0 : E³) ∈ interior refTetrahedron := by
  rw [mem_interior]
  refine ⟨Metric.ball 0 (1 / 3), fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have h2 : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
  rw [abs_le] at h0 h1 h2
  exact mem_refTetrahedron_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `refTetrahedron` has nonempty interior. -/
theorem interior_refTetrahedron_nonempty : (interior refTetrahedron).Nonempty :=
  ⟨0, zero_mem_interior_refTetrahedron⟩

/-- Every point of `refTetrahedron` has Euclidean norm at most $\sqrt{3}$. -/
theorem norm_le_sqrt_three_of_mem_refTetrahedron {x : E³} (hx : x ∈ refTetrahedron) :
    ‖x‖ ≤ Real.sqrt 3 := by
  have hsub : refTetrahedron ⊆ Metric.closedBall 0 (Real.sqrt 3) := by
    rw [refTetrahedron_def]
    refine convexHull_min ?_ (convex_closedBall 0 (Real.sqrt 3))
    rintro v hv; rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 = (3 : ℝ) := by
      rcases hv with rfl | rfl | rfl | rfl <;> (rw [norm_sq_eq_coords]; norm_num)
    exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr (by linarith)
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx

/-- Every point of `refTetrahedron` lies in the symmetric cube $[-1, 1]^3$. -/
theorem refTetrahedron_subset_symmCube : refTetrahedron ⊆ Quadrature.symmCube 3 := by
  intro x hx i
  rcases mem_refTetrahedron_iff.mp hx with ⟨h1, h2, h3, h4⟩
  fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩

private noncomputable def orthMatrixToLIE (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.unitaryGroup (Fin 3) ℝ) : E³ ≃ₗᵢ[ℝ] E³ :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M, hM⟩
private lemma orthMatrixToLIE_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.unitaryGroup (Fin 3) ℝ) (x : E³) (i : Fin 3) :
    orthMatrixToLIE M hM x i = ∑ j : Fin 3, M i j * x j := by
  rw [orthMatrixToLIE, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  simp [Matrix.mulVec, dotProduct]
private lemma det_orthMatrixToLIE (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.unitaryGroup (Fin 3) ℝ) :
    LinearMap.det (orthMatrixToLIE M hM).toLinearMap = M.det :=
  Matrix.UnitaryGroup.det_toLinearIsometryEquiv ⟨M, hM⟩
private lemma mem_unitaryGroup_fin3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : M.transpose * M = 1) : M ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']; simpa [Matrix.star_eq_conjTranspose] using h1
private lemma measurePreserving_restrict_of_preimage (R : E³ ≃ₗᵢ[ℝ] E³) {S : Set E³}
    (hS : R ⁻¹' S = S) : MeasurePreserving R (volume.restrict S) (volume.restrict S) := by
  simpa [hS] using R.measurePreserving.restrict_preimage_emb
    R.toHomeomorph.toMeasurableEquiv.measurableEmbedding S

private lemma volume_linearEq_eq_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (d : ℝ) :
    volume {y : E³ | a * y 0 + b * y 1 + c * y 2 = d} = 0 := by
  let n : E³ := vec3 a b c
  have hn : n ≠ 0 := by
    intro hn0
    have ha : a = 0 := by simpa [n] using congrArg (· 0) hn0
    have hb : b = 0 := by simpa [n] using congrArg (· 1) hn0
    have hc : c = 0 := by simpa [n] using congrArg (· 2) hn0
    rcases h with h | h | h <;> exact h (by assumption)
  let L : E³ →L[ℝ] ℝ := innerSL ℝ n
  have hker_ne : LinearMap.ker L.toLinearMap ≠ ⊤ := fun htop ↦ by
    have hmem : n ∈ LinearMap.ker L.toLinearMap := htop ▸ Submodule.mem_top
    have h0 : inner ℝ n n = 0 := LinearMap.mem_ker.mp hmem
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

private noncomputable def corner0Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2], ![-1 / 2, 1 / 2, -1 / 2]]
private lemma det_corner0Matrix : corner0Matrix.det = 1 / 2 := by
  rw [Matrix.det_fin_three]; simp [corner0Matrix]; norm_num
private noncomputable def symmCorner0 : Quadrature.AffineElement 3 where
  linear := corner0Matrix.toEuclideanCLE (by rw [det_corner0Matrix]; norm_num)
  shift := vec3 (-1 / 2) (-1 / 2) (-1 / 2)
  det_pos := by rw [Matrix.det_toEuclideanCLE, det_corner0Matrix]; norm_num

private lemma symmCorner0_toMap_coords (x : E³) :
    symmCorner0.toMap x 0 = (x 0 - x 1 - x 2 - 1) / 2 ∧
      symmCorner0.toMap x 1 = (-x 0 - x 1 + x 2 - 1) / 2 ∧
      symmCorner0.toMap x 2 = (-x 0 + x 1 - x 2 - 1) / 2 := by
  have hc : ∀ i : Fin 3, symmCorner0.linear x i = ∑ j : Fin 3, corner0Matrix i j * x j := fun i ↦ by
    change ((corner0Matrix.toEuclideanCLE _ : E³ →L[ℝ] E³) x) i = _
    rw [Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_apply_apply]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [Quadrature.AffineElement.toMap_apply, PiLp.add_apply, hc];
      simp [symmCorner0, corner0Matrix, Fin.sum_univ_three]; ring)

private lemma mem_symmCorner0_region_iff {y : E³} :
    y ∈ symmCorner0.region refTetrahedron ↔
      y ∈ Quadrature.symmCube 3 ∧ 1 ≤ -y 0 - y 1 - y 2 := by
  rw [Quadrature.AffineElement.region_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, h2⟩ := symmCorner0_toMap_coords x
    rcases mem_refTetrahedron_iff.mp hx with ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨fun i ↦ ?_, by linarith⟩
    fin_cases i
    · exact ⟨by change -1 ≤ symmCorner0.toMap x 0; linarith,
        by change symmCorner0.toMap x 0 ≤ 1; linarith⟩
    · exact ⟨by change -1 ≤ symmCorner0.toMap x 1; linarith,
        by change symmCorner0.toMap x 1 ≤ 1; linarith⟩
    · exact ⟨by change -1 ≤ symmCorner0.toMap x 2; linarith,
        by change symmCorner0.toMap x 2 ≤ 1; linarith⟩
  · rintro ⟨hy_cube, hy_sum⟩
    have hy0 := hy_cube 0; have hy1 := hy_cube 1; have hy2 := hy_cube 2
    rw [Set.mem_Icc] at hy0 hy1 hy2
    let x := vec3 (-1 - y 1 - y 2) (-1 - y 0 - y 1) (-1 - y 0 - y 2)
    refine ⟨x, mem_refTetrahedron_iff.mpr ⟨by simp [x]; linarith, by simp [x]; linarith,
      by simp [x]; linarith, by simp [x]; linarith⟩, ?_⟩
    obtain ⟨h0, h1, h2⟩ := symmCorner0_toMap_coords x
    simp only [x, vec3_zero, vec3_one, vec3_two] at h0 h1 h2
    exact ext_fin3 (by linarith) (by linarith) (by linarith)

/-- The four diagonal matrices of the Klein four-group $V_4 \subset SO(3)$ preserving
`refTetrahedron` (`\label{subsub.p1.3d}`, Equation (24)). -/
def kleinDiagMatrices : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.diagonal ![1, 1, 1]
  | 1 => Matrix.diagonal ![1, -1, -1]
  | 2 => Matrix.diagonal ![-1, -1, 1]
  | 3 => Matrix.diagonal ![-1, 1, -1]
theorem kleinDiagMatrices_def (k : Fin 4) :
    kleinDiagMatrices k = match k with
      | 0 => Matrix.diagonal ![1, 1, 1]
      | 1 => Matrix.diagonal ![1, -1, -1]
      | 2 => Matrix.diagonal ![-1, -1, 1]
      | 3 => Matrix.diagonal ![-1, 1, -1] := by rfl

/-- Every matrix in `kleinDiagMatrices` has determinant $+1$ (hence lies in $SO(3)$). -/
@[simp] theorem det_kleinDiagMatrices (k : Fin 4) : (kleinDiagMatrices k).det = 1 := by
  fin_cases k <;> simp [kleinDiagMatrices, Matrix.det_diagonal, Fin.prod_univ_three]

private lemma kleinDiagMatrices_mem_unitary (k : Fin 4) :
    kleinDiagMatrices k ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  refine mem_unitaryGroup_fin3 ?_
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kleinDiagMatrices, Matrix.mul_apply, Fin.sum_univ_three]

/-- Linear isometries on $\mathbb{R}^3$ induced by `kleinDiagMatrices`. -/
noncomputable def kleinIsometry (k : Fin 4) : E³ ≃ₗᵢ[ℝ] E³ :=
  orthMatrixToLIE (kleinDiagMatrices k) (kleinDiagMatrices_mem_unitary k)

@[simp] theorem kleinIsometry_apply_coord (k : Fin 4) (x : E³) (i : Fin 3) :
    kleinIsometry k x i = kleinDiagMatrices k i i * x i := by
  rw [kleinIsometry, orthMatrixToLIE_apply]
  fin_cases k <;> fin_cases i <;> simp [kleinDiagMatrices, Fin.sum_univ_three]

@[simp] private lemma kleinIsometry_zero_apply (x : E³) : kleinIsometry 0 x = x :=
  ext_fin3 (by simp [kleinDiagMatrices]) (by simp [kleinDiagMatrices])
    (by simp [kleinDiagMatrices])

@[simp] private lemma kleinIsometry_involutive (k : Fin 4) (x : E³) :
    kleinIsometry k (kleinIsometry k x) = x := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    (rw [kleinIsometry_apply_coord, kleinIsometry_apply_coord];
      fin_cases k <;> simp [kleinDiagMatrices])

private lemma kleinIsometry_mem_symmCube_iff (k : Fin 4) (y : E³) :
    kleinIsometry k y ∈ Quadrature.symmCube 3 ↔ y ∈ Quadrature.symmCube 3 := by
  simp only [Quadrature.mem_symmCube_iff, Set.mem_Icc, kleinIsometry_apply_coord]
  refine forall_congr' fun i ↦ ?_
  fin_cases k <;> fin_cases i <;>
    dsimp only [kleinDiagMatrices, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply, Matrix.diagonal_apply] <;>
    norm_num <;>
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma kleinIsometry_preimage_refTetrahedron (k : Fin 4) :
    kleinIsometry k ⁻¹' refTetrahedron = refTetrahedron := by
  ext x; simp only [Set.mem_preimage, mem_refTetrahedron_iff, kleinIsometry_apply_coord]
  fin_cases k <;>
    dsimp only [kleinDiagMatrices, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply, Matrix.diagonal_apply] <;>
    norm_num <;>
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Each Klein four-group rotation leaves `refTetrahedron` invariant. -/
@[simp] theorem kleinIsometry_image_refTetrahedron (k : Fin 4) :
    kleinIsometry k '' refTetrahedron = refTetrahedron := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact (Set.ext_iff.mp (kleinIsometry_preimage_refTetrahedron k) x).mpr hx
  · intro hy
    exact ⟨kleinIsometry k y,
      (Set.ext_iff.mp (kleinIsometry_preimage_refTetrahedron k) y).mpr hy,
      kleinIsometry_involutive k y⟩

private noncomputable def affineComp {d : ℕ} (B A : Quadrature.AffineElement d) :
    Quadrature.AffineElement d where
  linear := A.linear.trans B.linear
  shift := B.shift + B.linear A.shift
  det_pos := by
    change 0 < LinearMap.det (B.linear.toLinearMap.comp A.linear.toLinearMap)
    rw [LinearMap.det_comp]; exact mul_pos B.det_pos A.det_pos
private lemma affineComp_toMap {d : ℕ} (B A : Quadrature.AffineElement d)
    (z : EuclideanSpace ℝ (Fin d)) :
    (affineComp B A).toMap z = B.toMap (A.toMap z) := by
  simp [affineComp, Quadrature.AffineElement.toMap_apply, add_assoc]
@[simp] private lemma affineComp_det {d : ℕ} (B A : Quadrature.AffineElement d) :
    (affineComp B A).det = B.det * A.det :=
  LinearMap.det_comp B.linear.toLinearMap A.linear.toLinearMap
private lemma affineComp_region {d : ℕ} (B A : Quadrature.AffineElement d)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) :
    (affineComp B A).region Ω₀ = B.toMap '' (A.region Ω₀) := by
  ext y
  simp only [Quadrature.AffineElement.region_def, Set.mem_image, affineComp_toMap]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨A.toMap z, ⟨z, hz, rfl⟩, h⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h⟩⟩

private noncomputable def scaleShiftElem (r : ℝ) (hr : 0 < r) (s : E³) :
    Quadrature.AffineElement 3 where
  linear :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E³ r hr.ne'
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  shift := s
  det_pos := by
    change 0 < LinearMap.det (r • (LinearMap.id : E³ →ₗ[ℝ] E³))
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
    positivity
private lemma scaleShiftElem_toMap (r : ℝ) (hr : 0 < r) (s z : E³) :
    (scaleShiftElem r hr s).toMap z = s + r • z := by
  rw [Quadrature.AffineElement.toMap_apply]; rfl
@[simp] private lemma scaleShiftElem_det (r : ℝ) (hr : 0 < r) (s : E³) :
    (scaleShiftElem r hr s).det = r ^ 3 := by
  change LinearMap.det (r • (LinearMap.id : E³ →ₗ[ℝ] E³)) = r ^ 3
  rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]

private noncomputable def lieToAffineElement (R : E³ ≃ₗᵢ[ℝ] E³)
    (hdet : 0 < LinearMap.det R.toLinearMap) : Quadrature.AffineElement 3 where
  linear := R.toContinuousLinearEquiv
  shift := 0
  det_pos := hdet
private lemma lieToAffineElement_toMap (R : E³ ≃ₗᵢ[ℝ] E³)
    (hdet : 0 < LinearMap.det R.toLinearMap) (z : E³) :
    (lieToAffineElement R hdet).toMap z = R z := by
  simp [lieToAffineElement, Quadrature.AffineElement.toMap_apply]
private lemma kleinIsometry_det_pos (k : Fin 4) :
    0 < LinearMap.det (kleinIsometry k).toLinearMap := by
  rw [kleinIsometry, det_orthMatrixToLIE, det_kleinDiagMatrices]; norm_num

private noncomputable def symmCubeFiveTet : Fin 5 → Quadrature.AffineElement 3
  | 0 => lieToAffineElement (kleinIsometry 0) (kleinIsometry_det_pos 0)
  | 1 => symmCorner0
  | 2 => affineComp (lieToAffineElement (kleinIsometry 2) (kleinIsometry_det_pos 2)) symmCorner0
  | 3 => affineComp (lieToAffineElement (kleinIsometry 3) (kleinIsometry_det_pos 3)) symmCorner0
  | 4 => affineComp (lieToAffineElement (kleinIsometry 1) (kleinIsometry_det_pos 1)) symmCorner0

private lemma symmCubeFiveTet_regions :
    (symmCubeFiveTet 0).region refTetrahedron = refTetrahedron ∧
      (symmCubeFiveTet 1).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ -y 0 - y 1 - y 2} ∧
      (symmCubeFiveTet 2).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ y 0 + y 1 - y 2} ∧
      (symmCubeFiveTet 3).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ y 0 - y 1 + y 2} ∧
      (symmCubeFiveTet 4).region refTetrahedron =
        {y ∈ Quadrature.symmCube 3 | 1 ≤ -y 0 + y 1 + y 2} := by
  have himg : ∀ (k : Fin 4) (hdet : 0 < LinearMap.det (kleinIsometry k).toLinearMap) (y : E³),
      y ∈ (affineComp (lieToAffineElement (kleinIsometry k) hdet) symmCorner0).region
          refTetrahedron ↔
        y ∈ Quadrature.symmCube 3 ∧
          1 ≤ -kleinIsometry k y 0 - kleinIsometry k y 1 - kleinIsometry k y 2 := fun k hdet y ↦ by
    rw [affineComp_region]
    simp only [lieToAffineElement_toMap, Set.mem_image]
    have heq : (∃ z ∈ symmCorner0.region refTetrahedron, kleinIsometry k z = y) ↔
        kleinIsometry k y ∈ symmCorner0.region refTetrahedron :=
      ⟨fun ⟨z, hz, hzy⟩ ↦ by simpa [← hzy] using hz,
        fun hy ↦ ⟨kleinIsometry k y, hy, kleinIsometry_involutive k y⟩⟩
    rw [heq, mem_symmCorner0_region_iff, kleinIsometry_mem_symmCube_iff]
  refine ⟨?_, Set.ext fun _ ↦ mem_symmCorner0_region_iff, ?_, ?_, ?_⟩
  · ext y; change y ∈ (lieToAffineElement (kleinIsometry 0) _).region refTetrahedron ↔ _
    rw [Quadrature.AffineElement.region_def]
    simp only [Set.mem_image, lieToAffineElement_toMap, kleinIsometry_zero_apply, exists_eq_right]
  · ext y; exact (himg 2 _ y).trans (and_congr_right fun _ ↦ by
      rw [kleinIsometry_apply_coord, kleinIsometry_apply_coord, kleinIsometry_apply_coord]
      simp [kleinDiagMatrices])
  · ext y; exact (himg 3 _ y).trans (and_congr_right fun _ ↦ by
      rw [kleinIsometry_apply_coord, kleinIsometry_apply_coord, kleinIsometry_apply_coord]
      simp [kleinDiagMatrices])
  · ext y; exact (himg 1 _ y).trans (and_congr_right fun _ ↦ by
      rw [kleinIsometry_apply_coord, kleinIsometry_apply_coord, kleinIsometry_apply_coord]
      simp [kleinDiagMatrices])

private lemma symmCubeFiveTet_iUnion :
    (⋃ m : Fin 5, (symmCubeFiveTet m).region refTetrahedron) = Quadrature.symmCube 3 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := symmCubeFiveTet_regions
  ext y; simp only [Set.mem_iUnion]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨m, hm⟩
    fin_cases m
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

private lemma symmCubeFiveTet_aeDisjoint :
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

private lemma symmCubeFiveTet_det :
    (symmCubeFiveTet 0).det = 1 ∧ (symmCubeFiveTet 1).det = 1 / 2 ∧
      (symmCubeFiveTet 2).det = 1 / 2 ∧ (symmCubeFiveTet 3).det = 1 / 2 ∧
      (symmCubeFiveTet 4).det = 1 / 2 := by
  have hkdet : ∀ k : Fin 4, (lieToAffineElement (kleinIsometry k)
      (kleinIsometry_det_pos k)).det = 1 := fun k ↦ by
    change LinearMap.det (kleinIsometry k).toLinearMap = 1
    rw [kleinIsometry, det_orthMatrixToLIE, det_kleinDiagMatrices]
  have hc0 : symmCorner0.det = 1 / 2 := by
    change LinearMap.det (corner0Matrix.toEuclideanCLE _ : E³ →ₗ[ℝ] E³) = 1 / 2
    rw [Matrix.det_toEuclideanCLE, det_corner0Matrix]
  exact ⟨hkdet 0, hc0, by simp [symmCubeFiveTet, affineComp_det, hkdet, hc0],
    by simp [symmCubeFiveTet, affineComp_det, hkdet, hc0],
    by simp [symmCubeFiveTet, affineComp_det, hkdet, hc0]⟩

/-- Exact real Lebesgue volume of `refTetrahedron`: $|T| = 8 / 3$. -/
theorem volume_refTetrahedron_toReal : (volume refTetrahedron).toReal = 8 / 3 := by
  have hmeas : ∀ m : Fin 5, NullMeasurableSet
      ((symmCubeFiveTet m).region refTetrahedron) volume := fun m ↦
    ((symmCubeFiveTet m).measurableSet_region measurableSet_refTetrahedron).nullMeasurableSet
  have hu := measure_iUnion₀ symmCubeFiveTet_aeDisjoint hmeas
  rw [symmCubeFiveTet_iUnion, tsum_fintype] at hu
  have hfin : ∀ m : Fin 5, volume ((symmCubeFiveTet m).region refTetrahedron) ≠ ⊤ := fun m ↦ by
    rw [(symmCubeFiveTet m).volume_region]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isBounded_refTetrahedron.measure_lt_top.ne
  have hreal := congrArg ENNReal.toReal hu
  rw [Quadrature.volume_symmCube_toReal 3, ENNReal.toReal_sum fun m _ ↦ hfin m] at hreal
  simp_rw [(symmCubeFiveTet _).volume_region_toReal] at hreal
  rw [Fin.sum_univ_five] at hreal
  obtain ⟨d0, d1, d2, d3, d4⟩ := symmCubeFiveTet_det
  rw [d0, d1, d2, d3, d4] at hreal; linarith

/-- Exact `ENNReal` Lebesgue volume of `refTetrahedron`: $\mathrm{vol}(T) = 8 / 3$. -/
@[simp] theorem volume_refTetrahedron : volume refTetrahedron = ENNReal.ofReal (8 / 3) := by
  rw [← volume_refTetrahedron_toReal,
    ENNReal.ofReal_toReal isBounded_refTetrahedron.measure_lt_top.ne]

/-- Every coordinate function integrates to $0$ over `refTetrahedron`:
$\int_T x_i\,\mathrm{d}x = 0$. -/
@[simp] theorem setIntegral_coord_refTetrahedron (i : Fin 3) :
    ∫ x in refTetrahedron, x i = 0 := by
  let k : Fin 4 := match i with | 0 => 2 | 1 => 1 | 2 => 1
  have hmp := measurePreserving_restrict_of_preimage (kleinIsometry k)
    (kleinIsometry_preimage_refTetrahedron k)
  have heq := hmp.integral_comp (kleinIsometry k).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x : E³ ↦ x i)
  have hfun : (fun x : E³ ↦ kleinIsometry k x i) = fun x ↦ -x i := by
    ext x; fin_cases i <;> simp [kleinDiagMatrices, k]
  rw [hfun, integral_neg] at heq; linarith

/-- Mixed quadratic coordinate monomials integrate to $0$ over `refTetrahedron` for $i \ne j$. -/
theorem setIntegral_mul_coord_refTetrahedron {i j : Fin 3} (hij : i ≠ j) :
    ∫ x in refTetrahedron, x i * x j = 0 := by
  let k : Fin 4 := match i with | 0 => 1 | 1 => 3 | 2 => 2
  have hmp := measurePreserving_restrict_of_preimage (kleinIsometry k)
    (kleinIsometry_preimage_refTetrahedron k)
  have heq := hmp.integral_comp (kleinIsometry k).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x : E³ ↦ x i * x j)
  have hfun : (fun x : E³ ↦ kleinIsometry k x i * kleinIsometry k x j) = fun x ↦ -(x i * x j) := by
    ext x; fin_cases i <;> fin_cases j <;> try contradiction
    all_goals simp [kleinDiagMatrices, k]
  rw [hfun, integral_neg] at heq; linarith

/-- Generator $R_1$ of the tetrahedral rotation group (cyclic coordinate permutation). -/
def tetGenR1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
theorem tetGenR1_def : tetGenR1 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by rfl

private lemma tetGenR1_mem_unitary : tetGenR1 ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  refine mem_unitaryGroup_fin3 ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [tetGenR1, Matrix.mul_apply, Fin.sum_univ_three]
private noncomputable def cyclicIso : E³ ≃ₗᵢ[ℝ] E³ :=
  orthMatrixToLIE tetGenR1 tetGenR1_mem_unitary
private lemma cyclicIso_coords (x : E³) : cyclicIso x = vec3 (x 1) (x 2) (x 0) := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    (rw [cyclicIso, orthMatrixToLIE_apply]; simp [tetGenR1, Fin.sum_univ_three])
private lemma cyclicIso_preimage_refTetrahedron :
    cyclicIso ⁻¹' refTetrahedron = refTetrahedron := by
  ext x
  simp only [Set.mem_preimage, cyclicIso_coords, mem_refTetrahedron_iff, vec3_zero, vec3_one,
    vec3_two]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma setIntegral_sq_coord_eq_zero_idx (i : Fin 3) :
    ∫ x in refTetrahedron, (x i) ^ 2 = ∫ x in refTetrahedron, (x 0) ^ 2 := by
  have hmp := measurePreserving_restrict_of_preimage cyclicIso cyclicIso_preimage_refTetrahedron
  have hemb := cyclicIso.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h01 : ∫ x in refTetrahedron, (x 1) ^ 2 = ∫ x in refTetrahedron, (x 0) ^ 2 := by
    simpa [cyclicIso_coords] using hmp.integral_comp hemb (fun x : E³ ↦ (x 0) ^ 2)
  have h12 : ∫ x in refTetrahedron, (x 2) ^ 2 = ∫ x in refTetrahedron, (x 1) ^ 2 := by
    simpa [cyclicIso_coords] using hmp.integral_comp hemb (fun x : E³ ↦ (x 1) ^ 2)
  fin_cases i
  · rfl
  · exact h01
  · exact h12.trans h01

/-- Exact second coordinate moment on `refTetrahedron`: $\int_T x_i^2\,\mathrm{d}x = 8 / 15$. -/
@[simp] theorem setIntegral_sq_coord_refTetrahedron (i : Fin 3) :
    ∫ x in refTetrahedron, (x i) ^ 2 = 8 / 15 := by
  rw [setIntegral_sq_coord_eq_zero_idx i]
  have hf_cube : IntegrableOn (fun y : E³ ↦ (y 0) ^ 2) (Quadrature.symmCube 3) volume :=
    ((EuclideanSpace.proj 0).continuous.pow 2).continuousOn.integrableOn_compact
      (Quadrature.isCompact_symmCube 3)
  have hmeas : ∀ m : Fin 5, NullMeasurableSet
      ((symmCubeFiveTet m).region refTetrahedron) volume := fun m ↦
    ((symmCubeFiveTet m).measurableSet_region measurableSet_refTetrahedron).nullMeasurableSet
  have hsum := integral_iUnion_ae hmeas symmCubeFiveTet_aeDisjoint
    (symmCubeFiveTet_iUnion.symm ▸ hf_cube)
  rw [symmCubeFiveTet_iUnion, tsum_fintype, Quadrature.setIntegral_sq_coord_symmCube] at hsum
  simp_rw [(symmCubeFiveTet _).setIntegral_region] at hsum
  rw [Fin.sum_univ_five] at hsum
  obtain ⟨d0, d1, d2, d3, d4⟩ := symmCubeFiveTet_det
  rw [d0, d1, d2, d3, d4] at hsum
  dsimp only [symmCubeFiveTet] at hsum
  have h_id : (∫ z in refTetrahedron,
      ((lieToAffineElement (kleinIsometry 0) (kleinIsometry_det_pos 0)).toMap z 0) ^ 2) =
      ∫ z in refTetrahedron, (z 0) ^ 2 :=
    setIntegral_congr_fun measurableSet_refTetrahedron fun z _ ↦ by
      rw [lieToAffineElement_toMap, kleinIsometry_zero_apply]
  have h_ck : ∀ k : Fin 4,
      (∫ z in refTetrahedron,
        ((affineComp (lieToAffineElement (kleinIsometry k) (kleinIsometry_det_pos k))
          symmCorner0).toMap z 0) ^ 2) =
        ∫ z in refTetrahedron, (symmCorner0.toMap z 0) ^ 2 := fun k ↦
    setIntegral_congr_fun measurableSet_refTetrahedron fun z _ ↦ by
      rw [affineComp_toMap, lieToAffineElement_toMap, kleinIsometry_apply_coord]
      fin_cases k <;> simp [kleinDiagMatrices] <;> ring
  rw [h_id, h_ck 2, h_ck 3, h_ck 1] at hsum
  have hint_T : ∀ g : E³ → ℝ, Continuous g → IntegrableOn g refTetrahedron volume :=
    fun _ hg ↦ hg.continuousOn.integrableOn_compact isCompact_refTetrahedron
  have hc : ∀ j : Fin 3, Continuous (fun z : E³ ↦ z j) :=
    fun j ↦ (EuclideanSpace.proj j).continuous
  have h_corner_expand : (∫ z in refTetrahedron, (symmCorner0.toMap z 0) ^ 2) =
      (3 / 4) * (∫ z in refTetrahedron, (z 0) ^ 2) + 2 / 3 := by
    have hfun : (fun z : E³ ↦ (symmCorner0.toMap z 0) ^ 2) = fun z ↦
        (1 / 4) * ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) +
          ((-1 / 2) * (z 0 * z 1) + (-1 / 2) * (z 0 * z 2) + (1 / 2) * (z 1 * z 2)) +
          ((-1 / 2) * z 0 + (1 / 2) * z 1 + (1 / 2) * z 2) + 1 / 4 := by
      ext z; obtain ⟨h0, -, -⟩ := symmCorner0_toMap_coords z; rw [h0]; ring
    rw [hfun,
      integral_add (hint_T _ (by fun_prop)) (hint_T _ continuous_const),
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)),
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)), integral_const_mul,
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)),
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)),
      setIntegral_sq_coord_eq_zero_idx 1, setIntegral_sq_coord_eq_zero_idx 2,
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)),
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      setIntegral_mul_coord_refTetrahedron (by decide : (0 : Fin 3) ≠ 1),
      setIntegral_mul_coord_refTetrahedron (by decide : (0 : Fin 3) ≠ 2),
      setIntegral_mul_coord_refTetrahedron (by decide : (1 : Fin 3) ≠ 2),
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)),
      integral_add (hint_T _ (by fun_prop)) (hint_T _ (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      setIntegral_coord_refTetrahedron 0, setIntegral_coord_refTetrahedron 1,
      setIntegral_coord_refTetrahedron 2,
      setIntegral_const, Measure.real, volume_refTetrahedron_toReal, smul_eq_mul]
    ring
  rw [h_corner_expand] at hsum; norm_num at hsum; linarith

/-- Exact squared Euclidean norm integral on `refTetrahedron`:
$\int_T \|x\|^2\,\mathrm{d}x = 8 / 5$. -/
@[simp] theorem setIntegral_norm_sq_refTetrahedron :
    ∫ x in refTetrahedron, ‖x‖ ^ 2 = 8 / 5 := by
  have hc : ∀ g : E³ → ℝ, Continuous g → IntegrableOn g refTetrahedron volume :=
    fun _ hg ↦ hg.continuousOn.integrableOn_compact isCompact_refTetrahedron
  have hc_coord : ∀ i : Fin 3, Continuous (fun x : E³ ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  simp_rw [norm_sq_eq_coords]
  rw [integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    setIntegral_sq_coord_refTetrahedron 0, setIntegral_sq_coord_refTetrahedron 1,
    setIntegral_sq_coord_refTetrahedron 2]
  norm_num

/-! ### 2. Order-1 Rule $P_1^{\mathrm{tet}}$, Klein Four-Group Rule, and Barycentric Sampler -/

/-- Orthogonal rotary-reflection matrix $R_0$ of the four-point order-1 rule $P_1^{\mathrm{tet}}$
(`\label{subsub.p1.3d}`, line 650). -/
def tetR0Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]]
theorem tetR0Matrix_def :
    tetR0Matrix = Matrix.of ![![0, 0, -1], ![0, -1, 0], ![1, 0, 0]] := by rfl

/-- Determinant of `tetR0Matrix` equals $-1$ ($R_0 \in O(3) \setminus SO(3)$ is an improper
rotary reflection rather than a proper rotation, while $|\det(R_0)| = 1$). -/
@[simp] theorem det_tetR0Matrix : tetR0Matrix.det = -1 := by
  rw [Matrix.det_fin_three]; simp [tetR0Matrix]

/-- Compiled-source discrepancy witness (line 648): $\det(R_0) = -1 \ne 1$, so
$R_0 \notin SO(3)$. -/
theorem det_tetR0Matrix_ne_one : tetR0Matrix.det ≠ 1 := by rw [det_tetR0Matrix]; norm_num

private lemma tetR0Matrix_mem_unitary : tetR0Matrix ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  refine mem_unitaryGroup_fin3 ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [tetR0Matrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- Linear isometry on $\mathbb{R}^3$ induced by `tetR0Matrix`. -/
noncomputable def tetR0 : E³ ≃ₗᵢ[ℝ] E³ :=
  orthMatrixToLIE tetR0Matrix tetR0Matrix_mem_unitary
@[simp, grind =] theorem tetR0_apply_zero (x : E³) : tetR0 x 0 = -x 2 := by
  rw [tetR0, orthMatrixToLIE_apply]; simp [tetR0Matrix, Fin.sum_univ_three]
@[simp, grind =] theorem tetR0_apply_one (x : E³) : tetR0 x 1 = -x 1 := by
  rw [tetR0, orthMatrixToLIE_apply]; simp [tetR0Matrix, Fin.sum_univ_three]
@[simp, grind =] theorem tetR0_apply_two (x : E³) : tetR0 x 2 = x 0 := by
  rw [tetR0, orthMatrixToLIE_apply]; simp [tetR0Matrix, Fin.sum_univ_three]

/-- Determinant of `tetR0` as a linear map equals $-1$. -/
@[simp] theorem det_tetR0 : LinearMap.det tetR0.toLinearMap = -1 := by
  rw [tetR0, det_orthMatrixToLIE, det_tetR0Matrix]

/-- `tetR0` has order $4$: $R_0^4 x = x$. -/
@[simp] theorem tetR0_iter_four (x : E³) : tetR0^[4] x = x := by
  change tetR0 (tetR0 (tetR0 (tetR0 x))) = x
  exact ext_fin3 (by simp) (by simp) (by simp)

/-- Zero-sum orbit identity $(I + R_0 + R_0^2 + R_0^3)x = 0$ (line 656). -/
theorem sum_tetR0_orbit (x : E³) :
    x + tetR0 x + tetR0 (tetR0 x) + tetR0 (tetR0 (tetR0 x)) = 0 := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp [PiLp.add_apply]

private lemma tetR0_preimage_refTetrahedron : tetR0 ⁻¹' refTetrahedron = refTetrahedron := by
  ext x
  simp only [Set.mem_preimage, mem_refTetrahedron_iff, tetR0_apply_zero, tetR0_apply_one,
    tetR0_apply_two]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- `tetR0` leaves `refTetrahedron` invariant: $R_0 T = T$ (line 654). -/
@[simp] theorem tetR0_image_refTetrahedron : tetR0 '' refTetrahedron = refTetrahedron := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact (Set.ext_iff.mp tetR0_preimage_refTetrahedron x).mpr hx
  · intro hy
    refine ⟨tetR0 (tetR0 (tetR0 y)), ?_, tetR0_iter_four y⟩
    have h1 := (Set.ext_iff.mp tetR0_preimage_refTetrahedron y).mpr hy
    have h2 := (Set.ext_iff.mp tetR0_preimage_refTetrahedron (tetR0 y)).mpr h1
    exact (Set.ext_iff.mp tetR0_preimage_refTetrahedron (tetR0 (tetR0 y))).mpr h2

/-- `tetR0` preserves restricted Lebesgue measure on `refTetrahedron`. -/
theorem measurePreserving_tetR0_refTetrahedron :
    MeasurePreserving tetR0 (volume.restrict refTetrahedron)
      (volume.restrict refTetrahedron) :=
  measurePreserving_restrict_of_preimage tetR0 tetR0_preimage_refTetrahedron

private lemma isExactOrder_of_monomials {p J : ℕ} {ξ : Quadrature.QuadratureRule 3 J}
    (hm : ∀ e₀ e₁ e₂ : ℕ, e₀ + e₁ + e₂ ≤ p →
      ξ.eval (fun y ↦ y 0 ^ e₀ * y 1 ^ e₁ * y 2 ^ e₂) =
        ∫ y in refTetrahedron, y 0 ^ e₀ * y 1 ^ e₁ * y 2 ^ e₂) :
    ξ.IsExactOrder refTetrahedron p := by
  intro P hP
  have hfun : Quadrature.evalMvPoly P = fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [Quadrature.evalMvPoly_def]
    exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ P.support
  have hmono_int : ∀ s ∈ P.support,
      IntegrableOn (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)))
        refTetrahedron volume :=
    fun _ _ ↦ (Quadrature.continuous_evalMvPoly _).continuousOn.integrableOn_compact
      isCompact_refTetrahedron
  have heval_sum : ξ.eval (Quadrature.evalMvPoly P) =
      ∑ s ∈ P.support, ξ.eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) := by
    rw [hfun, Quadrature.QuadratureRule.eval_def]
    simp_rw [Finset.mul_sum, Quadrature.QuadratureRule.eval_def]; exact Finset.sum_comm
  rw [heval_sum, hfun, integral_finsetSum P.support hmono_int]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s 0 + s 1 + s 2 ≤ p := by
    have h1 : (s.sum fun _ e ↦ e) ≤ p := (Finset.le_sup hs).trans hP
    have h2 : (s.sum fun _ e ↦ e) = s 0 + s 1 + s 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three, add_assoc]
    omega
  have hmono_fn : Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) =
      fun y ↦ P.coeff s * (y 0 ^ s 0 * y 1 ^ s 1 * y 2 ^ s 2) := by
    ext y
    rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  rw [hmono_fn, ξ.eval_const_mul, integral_const_mul, hm (s 0) (s 1) (s 2) hs_le]

private lemma isExactOrder_one_refTetrahedron {J : ℕ} {ξ : Quadrature.QuadratureRule 3 J}
    (hw : ∑ j : Fin J, ξ.weights j = 8 / 3)
    (hn : ∀ i : Fin 3, ∑ j : Fin J, ξ.weights j * ξ.nodes j i = 0) :
    ξ.IsExactOrder refTetrahedron 1 := by
  refine isExactOrder_of_monomials fun e₀ e₁ e₂ hdeg ↦ ?_
  have hcases : (e₀ = 0 ∧ e₁ = 0 ∧ e₂ = 0) ∨ (e₀ = 1 ∧ e₁ = 0 ∧ e₂ = 0) ∨
      (e₀ = 0 ∧ e₁ = 1 ∧ e₂ = 0) ∨ (e₀ = 0 ∧ e₁ = 0 ∧ e₂ = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [pow_zero, mul_one]
    rw [ξ.eval_const, hw, setIntegral_const, Measure.real, volume_refTetrahedron_toReal,
      smul_eq_mul]
  · simpa [Quadrature.QuadratureRule.eval_def] using hn 0
  · simpa [Quadrature.QuadratureRule.eval_def] using hn 1
  · simpa [Quadrature.QuadratureRule.eval_def] using hn 2

private lemma measurableEmbedding_of_nodes_zero {J : ℕ} (hJ : 0 < J)
    {g : E³ → Quadrature.QuadratureRule 3 J} (hg : Measurable g)
    (h0 : ∀ x : E³, (g x).nodes ⟨0, hJ⟩ = x) :
    MeasurableEmbedding g := by
  let r : Quadrature.QuadratureRule 3 J → E³ := fun ξ ↦ ξ.nodes ⟨0, hJ⟩
  have hr : Measurable r :=
    (measurable_pi_apply ⟨0, hJ⟩).comp Quadrature.QuadratureRule.measurable_nodes
  have hleft : Function.LeftInverse r g := h0
  have hrange : MeasurableSet (Set.range g) := by
    have heq : Set.range g =
        (fun ξ ↦ (g (r ξ), ξ)) ⁻¹' Set.diagonal (Quadrature.QuadratureRule 3 J) := by
      ext ξ; simp only [Set.mem_range, Set.mem_preimage, Set.mem_diagonal_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, hleft x], fun h ↦ ⟨r ξ, h⟩⟩
    exact heq ▸ ((hg.comp hr).prodMk measurable_id) isClosed_diagonal.measurableSet
  refine ⟨hleft.injective, hg, fun s hs ↦ ?_⟩
  have himg : g '' s = Set.range g ∩ r ⁻¹' s := by
    ext ξ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hgx⟩ ↦ ⟨⟨x, hgx⟩, by simpa [← hgx, hleft x] using hx⟩,
      fun ⟨⟨x, hgx⟩, hrx⟩ ↦ ⟨x, by simpa [← hgx, hleft x] using hrx, hgx⟩⟩
  exact himg ▸ hrange.inter (hr hs)

private lemma ae_mem_image_of_measurableEmbedding {J : ℕ}
    {g : E³ → Quadrature.QuadratureRule 3 J} (hemb : MeasurableEmbedding g)
    {ν : Measure E³} {A : Set E³} (hA : MeasurableSet A) (hae : ∀ᵐ x ∂ν, x ∈ A) :
    ∀ᵐ ξ ∂(ν.map g), ξ ∈ g '' A := by
  rw [ae_iff]
  change (ν.map g) (g '' A)ᶜ = 0
  rw [Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr hA).compl]
  have hpre : g ⁻¹' (g '' A)ᶜ = Aᶜ := Set.ext fun x ↦
    ⟨fun h hx ↦ h ⟨x, hx, rfl⟩, fun hx ⟨y, hy, hgy⟩ ↦ hx (hemb.injective hgy ▸ hy)⟩
  rw [hpre]; exact ae_iff.mp hae

private lemma isUnbiasedRule_of_orbit4 {g : E³ → Quadrature.QuadratureRule 3 4}
    (hg : Measurable g) (h0 : ∀ x : E³, (g x).nodes 0 = x)
    (S : Fin 4 → E³ → E³)
    (hmp : ∀ k : Fin 4, MeasurePreserving (S k)
      (volume.restrict refTetrahedron) (volume.restrict refTetrahedron))
    (hembS : ∀ k : Fin 4, MeasurableEmbedding (S k))
    (heval : ∀ (x : E³) (f : E³ → ℝ), (g x).eval f = (2 / 3) * ∑ k : Fin 4, f (S k x)) :
    Quadrature.IsUnbiasedRule
      ((ProbabilityTheory.cond volume refTetrahedron).map g) refTetrahedron := by
  intro f hf
  have hemb := measurableEmbedding_of_nodes_zero (by decide) hg h0
  have hfk : ∀ k : Fin 4, IntegrableOn (fun x ↦ f (S k x)) refTetrahedron volume :=
    fun k ↦ ((hmp k).integrable_comp_emb (hembS k)).mpr hf
  have hc_top : (volume refTetrahedron)⁻¹ ≠ ⊤ := by
    rw [volume_refTetrahedron, ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc_zero : (volume refTetrahedron)⁻¹ ≠ 0 := by
    rw [volume_refTetrahedron, ENNReal.inv_ne_zero]; exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · rw [hemb.integrable_map_iff,
      (show ((fun ξ : Quadrature.QuadratureRule 3 4 ↦ ξ.eval f) ∘ g) =
        fun x ↦ (2 / 3) * ∑ k : Fin 4, f (S k x) from funext fun x ↦ heval x f)]
    exact (integrable_smul_measure hc_zero hc_top).mpr
      ((integrable_finsetSum Finset.univ fun k _ ↦ hfk k).const_mul _)
  · rw [hemb.integral_map]
    simp_rw [heval]
    rw [ProbabilityTheory.cond, integral_smul_measure, volume_refTetrahedron, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun k _ ↦ hfk k]
    have hterm : ∀ k : Fin 4,
        (∫ x in refTetrahedron, f (S k x)) = ∫ y in refTetrahedron, f y :=
      fun k ↦ (hmp k).integral_comp (hembS k) f
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Four-point order-1 quadrature rule $P_1^{\mathrm{tet}}$ on `refTetrahedron`
(`\label{subsub.p1.3d}`, line 660). -/
noncomputable def p1TetRule (x : E³) : Quadrature.QuadratureRule 3 4 :=
  ⟨![x, tetR0 x, tetR0 (tetR0 x), tetR0 (tetR0 (tetR0 x))], fun _ ↦ 2 / 3⟩
theorem p1TetRule_def (x : E³) :
    p1TetRule x =
      ⟨![x, tetR0 x, tetR0 (tetR0 x), tetR0 (tetR0 (tetR0 x))], fun _ ↦ 2 / 3⟩ := by rfl
@[simp, grind =] theorem p1TetRule_nodes (x : E³) :
    (p1TetRule x).nodes = ![x, tetR0 x, tetR0 (tetR0 x), tetR0 (tetR0 (tetR0 x))] := by rfl
@[simp, grind =] theorem p1TetRule_weights (x : E³) (j : Fin 4) :
    (p1TetRule x).weights j = 2 / 3 := by rfl
@[simp] theorem p1TetRule_eval (x : E³) (f : E³ → ℝ) :
    (p1TetRule x).eval f =
      (2 / 3) * (f x + f (tetR0 x) + f (tetR0 (tetR0 x)) + f (tetR0 (tetR0 (tetR0 x)))) := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_four]
  simp [p1TetRule_nodes, p1TetRule_weights]; ring

@[fun_prop] theorem continuous_p1TetRule : Continuous p1TetRule := by
  refine Quadrature.QuadratureRule.continuous_mk (continuous_pi fun j ↦ ?_) continuous_const
  fin_cases j <;> dsimp [p1TetRule] <;> fun_prop
@[fun_prop] theorem measurable_p1TetRule : Measurable p1TetRule :=
  continuous_p1TetRule.measurable

/-- `p1TetRule x` has nonnegative weights $2 / 3 \ge 0$. -/
theorem hasNonnegWeights_p1TetRule (x : E³) : (p1TetRule x).HasNonnegWeights :=
  fun _ ↦ by simp [p1TetRule_weights]; norm_num

/-- For $x \in T$, all four nodes of `p1TetRule x` lie in `refTetrahedron`. -/
theorem supportedIn_p1TetRule {x : E³} (hx : x ∈ refTetrahedron) :
    (p1TetRule x).SupportedIn refTetrahedron := by
  have h1 : tetR0 x ∈ refTetrahedron := tetR0_image_refTetrahedron ▸ Set.mem_image_of_mem _ hx
  have h2 : tetR0 (tetR0 x) ∈ refTetrahedron :=
    tetR0_image_refTetrahedron ▸ Set.mem_image_of_mem _ h1
  have h3 : tetR0 (tetR0 (tetR0 x)) ∈ refTetrahedron :=
    tetR0_image_refTetrahedron ▸ Set.mem_image_of_mem _ h2
  intro j; fin_cases j <;> simpa [p1TetRule_nodes]

/-- Deterministic order-1 exactness of `p1TetRule x` on `refTetrahedron` for all $x \in E^3$. -/
theorem isExactOrder_p1TetRule_one (x : E³) :
    (p1TetRule x).IsExactOrder refTetrahedron 1 := by
  refine isExactOrder_one_refTetrahedron ?_ ?_
  · simp [p1TetRule_weights]; norm_num
  · intro i
    have horb := congrArg (fun z : E³ ↦ z i) (sum_tetR0_orbit x)
    simp only [PiLp.add_apply, PiLp.zero_apply] at horb
    rw [Fin.sum_univ_four]; dsimp [p1TetRule]; linarith

/-- Stochastic order-1 exactness of any pushforward along `p1TetRule`. -/
theorem isStochasticOrder_map_p1TetRule_one (ν : Measure E³) :
    Quadrature.IsStochasticOrder (ν.map p1TetRule) refTetrahedron 1 := by
  rw [Quadrature.isStochasticOrder_iff]
  have hemb := measurableEmbedding_of_nodes_zero (by decide) measurable_p1TetRule
    (fun x ↦ by simp [p1TetRule_nodes])
  filter_upwards [ae_mem_image_of_measurableEmbedding hemb MeasurableSet.univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)] with ξ hξ
  rcases hξ with ⟨x, -, rfl⟩; exact isExactOrder_p1TetRule_one x

/-- Unbiasedness of $P_1^{\mathrm{tet}}$ under uniform sampling on `refTetrahedron`
(Equation (23)). -/
theorem isUnbiasedRule_map_p1TetRule :
    Quadrature.IsUnbiasedRule
      ((ProbabilityTheory.cond volume refTetrahedron).map p1TetRule) refTetrahedron := by
  have hmp : ∀ k : ℕ, MeasurePreserving (tetR0^[k])
      (volume.restrict refTetrahedron) (volume.restrict refTetrahedron) := by
    intro k; induction k with
    | zero => exact MeasurePreserving.id _
    | succ k ih => exact ih.comp measurePreserving_tetR0_refTetrahedron
  have hemb_R : ∀ k : ℕ, MeasurableEmbedding (tetR0^[k]) := by
    intro k; induction k with
    | zero => exact MeasurableEmbedding.id
    | succ k ih => exact ih.comp tetR0.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  exact isUnbiasedRule_of_orbit4 measurable_p1TetRule (fun x ↦ by simp [p1TetRule_nodes])
    (fun k x ↦ (tetR0^[k.val]) x) (fun k ↦ hmp k.val) (fun k ↦ hemb_R k.val)
    (fun x f ↦ by rw [p1TetRule_eval, Fin.sum_univ_four]; rfl)

/-- All four matrices in `kleinDiagMatrices` are pairwise distinct. -/
theorem injective_kleinDiagMatrices : Function.Injective kleinDiagMatrices := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hij;
        simp [kleinDiagMatrices] at h0; exfalso; linarith)
    | (have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hij;
        simp [kleinDiagMatrices] at h1; exfalso; linarith)

/-- **Compiled-source discrepancy witness** (refuting line 681, *"that are not closed under
multiplication"*): the four diagonal matrices $R_1, R_2, R_3, R_4$ of Equation (24) **are** closed
under matrix multiplication (Klein four-group $V_4 \cong \mathbb{Z}/2 \times \mathbb{Z}/2$). -/
theorem kleinDiagMatrices_mul_closed (i j : Fin 4) :
    ∃ k : Fin 4, kleinDiagMatrices i * kleinDiagMatrices j = kleinDiagMatrices k := by
  let tbl : Fin 4 → Fin 4 → Fin 4
    | 0, x => x
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
    | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  refine ⟨tbl i j, ?_⟩
  fin_cases i <;> fin_cases j <;>
    (ext r s; fin_cases r <;> fin_cases s <;> simp [tbl, kleinDiagMatrices])

/-- Zero-sum identity $\sum_{k=1}^4 R_k = 0$ for `kleinDiagMatrices`. -/
theorem sum_kleinDiagMatrices : ∑ k : Fin 4, kleinDiagMatrices k = 0 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_four, kleinDiagMatrices]

/-- Zero-sum orbit identity $\sum_{k=0}^3 R_k x = 0$ for `kleinIsometry`. -/
theorem sum_kleinIsometry_apply (x : E³) : ∑ k : Fin 4, kleinIsometry k x = 0 := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp [Fin.sum_univ_four, PiLp.add_apply, kleinDiagMatrices]

/-- Four-point order-1 quadrature rule built from the Klein four-group $V_4 \subset SO(3)$
(lines 677–680). -/
noncomputable def kleinTetRule (x : E³) : Quadrature.QuadratureRule 3 4 :=
  ⟨fun k ↦ kleinIsometry k x, fun _ ↦ 2 / 3⟩
theorem kleinTetRule_def (x : E³) :
    kleinTetRule x = ⟨fun k ↦ kleinIsometry k x, fun _ ↦ 2 / 3⟩ := by rfl
@[fun_prop] theorem continuous_kleinTetRule : Continuous kleinTetRule :=
  Quadrature.QuadratureRule.continuous_mk
    (continuous_pi fun k ↦ (kleinIsometry k).continuous) continuous_const
@[fun_prop] theorem measurable_kleinTetRule : Measurable kleinTetRule :=
  continuous_kleinTetRule.measurable

/-- Deterministic order-1 exactness of `kleinTetRule x` on `refTetrahedron`. -/
theorem isExactOrder_kleinTetRule_one (x : E³) :
    (kleinTetRule x).IsExactOrder refTetrahedron 1 := by
  refine isExactOrder_one_refTetrahedron ?_ ?_
  · simp [kleinTetRule]; norm_num
  · intro i
    have horb := congrArg (fun z : E³ ↦ z i) (sum_kleinIsometry_apply x)
    rw [Fin.sum_univ_four] at horb ⊢
    simp only [PiLp.add_apply, PiLp.zero_apply] at horb
    dsimp [kleinTetRule]; linarith

/-- Unbiasedness of `kleinTetRule` under uniform sampling on `refTetrahedron`. -/
theorem isUnbiasedRule_map_kleinTetRule :
    Quadrature.IsUnbiasedRule
      ((ProbabilityTheory.cond volume refTetrahedron).map kleinTetRule) refTetrahedron :=
  isUnbiasedRule_of_orbit4 measurable_kleinTetRule (fun x ↦ by simp [kleinTetRule])
    (fun k x ↦ kleinIsometry k x)
    (fun k ↦ measurePreserving_restrict_of_preimage (kleinIsometry k)
      (kleinIsometry_preimage_refTetrahedron k))
    (fun k ↦ (kleinIsometry k).toHomeomorph.toMeasurableEquiv.measurableEmbedding)
    (fun _ _ ↦ by rw [Quadrature.QuadratureRule.eval_def, Finset.mul_sum]; rfl)

/-- The closed three-dimensional unit cube $[0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCube3 : Set E³ := {x | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1}
theorem unitCube3_def : unitCube3 = {x | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_unitCube3_iff {x : E³} :
    x ∈ unitCube3 ↔ ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

private noncomputable def halfShiftElem : Quadrature.AffineElement 3 :=
  scaleShiftElem (1 / 2) (by norm_num) (vec3 (1 / 2) (1 / 2) (1 / 2))

private lemma halfShiftElem_region_symmCube :
    halfShiftElem.region (Quadrature.symmCube 3) = unitCube3 := by
  ext x; rw [Quadrature.AffineElement.region_def, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2
    rw [Set.mem_Icc] at hz0 hz1 hz2
    simp only [halfShiftElem, scaleShiftElem_toMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> (dsimp [vec3]; exact ⟨by linarith, by linarith⟩)
  · intro hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    rw [Set.mem_Icc] at h0 h1 h2
    refine ⟨vec3 (2 * x 0 - 1) (2 * x 1 - 1) (2 * x 2 - 1), fun i ↦ ?_, ?_⟩
    · fin_cases i <;> (rw [Set.mem_Icc]; dsimp [vec3]; exact ⟨by linarith, by linarith⟩)
    · refine ext_fin3 ?_ ?_ ?_ <;>
        (rw [halfShiftElem, scaleShiftElem_toMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
          simp [vec3]; ring)

/-- `unitCube3` is compact. -/
theorem isCompact_unitCube3 : IsCompact unitCube3 :=
  halfShiftElem_region_symmCube ▸
    (Quadrature.isCompact_symmCube 3).image halfShiftElem.continuous_toMap
/-- `unitCube3` is closed. -/
theorem isClosed_unitCube3 : IsClosed unitCube3 := isCompact_unitCube3.isClosed
@[simp] theorem closure_unitCube3 : closure unitCube3 = unitCube3 := isClosed_unitCube3.closure_eq
/-- `unitCube3` is Borel measurable. -/
theorem measurableSet_unitCube3 : MeasurableSet unitCube3 := isClosed_unitCube3.measurableSet
/-- `unitCube3` is bounded. -/
theorem isBounded_unitCube3 : Bornology.IsBounded unitCube3 := isCompact_unitCube3.isBounded
/-- `unitCube3` is convex. -/
theorem convex_unitCube3 : Convex ℝ unitCube3 :=
  halfShiftElem_region_symmCube ▸ halfShiftElem.convex_image_toMap (Quadrature.convex_symmCube 3)
/-- Lebesgue volume of `unitCube3` equals $1$. -/
@[simp] theorem volume_unitCube3 : volume unitCube3 = 1 := by
  rw [← halfShiftElem_region_symmCube, halfShiftElem.volume_region, Quadrature.volume_symmCube 3]
  have hd : halfShiftElem.det = (1 / 2 : ℝ) ^ 3 := scaleShiftElem_det _ _ _
  rw [hd, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
/-- Real Lebesgue volume of `unitCube3` equals $1$. -/
theorem volume_unitCube3_toReal : (volume unitCube3).toReal = 1 := by
  rw [volume_unitCube3, ENNReal.toReal_one]

/-- Devroye 3D barycentric uniform sampler mapping $a \in [0, 1]^3$ to `refTetrahedron` by sorting
$(a_0, a_1, a_2)$ into $u_0 \le u_1 \le u_2$ and forming
$u_0 v_0 + (u_1 - u_0) v_1 + (u_2 - u_1) v_2 + (1 - u_2) v_3$
(lines 682–686, repairing the undefined typo $1 - a_4$ on line 684 to $1 - u_2$). -/
noncomputable def tetBarycentricSample (a : E³) : E³ :=
  let u0 := min (a 0) (min (a 1) (a 2))
  let u2 := max (a 0) (max (a 1) (a 2))
  let u1 := a 0 + a 1 + a 2 - u0 - u2
  u0 • tetVertex0 + (u1 - u0) • tetVertex1 + (u2 - u1) • tetVertex2 + (1 - u2) • tetVertex3
theorem tetBarycentricSample_def (a : E³) :
    tetBarycentricSample a =
      let u0 := min (a 0) (min (a 1) (a 2))
      let u2 := max (a 0) (max (a 1) (a 2))
      let u1 := a 0 + a 1 + a 2 - u0 - u2
      u0 • tetVertex0 + (u1 - u0) • tetVertex1 + (u2 - u1) • tetVertex2 + (1 - u2) • tetVertex3 :=
  by rfl

@[fun_prop] theorem continuous_tetBarycentricSample : Continuous tetBarycentricSample := by
  unfold tetBarycentricSample
  have hc : ∀ i : Fin 3, Continuous (fun a : E³ ↦ a i) := fun i ↦ (EuclideanSpace.proj i).continuous
  fun_prop
@[fun_prop] theorem measurable_tetBarycentricSample : Measurable tetBarycentricSample :=
  continuous_tetBarycentricSample.measurable

private lemma sort3_bounds (a : E³) :
    let u0 := min (a 0) (min (a 1) (a 2))
    let u2 := max (a 0) (max (a 1) (a 2))
    let u1 := a 0 + a 1 + a 2 - u0 - u2
    u0 ≤ u1 ∧ u1 ≤ u2 := by
  dsimp only
  rcases min_choice (a 1) (a 2) with hm1 | hm1 <;> rcases max_choice (a 1) (a 2) with hx1 | hx1
  all_goals
    rw [hm1, hx1]
    rcases min_choice (a 0) _ with hm0 | hm0 <;> rcases max_choice (a 0) _ with hx0 | hx0
    all_goals
      rw [hm0, hx0]
      constructor <;>
        linarith [min_le_left (a 1) (a 2), min_le_right (a 1) (a 2),
          le_max_left (a 1) (a 2), le_max_right (a 1) (a 2),
          min_le_left (a 0) (a 1), min_le_right (a 0) (a 1),
          min_le_left (a 0) (a 2), min_le_right (a 0) (a 2),
          le_max_left (a 0) (a 1), le_max_right (a 0) (a 1),
          le_max_left (a 0) (a 2), le_max_right (a 0) (a 2)]

/-- `tetBarycentricSample` maps `[0, 1]^3` into `refTetrahedron`. -/
theorem tetBarycentricSample_mem_refTetrahedron {a : E³} (ha : a ∈ unitCube3) :
    tetBarycentricSample a ∈ refTetrahedron := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := tetVertices_mem_refTetrahedron
  obtain ⟨hle1, hle2⟩ := sort3_bounds a
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  rw [Set.mem_Icc] at h0 h1 h2
  let u0 := min (a 0) (min (a 1) (a 2))
  let u2 := max (a 0) (max (a 1) (a 2))
  let u1 := a 0 + a 1 + a 2 - u0 - u2
  rw [tetBarycentricSample_def]
  exact mem_convex_combo4 convex_refTetrahedron hv0 hv1 hv2 hv3
    (le_min h0.1 (le_min h1.1 h2.1)) (by dsimp [u0, u1, u2] at *; linarith)
    (by dsimp [u0, u1, u2] at *; linarith) (sub_nonneg.mpr (max_le h0.2 (max_le h1.2 h2.2)))
    (by ring)

private noncomputable def permIso (σ : Equiv.Perm (Fin 3)) : E³ ≃ₗᵢ[ℝ] E³ where
  toFun a := WithLp.toLp 2 (fun i ↦ a (σ i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun b := WithLp.toLp 2 (fun i ↦ b (σ.symm i))
  left_inv a := by ext i; simp
  right_inv b := by ext i; simp
  norm_map' a := by
    have hsq : ‖(WithLp.toLp 2 (fun i ↦ a (σ i)) : E³)‖ ^ 2 = ‖a‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Equiv.sum_comp σ (fun i ↦ ‖a i‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
@[simp] private lemma permIso_apply (σ : Equiv.Perm (Fin 3)) (a : E³) (i : Fin 3) :
    permIso σ a i = a (σ i) := rfl

private lemma tetBarycentricSample_permIso (σ : Equiv.Perm (Fin 3)) (a : E³) :
    tetBarycentricSample (permIso σ a) = tetBarycentricSample a := by
  let mn : E³ → ℝ := fun b ↦ min (b 0) (min (b 1) (b 2))
  let mx : E³ → ℝ := fun b ↦ max (b 0) (max (b 1) (b 2))
  have hmn_le : ∀ (b : E³) (i : Fin 3), mn b ≤ b i := fun b i ↦ by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hmx_ge : ∀ (b : E³) (i : Fin 3), b i ≤ mx b := fun b i ↦ by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hmn_step : ∀ (τ : Equiv.Perm (Fin 3)) (b : E³), mn b ≤ mn (permIso τ b) := fun τ b ↦
    le_min (hmn_le b (τ 0)) (le_min (hmn_le b (τ 1)) (hmn_le b (τ 2)))
  have hmx_step : ∀ (τ : Equiv.Perm (Fin 3)) (b : E³), mx (permIso τ b) ≤ mx b := fun τ b ↦
    max_le (hmx_ge b (τ 0)) (max_le (hmx_ge b (τ 1)) (hmx_ge b (τ 2)))
  have hmn_eq : mn (permIso σ a) = mn a := by
    refine le_antisymm ?_ (hmn_step σ a)
    have hstep := hmn_step σ.symm (permIso σ a)
    have hback : permIso σ.symm (permIso σ a) = a := ext_fin3 (by simp) (by simp) (by simp)
    rwa [hback] at hstep
  have hmx_eq : mx (permIso σ a) = mx a := by
    refine le_antisymm (hmx_step σ a) ?_
    have hstep := hmx_step σ.symm (permIso σ a)
    have hback : permIso σ.symm (permIso σ a) = a := ext_fin3 (by simp) (by simp) (by simp)
    rwa [hback] at hstep
  have hsum_eq : permIso σ a 0 + permIso σ a 1 + permIso σ a 2 = a 0 + a 1 + a 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp σ (fun i ↦ a i)
  rw [tetBarycentricSample_def, tetBarycentricSample_def]
  change mn (permIso σ a) • tetVertex0 +
      (permIso σ a 0 + permIso σ a 1 + permIso σ a 2 - mn (permIso σ a) -
        mx (permIso σ a) - mn (permIso σ a)) • tetVertex1 +
      (mx (permIso σ a) -
        (permIso σ a 0 + permIso σ a 1 + permIso σ a 2 - mn (permIso σ a) -
          mx (permIso σ a))) • tetVertex2 +
      (1 - mx (permIso σ a)) • tetVertex3 = _
  rw [hmn_eq, hmx_eq, hsum_eq]

private def baryBaseMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, -2], ![2, -2, 2], ![0, 2, 0]]
private lemma det_baryBaseMatrix : baryBaseMatrix.det = -16 := by
  rw [Matrix.det_fin_three]; simp [baryBaseMatrix]; norm_num
private noncomputable def baryBaseCLE : E³ ≃L[ℝ] E³ :=
  baryBaseMatrix.toEuclideanCLE (by rw [det_baryBaseMatrix]; norm_num)
private noncomputable def baryBaseHomeomorph : E³ ≃ₜ E³ where
  toFun s := tetVertex3 + baryBaseCLE s
  invFun x := baryBaseCLE.symm (x - tetVertex3)
  left_inv s := by simp
  right_inv x := by simp
  continuous_toFun := continuous_const.add baryBaseCLE.continuous
  continuous_invFun := baryBaseCLE.symm.continuous.comp (continuous_id.sub continuous_const)

private lemma baryBaseHomeomorph_coords (s : E³) :
    baryBaseHomeomorph s 0 = 1 + 2 * s 0 - 2 * s 2 ∧
      baryBaseHomeomorph s 1 = -1 + 2 * s 0 - 2 * s 1 + 2 * s 2 ∧
      baryBaseHomeomorph s 2 = -1 + 2 * s 1 := by
  have hc : ∀ i : Fin 3, baryBaseCLE s i = ∑ j : Fin 3, baryBaseMatrix i j * s j := fun i ↦ by
    change ((baryBaseMatrix.toEuclideanCLE _ : E³ →L[ℝ] E³) s) i = _
    rw [Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · change tetVertex3 0 + baryBaseCLE s 0 = _; rw [hc]
    simp [baryBaseMatrix, Fin.sum_univ_three]; ring
  · change tetVertex3 1 + baryBaseCLE s 1 = _; rw [hc]
    simp [baryBaseMatrix, Fin.sum_univ_three]; ring
  · change tetVertex3 2 + baryBaseCLE s 2 = _; rw [hc]
    simp [baryBaseMatrix, Fin.sum_univ_three]

private lemma tetBarycentricSample_eq_baryBase_of_sorted {s : E³}
    (h01 : s 0 ≤ s 1) (h12 : s 1 ≤ s 2) :
    tetBarycentricSample s = baryBaseHomeomorph s := by
  have hmn : min (s 0) (min (s 1) (s 2)) = s 0 := by rw [min_eq_left h12, min_eq_left h01]
  have hmx : max (s 0) (max (s 1) (s 2)) = s 2 := by
    rw [max_eq_right h12, max_eq_right (h01.trans h12)]
  obtain ⟨c0, c1, c2⟩ := baryBaseHomeomorph_coords s
  rw [tetBarycentricSample_def]
  refine ext_fin3 ?_ ?_ ?_ <;>
    (simp only [hmn, hmx, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      tetVertex0_apply_zero, tetVertex1_apply_zero, tetVertex2_apply_zero, tetVertex3_apply_zero,
      tetVertex0_apply_one, tetVertex1_apply_one, tetVertex2_apply_one, tetVertex3_apply_one,
      tetVertex0_apply_two, tetVertex1_apply_two, tetVertex2_apply_two, tetVertex3_apply_two,
      c0, c1, c2]; ring)

private lemma map_baryBaseHomeomorph_volume :
    Measure.map baryBaseHomeomorph (volume : Measure E³) = ENNReal.ofReal (1 / 16) • volume := by
  have hcomp : (baryBaseHomeomorph : E³ → E³) =
      (fun u ↦ tetVertex3 + u) ∘ (baryBaseCLE.toLinearMap : E³ → E³) := funext fun _ ↦ rfl
  have hmeasL : Measurable (baryBaseCLE.toLinearMap : E³ → E³) := baryBaseCLE.continuous.measurable
  have hdet : LinearMap.det baryBaseCLE.toLinearMap = -16 := by
    rw [baryBaseCLE, Matrix.det_toEuclideanCLE, det_baryBaseMatrix]
  have hdet_ne : LinearMap.det baryBaseCLE.toLinearMap ≠ 0 := by rw [hdet]; norm_num
  rw [hcomp, ← Measure.map_map (measurable_const_add tetVertex3) hmeasL,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, hdet,
    Measure.map_smul _ (measurable_const_add tetVertex3).aemeasurable, map_add_left_eq_self]
  norm_num

/-- **Uniformity of the Devroye 3D barycentric sampler** (lines 682–686): pushing forward the
uniform distribution on $[0, 1]^3$ along `tetBarycentricSample` yields the uniform distribution
`ProbabilityTheory.cond volume refTetrahedron` on `refTetrahedron`. -/
theorem map_tetBarycentricSample_cond_unitCube3 :
    (ProbabilityTheory.cond volume unitCube3).map tetBarycentricSample =
      ProbabilityTheory.cond volume refTetrahedron := by
  let ordSimplex : Set E³ :=
    {s | 0 < s 0} ∩ {s | s 0 < s 1} ∩ {s | s 1 < s 2} ∩ {s | s 2 < 1}
  let chamber : Equiv.Perm (Fin 3) → Set E³ := fun σ ↦ permIso σ ⁻¹' ordSimplex
  let openTet : Set E³ :=
    {x | x 0 + x 1 - x 2 < 1} ∩ {x | x 0 - x 1 + x 2 < 1} ∩
      {x | -x 0 + x 1 + x 2 < 1} ∩ {x | -x 0 - x 1 - x 2 < 1}
  have hc : ∀ i : Fin 3, Continuous (fun x : E³ ↦ x i) := fun i ↦ (EuclideanSpace.proj i).continuous
  have hord_open : IsOpen ordSimplex :=
    (((isOpen_lt continuous_const (hc 0)).inter (isOpen_lt (hc 0) (hc 1))).inter
      (isOpen_lt (hc 1) (hc 2))).inter (isOpen_lt (hc 2) continuous_const)
  have hpre_openTet : baryBaseHomeomorph ⁻¹' openTet = ordSimplex := by
    ext s; obtain ⟨c0, c1, c2⟩ := baryBaseHomeomorph_coords s
    simp only [Set.mem_preimage, openTet, ordSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq,
      c0, c1, c2]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩⟩
  have hmem_ch : ∀ (σ : Equiv.Perm (Fin 3)) (a : E³),
      a ∈ chamber σ ↔ 0 < a (σ 0) ∧ a (σ 0) < a (σ 1) ∧ a (σ 1) < a (σ 2) ∧ a (σ 2) < 1 := by
    intro σ a
    simp only [chamber, Set.mem_preimage, ordSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq,
      permIso_apply, and_assoc]
  have hdisj_ch : Pairwise (Disjoint on chamber) := by
    intro σ τ hστ; change Disjoint (chamber σ) (chamber τ); rw [Set.disjoint_left]
    intro a haσ haτ
    rw [hmem_ch] at haσ haτ
    have hbij : StrictMono (fun i : Fin 3 ↦ a (σ i)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · exact haσ.2.1
      · exact haσ.2.1.trans haσ.2.2.1
      · exact haσ.2.2.1
    have hbij' : StrictMono (fun i : Fin 3 ↦ a (τ i)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · exact haτ.2.1
      · exact haτ.2.1.trans haτ.2.2.1
      · exact haτ.2.2.1
    let π : Equiv.Perm (Fin 3) := σ.symm * τ
    have hπ_mono : StrictMono π := fun i j hij ↦
      hbij.lt_iff_lt.mp (by simpa [π, Equiv.Perm.mul_apply] using hbij' hij)
    have h01 : (π 0).val < (π 1).val := hπ_mono (by decide)
    have h12 : (π 1).val < (π 2).val := hπ_mono (by decide)
    have h2 : (π 2).val < 3 := (π 2).isLt
    have hπ_id : ∀ i : Fin 3, π i = i := fun i ↦ by
      fin_cases i <;> apply Fin.ext <;> dsimp <;> omega
    exact hστ (Equiv.ext fun i ↦ by
      simpa [π, Equiv.Perm.mul_apply] using (congrArg σ (hπ_id i)).symm)
  have hch_sub : (⋃ σ : Equiv.Perm (Fin 3), chamber σ) ⊆ unitCube3 := by
    rintro a ha i
    rcases Set.mem_iUnion.mp ha with ⟨σ, haσ⟩
    rw [hmem_ch] at haσ
    obtain ⟨j, hj⟩ := σ.surjective i
    subst hj
    match j with
    | 0 => exact ⟨by linarith [haσ.1], by linarith [haσ.2.1, haσ.2.2.1, haσ.2.2.2]⟩
    | 1 => exact ⟨by linarith [haσ.1, haσ.2.1], by linarith [haσ.2.2.1, haσ.2.2.2]⟩
    | 2 => exact ⟨by linarith [haσ.1, haσ.2.1, haσ.2.2.1], by linarith [haσ.2.2.2]⟩
  have hdiff_cube_null : volume (unitCube3 \ ⋃ σ : Equiv.Perm (Fin 3), chamber σ) = 0 := by
    let H : Set E³ :=
      {a | 1 * a 0 + 0 * a 1 + 0 * a 2 = 0} ∪ {a | 0 * a 0 + 1 * a 1 + 0 * a 2 = 0} ∪
        {a | 0 * a 0 + 0 * a 1 + 1 * a 2 = 0} ∪ {a | 1 * a 0 + 0 * a 1 + 0 * a 2 = 1} ∪
        {a | 0 * a 0 + 1 * a 1 + 0 * a 2 = 1} ∪ {a | 0 * a 0 + 0 * a 1 + 1 * a 2 = 1} ∪
        {a | 1 * a 0 + -1 * a 1 + 0 * a 2 = 0} ∪ {a | 1 * a 0 + 0 * a 1 + -1 * a 2 = 0} ∪
        {a | 0 * a 0 + 1 * a 1 + -1 * a 2 = 0}
    have hH_null : volume H = 0 :=
      measure_union_null (measure_union_null (measure_union_null (measure_union_null
        (measure_union_null (measure_union_null (measure_union_null (measure_union_null
          (volume_linearEq_eq_zero (by norm_num) 0) (volume_linearEq_eq_zero (by norm_num) 0))
          (volume_linearEq_eq_zero (by norm_num) 0)) (volume_linearEq_eq_zero (by norm_num) 1))
          (volume_linearEq_eq_zero (by norm_num) 1)) (volume_linearEq_eq_zero (by norm_num) 1))
          (volume_linearEq_eq_zero (by norm_num) 0)) (volume_linearEq_eq_zero (by norm_num) 0))
          (volume_linearEq_eq_zero (by norm_num) 0)
    refine measure_mono_null (fun a ⟨ha_cube, ha_not⟩ ↦ ?_) hH_null
    by_contra ha_H
    simp only [H, Set.mem_union, Set.mem_ofPred_eq, not_or] at ha_H
    rcases ha_H with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h10⟩, h20⟩, h01'⟩, h11'⟩, h21'⟩, hd01⟩, hd02⟩, hd12⟩
    have hc0 := ha_cube 0; have hc1 := ha_cube 1; have hc2 := ha_cube 2
    rw [Set.mem_Icc] at hc0 hc1 hc2
    have hp0 : 0 < a 0 := lt_of_le_of_ne hc0.1 (fun h ↦ h00 (by linarith))
    have hp1 : 0 < a 1 := lt_of_le_of_ne hc1.1 (fun h ↦ h10 (by linarith))
    have hp2 : 0 < a 2 := lt_of_le_of_ne hc2.1 (fun h ↦ h20 (by linarith))
    have hq0 : a 0 < 1 := lt_of_le_of_ne hc0.2 (fun h ↦ h01' (by linarith))
    have hq1 : a 1 < 1 := lt_of_le_of_ne hc1.2 (fun h ↦ h11' (by linarith))
    have hq2 : a 2 < 1 := lt_of_le_of_ne hc2.2 (fun h ↦ h21' (by linarith))
    apply ha_not; rw [Set.mem_iUnion]
    let π201 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    let π120 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
    have h201 : π201 0 = 2 ∧ π201 1 = 0 ∧ π201 2 = 1 := by decide
    have h120 : π120 0 = 1 ∧ π120 1 = 2 ∧ π120 2 = 0 := by decide
    have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
        Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    have hs01 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
        Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have hs02 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
        Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
    rcases lt_or_gt_of_ne (fun h : a 0 = a 1 ↦ hd01 (by linarith)) with l01 | g01
    · rcases lt_or_gt_of_ne (fun h : a 1 = a 2 ↦ hd12 (by linarith)) with l12 | g12
      · exact ⟨1, (hmem_ch 1 a).mpr ⟨hp0, l01, l12, hq2⟩⟩
      · rcases lt_or_gt_of_ne (fun h : a 0 = a 2 ↦ hd02 (by linarith)) with l02 | g02
        · refine ⟨Equiv.swap 1 2, (hmem_ch _ a).mpr ?_⟩
          rw [hs12.1, hs12.2.1, hs12.2.2]; exact ⟨hp0, l02, g12, hq1⟩
        · refine ⟨π201, (hmem_ch π201 a).mpr ?_⟩
          rw [h201.1, h201.2.1, h201.2.2]; exact ⟨hp2, g02, l01, hq1⟩
    · rcases lt_or_gt_of_ne (fun h : a 0 = a 2 ↦ hd02 (by linarith)) with l02 | g02
      · refine ⟨Equiv.swap 0 1, (hmem_ch _ a).mpr ?_⟩
        rw [hs01.1, hs01.2.1, hs01.2.2]; exact ⟨hp1, g01, l02, hq2⟩
      · rcases lt_or_gt_of_ne (fun h : a 1 = a 2 ↦ hd12 (by linarith)) with l12 | g12
        · refine ⟨π120, (hmem_ch π120 a).mpr ?_⟩
          rw [h120.1, h120.2.1, h120.2.2]; exact ⟨hp1, l12, g02, hq0⟩
        · refine ⟨Equiv.swap 0 2, (hmem_ch _ a).mpr ?_⟩
          rw [hs02.1, hs02.2.1, hs02.2.2]; exact ⟨hp2, g12, g01, hq0⟩
  have hdiff_tet_null : volume (refTetrahedron \ openTet) = 0 := by
    let P : Set E³ :=
      {y | 1 * y 0 + 1 * y 1 + -1 * y 2 = 1} ∪ {y | 1 * y 0 + -1 * y 1 + 1 * y 2 = 1} ∪
        {y | -1 * y 0 + 1 * y 1 + 1 * y 2 = 1} ∪ {y | -1 * y 0 + -1 * y 1 + -1 * y 2 = 1}
    have hP_null : volume P = 0 :=
      measure_union_null (measure_union_null (measure_union_null
        (volume_linearEq_eq_zero (by norm_num) 1) (volume_linearEq_eq_zero (by norm_num) 1))
        (volume_linearEq_eq_zero (by norm_num) 1)) (volume_linearEq_eq_zero (by norm_num) 1)
    refine measure_mono_null (fun y ⟨hy, hnot⟩ ↦ ?_) hP_null
    rw [mem_refTetrahedron_iff] at hy
    simp only [openTet, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_lt] at hnot
    simp only [P, Set.mem_union, Set.mem_ofPred_eq]
    rcases hnot with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (by linarith)))
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)
  have hopenTet_sub : openTet ⊆ refTetrahedron := fun x hx ↦
    mem_refTetrahedron_iff.mpr ⟨hx.1.1.1.le, hx.1.1.2.le, hx.1.2.le, hx.2.le⟩
  have hrest_cube : volume.restrict unitCube3 =
      volume.restrict (⋃ σ : Equiv.Perm (Fin 3), chamber σ) :=
    Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp (by
      rw [symmDiff_of_ge hch_sub]; exact hdiff_cube_null))
  have hrest_tet : volume.restrict openTet = volume.restrict refTetrahedron :=
    Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp (by
      rw [symmDiff_comm, symmDiff_of_ge hopenTet_sub]; exact hdiff_tet_null))
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply measurable_tetBarycentricSample hE, ProbabilityTheory.cond,
    volume_unitCube3, inv_one, one_smul, hrest_cube,
    Measure.restrict_apply (measurable_tetBarycentricSample hE), Set.inter_iUnion,
    measure_iUnion (fun σ τ hστ ↦ (hdisj_ch hστ).mono inf_le_right inf_le_right)
      (fun σ ↦ (measurable_tetBarycentricSample hE).inter
        (hord_open.preimage (permIso σ).continuous).measurableSet),
    tsum_fintype]
  have hch_eq : ∀ σ : Equiv.Perm (Fin 3),
      volume (tetBarycentricSample ⁻¹' E ∩ chamber σ) =
        ENNReal.ofReal (1 / 16) * volume (E ∩ openTet) := fun σ ↦ by
    have hpre_σ : tetBarycentricSample ⁻¹' E ∩ chamber σ =
        permIso σ ⁻¹' (tetBarycentricSample ⁻¹' E ∩ ordSimplex) := by
      ext a; simp only [chamber, Set.mem_inter_iff, Set.mem_preimage, tetBarycentricSample_permIso]
    have hmp_σ := (permIso σ).measurePreserving.measure_preimage
      ((measurable_tetBarycentricSample hE).inter hord_open.measurableSet).nullMeasurableSet
    have hord_eq : tetBarycentricSample ⁻¹' E ∩ ordSimplex =
        baryBaseHomeomorph ⁻¹' (E ∩ openTet) := by
      ext s; constructor
      · rintro ⟨hsE, hsO⟩
        have hsort := tetBarycentricSample_eq_baryBase_of_sorted hsO.1.1.2.le hsO.1.2.le
        have hsO' : baryBaseHomeomorph s ∈ openTet := by
          change s ∈ baryBaseHomeomorph ⁻¹' openTet; rw [hpre_openTet]; exact hsO
        exact ⟨by simpa [← hsort] using hsE, hsO'⟩
      · rintro ⟨hsE, hsO⟩
        have hsO' : s ∈ ordSimplex := by rw [← hpre_openTet]; exact hsO
        have hsort := tetBarycentricSample_eq_baryBase_of_sorted hsO'.1.1.2.le hsO'.1.2.le
        exact ⟨by simpa [hsort] using hsE, hsO'⟩
    have hbary_map := baryBaseHomeomorph.toMeasurableEquiv.map_apply
      (μ := (volume : Measure E³)) (E ∩ openTet)
    change Measure.map baryBaseHomeomorph volume (E ∩ openTet) =
      volume (⇑baryBaseHomeomorph ⁻¹' (E ∩ openTet)) at hbary_map
    rw [hpre_σ, hmp_σ, hord_eq, ← hbary_map, map_baryBaseHomeomorph_volume, smul_apply,
      smul_eq_mul]
  simp_rw [hch_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hvol_tet : volume (E ∩ openTet) = (volume.restrict refTetrahedron) E := by
    rw [← Measure.restrict_apply hE, hrest_tet]
  rw [hvol_tet, ProbabilityTheory.cond, volume_refTetrahedron, smul_apply, smul_eq_mul,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num [Nat.factorial]
  rw [h6, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

end Papers.arxiv_2504_11976

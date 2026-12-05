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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Papers.arxiv_2501_13058.Geometry
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial

/-!
# Perspective Four-Point Problem: Topology, Rigidity, Cayley--Menger Volume, and Non-Algebraicity

This module completes the formalization of Section 4 (`\S\ref{s:first-equations}`) of David Lehavi
and Brian Osserman, *A polynomial formula for the perspective four points problem*
(`arXiv:2501.13058v2`), building on `Papers.arxiv_2501_13058.Geometry`:

* **Openness of `U₀` and continuity of `linesDists`** (`isOpen_isNonOrthogonalLines`,
  `continuousOn_linesB`, `continuousOn_linesD`, `continuousOn_linesDists`): descent of the
  rank-1 orthogonal projection matrix `v ↦ v vᵀ / ⟪v, v⟫` to `ℙ ℝ Euc3`, proving that the locus
  `U₀ = {L | IsNonOrthogonalLines L}` is open in `(ℝℙ²)⁴` and `linesB`, `linesD`, `linesDists`
  are continuous on `U₀`.
* **Orientation-preserving `SO(3)` alignment** (`exists_rotation_mapLine_eq_opticalAxis`,
  `exists_mem_specialOrthogonalGroup_mapLine_eq_opticalAxis`): existence of a special orthogonal
  linear isometry (`det R = 1`, equivalently `R ∈ TauCeti.specialOrthogonalGroup Euc3`) rotating
  any projective line `L ∈ ℝℙ²` onto the optical axis line.
* **Tetrahedron rigidity** (`tetrahedron_determined_up_to_rigid_of_lt`,
  `tetrahedron_rigid_unique_on_affineSpan`, `tetrahedron_rigid_unique_of_affineIndependent`):
  determination up to rigid transformation from the six edge distances `i < j`, pointwise
  uniqueness of the rigid motion on `affineSpan ℝ (Set.range P)`, and global uniqueness on `ℝ³`
  when the four vertices are affinely independent.
* **Direct depth transformation** (`prp_z_transform`,
  `example_prp_z_transform`): direct proposition statement recovering original-canvas `z`-depths
  from rotated-canvas depths when `z₃ > 0`, together with a joint non-vacuity witness on a
  nondegenerate affinely independent quadruple.
* **Cayley--Menger volume formula and semialgebraic range**
  (`cayleyMengerDet_eq_288_mul_volume_sq`, `mem_range_ptsDists_iff_semialgebraic`): proof that
  `det CM(P) = 288 · Vol(conv(P))²` for every (possibly degenerate) quadruple `P : Fin 4 → ℝ³`,
  and the pure semialgebraic characterization of `Set.range ptsDists` via four `4 × 4`
  two-dimensional Cayley--Menger minors and the `5 × 5` Cayley--Menger determinant.
* **Non-algebraicity upstairs** (`not_algebraic_ray_eq`,
  `not_poly_zero_locus_ray_eq`, `not_algebraic_upstairs_ray_system`): proof that the unreduced
  ray-incidence relation `‖L₃‖ • P₃ = z₃ • L₃` on `(ℝ³ \ {0}) × ℝ` and the full 4-point upstairs
  ray system in `(ℝ³ \ {0})⁴ × (ℝ³ \ {0})⁴ × ℝ⁴` are not zero loci of polynomial systems.

## Main declarations

* `isOpen_isNonOrthogonalLines`, `continuousOn_linesB`, `continuousOn_linesD`,
  `continuousOn_linesDists`, `exists_rotation_mapLine_eq_opticalAxis`,
  `exists_mem_specialOrthogonalGroup_mapLine_eq_opticalAxis`,
  `tetrahedron_determined_up_to_rigid_of_lt`, `tetrahedron_rigid_unique_on_affineSpan`,
  `tetrahedron_rigid_unique_of_affineIndependent`, `prp_z_transform`,
  `example_prp_z_transform`, `cayleyMengerDet_eq_288_mul_volume_sq`,
  `mem_range_ptsDists_iff_semialgebraic`, `not_algebraic_ray_eq`,
  `not_poly_zero_locus_ray_eq`, `not_algebraic_upstairs_ray_system`
  (all in `Papers.arxiv_2501_13058`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### 1. Openness of `U₀` and continuity of `(b, d)` on `U₀` -/

private noncomputable def unitProjMat (u : {v : Euc3 // v ≠ 0}) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ (u.1 a * u.1 b) / ⟪u.1, u.1⟫

private lemma unitProjMat_scale (a b : {v : Euc3 // v ≠ 0}) (t : ℝ) (h : a = t • (b : Euc3)) :
    unitProjMat a = unitProjMat b := by
  have ht : t ≠ 0 := by
    intro ht0
    apply a.2
    rw [h, ht0, zero_smul]
  ext i j
  have ha_eq : a.1 = t • b.1 := h
  simp only [unitProjMat, Matrix.of_apply, ha_eq, PiLp.smul_apply, smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right]
  have hnum : (t * b.1 i) * (t * b.1 j) = t ^ 2 * (b.1 i * b.1 j) := by ring
  have hden : t * (t * ⟪b.1, b.1⟫) = t ^ 2 * ⟪b.1, b.1⟫ := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

private noncomputable def lineProjMat (L : ℙ ℝ Euc3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Projectivization.lift unitProjMat unitProjMat_scale L

private lemma continuous_lineProjMat : Continuous lineProjMat := by
  rw [Projectivization.continuous_iff]
  refine continuous_matrix fun i j ↦ ?_
  have hcoord : ∀ k : Fin 3, Continuous (fun u : {v : Euc3 // v ≠ 0} ↦ u.1 k) := fun k ↦ by
    have h1 : Continuous (fun u : {v : Euc3 // v ≠ 0} ↦ ⟪u.1, EuclideanSpace.single k 1⟫) :=
      continuous_subtype_val.inner continuous_const
    simpa [EuclideanSpace.inner_single_right] using h1
  have hnum : Continuous (fun u : {v : Euc3 // v ≠ 0} ↦ u.1 i * u.1 j) :=
    (hcoord i).mul (hcoord j)
  have hden : Continuous (fun u : {v : Euc3 // v ≠ 0} ↦ ⟪u.1, u.1⟫) :=
    continuous_subtype_val.inner continuous_subtype_val
  exact hnum.div hden fun u ↦ inner_self_ne_zero.mpr u.2

private noncomputable def projPairInner (L M : ℙ ℝ Euc3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, lineProjMat L a b * lineProjMat M a b

private noncomputable def projTripleTrace (L M N : ℙ ℝ Euc3) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    lineProjMat L a b * lineProjMat M b c * lineProjMat N c a

private lemma continuous_eval_line (a : Fin 4) :
    Continuous (fun L : Fin 4 → ℙ ℝ Euc3 ↦ L a) :=
  continuous_apply a

private lemma continuous_lineProjMat_entry (m : Fin 4) (i j : Fin 3) :
    Continuous (fun L : Fin 4 → ℙ ℝ Euc3 ↦ lineProjMat (L m) i j) := by
  have h1 : Continuous (fun L : Fin 4 → ℙ ℝ Euc3 ↦ lineProjMat (L m)) :=
    continuous_lineProjMat.comp (continuous_eval_line m)
  exact (continuous_apply j).comp ((continuous_apply i).comp h1)

private lemma continuous_projPairInner_apply (a b : Fin 4) :
    Continuous (fun L : Fin 4 → ℙ ℝ Euc3 ↦ projPairInner (L a) (L b)) := by
  unfold projPairInner
  simp only [Fin.sum_univ_three]
  repeat' refine Continuous.add ?_ ?_
  all_goals exact (continuous_lineProjMat_entry a _ _).mul (continuous_lineProjMat_entry b _ _)

private lemma continuous_projTripleTrace_apply (a b c : Fin 4) :
    Continuous (fun L : Fin 4 → ℙ ℝ Euc3 ↦ projTripleTrace (L a) (L b) (L c)) := by
  unfold projTripleTrace
  simp only [Fin.sum_univ_three]
  repeat' refine Continuous.add ?_ ?_
  all_goals
    exact ((continuous_lineProjMat_entry a _ _).mul (continuous_lineProjMat_entry b _ _)).mul
      (continuous_lineProjMat_entry c _ _)

private lemma projPairInner_mk {u v : Euc3} (hu : u ≠ 0) (hv : v ≠ 0) :
    projPairInner (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) =
      ⟪u, v⟫ ^ 2 / (⟪u, u⟫ * ⟪v, v⟫) := by
  have hu' : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  have hv' : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
  simp only [projPairInner, lineProjMat, Projectivization.lift_mk, unitProjMat, Matrix.of_apply,
    Fin.sum_univ_three, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hu' hv' ⊢
  field_simp [hu', hv']

private lemma projPairInner_rep (L M : ℙ ℝ Euc3) :
    projPairInner L M = ⟪L.rep, M.rep⟫ ^ 2 / (⟪L.rep, L.rep⟫ * ⟪M.rep, M.rep⟫) := by
  conv_lhs => rw [← L.mk_rep, ← M.mk_rep]
  exact projPairInner_mk L.rep_ne_zero M.rep_ne_zero

private lemma projTripleTrace_mk {u w v : Euc3} (hu : u ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0) :
    projTripleTrace (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ w hw)
      (Projectivization.mk ℝ v hv) =
      (⟪u, v⟫ * ⟪u, w⟫ * ⟪w, v⟫) / (⟪u, u⟫ * ⟪w, w⟫ * ⟪v, v⟫) := by
  have hu' : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  have hw' : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hw
  have hv' : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
  simp only [projTripleTrace, lineProjMat, Projectivization.lift_mk, unitProjMat, Matrix.of_apply,
    Fin.sum_univ_three, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hu' hw' hv' ⊢
  field_simp [hu', hw', hv']

private lemma projTripleTrace_rep (L M N : ℙ ℝ Euc3) :
    projTripleTrace L M N =
      (⟪L.rep, N.rep⟫ * ⟪L.rep, M.rep⟫ * ⟪M.rep, N.rep⟫) /
        (⟪L.rep, L.rep⟫ * ⟪M.rep, M.rep⟫ * ⟪N.rep, N.rep⟫) := by
  conv_lhs => rw [← L.mk_rep, ← M.mk_rep, ← N.mk_rep]
  exact projTripleTrace_mk L.rep_ne_zero M.rep_ne_zero N.rep_ne_zero

private lemma nonOrthogonalLine_iff_projPairInner_ne_zero (L M : ℙ ℝ Euc3) :
    NonOrthogonalLine L M ↔ projPairInner L M ≠ 0 := by
  have hden : ⟪L.rep, L.rep⟫ * ⟪M.rep, M.rep⟫ ≠ 0 :=
    mul_ne_zero (inner_self_ne_zero.mpr L.rep_ne_zero) (inner_self_ne_zero.mpr M.rep_ne_zero)
  simp only [nonOrthogonalLine_def, projPairInner_rep, ne_eq, div_eq_zero_iff,
    pow_eq_zero_iff two_ne_zero, hden, or_false]

private lemma linesB_eq_inv_projPairInner (L : Fin 4 → ℙ ℝ Euc3) (i : Fin 3) :
    linesB L i = (projPairInner (L i.castSucc) (L 3))⁻¹ := by
  rw [linesB_def, lineRatioB_def, projPairInner_rep]
  exact (inv_div _ _).symm

private lemma linesD_eq_projRatio (L : Fin 4 → ℙ ℝ Euc3) (hno : IsNonOrthogonalLines L)
    (i : Fin 3) :
    linesD L i =
      projTripleTrace (L (cyclicNext i).castSucc) (L (cyclicPrev i).castSucc) (L 3) /
        (projPairInner (L (cyclicNext i).castSucc) (L 3) *
          projPairInner (L (cyclicPrev i).castSucc) (L 3)) := by
  let u := (L (cyclicNext i).castSucc).rep
  let w := (L (cyclicPrev i).castSucc).rep
  let v := (L 3).rep
  have hu : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr (L (cyclicNext i).castSucc).rep_ne_zero
  have hw : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr (L (cyclicPrev i).castSucc).rep_ne_zero
  have hv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr (L 3).rep_ne_zero
  have huv : ⟪u, v⟫ ≠ 0 := hno (cyclicNext i).castSucc
  have hwv : ⟪w, v⟫ ≠ 0 := hno (cyclicPrev i).castSucc
  rw [linesD_def, lineRatioD_def, projTripleTrace_rep, projPairInner_rep, projPairInner_rep]
  change (⟪u, w⟫ * ⟪v, v⟫) / (⟪u, v⟫ * ⟪w, v⟫) =
    ((⟪u, v⟫ * ⟪u, w⟫ * ⟪w, v⟫) / (⟪u, u⟫ * ⟪w, w⟫ * ⟪v, v⟫)) /
      ((⟪u, v⟫ ^ 2 / (⟪u, u⟫ * ⟪v, v⟫)) * (⟪w, v⟫ ^ 2 / (⟪w, w⟫ * ⟪v, v⟫)))
  field_simp [hu, hw, hv, huv, hwv]

/-- The configuration space `U₀ = {L : Fin 4 → ℙ ℝ Euc3 | IsNonOrthogonalLines L}` of quadruples
of lines through the origin none of which is orthogonal to `L₃` is open in `(ℝℙ²)⁴`. -/
theorem isOpen_isNonOrthogonalLines :
    IsOpen {L : Fin 4 → ℙ ℝ Euc3 | IsNonOrthogonalLines L} := by
  have hset : {L : Fin 4 → ℙ ℝ Euc3 | IsNonOrthogonalLines L} =
      ⋂ i : Fin 4, {L : Fin 4 → ℙ ℝ Euc3 | projPairInner (L i) (L 3) ≠ 0} := by
    ext L
    simp only [Set.mem_ofPred_eq, isNonOrthogonalLines_def, Set.mem_iInter,
      nonOrthogonalLine_iff_projPairInner_ne_zero]
  rw [hset]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact isOpen_ne_fun (continuous_projPairInner_apply i 3) continuous_const

/-- Each coordinate function `L ↦ linesB L i` is continuous on the open set `U₀`. -/
theorem continuousOn_linesB (i : Fin 3) :
    ContinuousOn (fun L ↦ linesB L i) {L | IsNonOrthogonalLines L} := by
  have hinv : ContinuousOn (fun L ↦ (projPairInner (L i.castSucc) (L 3))⁻¹)
      {L | IsNonOrthogonalLines L} :=
    (continuous_projPairInner_apply i.castSucc 3).continuousOn.inv₀ fun L hL ↦
      (nonOrthogonalLine_iff_projPairInner_ne_zero _ _).mp (hL i.castSucc)
  exact hinv.congr fun L _ ↦ linesB_eq_inv_projPairInner L i

/-- Each coordinate function `L ↦ linesD L i` is continuous on the open set `U₀`. -/
theorem continuousOn_linesD (i : Fin 3) :
    ContinuousOn (fun L ↦ linesD L i) {L | IsNonOrthogonalLines L} := by
  have hdiv : ContinuousOn
      (fun L ↦
        projTripleTrace (L (cyclicNext i).castSucc) (L (cyclicPrev i).castSucc) (L 3) /
          (projPairInner (L (cyclicNext i).castSucc) (L 3) *
            projPairInner (L (cyclicPrev i).castSucc) (L 3)))
      {L | IsNonOrthogonalLines L} :=
    (continuous_projTripleTrace_apply
      (cyclicNext i).castSucc (cyclicPrev i).castSucc 3).continuousOn.div
      ((continuous_projPairInner_apply (cyclicNext i).castSucc 3).mul
        (continuous_projPairInner_apply (cyclicPrev i).castSucc 3)).continuousOn
      fun L hL ↦
        mul_ne_zero
          ((nonOrthogonalLine_iff_projPairInner_ne_zero _ _).mp (hL (cyclicNext i).castSucc))
          ((nonOrthogonalLine_iff_projPairInner_ne_zero _ _).mp (hL (cyclicPrev i).castSucc))
  exact hdiv.congr fun L hL ↦ linesD_eq_projRatio L hL i

/-- The projective coordinate map `linesDists : U₀ → ℝ³ × ℝ³` is continuous on `U₀`. -/
theorem continuousOn_linesDists :
    ContinuousOn linesDists {L | IsNonOrthogonalLines L} := by
  have hb : ContinuousOn (fun L ↦ linesB L) {L | IsNonOrthogonalLines L} :=
    continuousOn_pi.mpr continuousOn_linesB
  have hd : ContinuousOn (fun L ↦ linesD L) {L | IsNonOrthogonalLines L} :=
    continuousOn_pi.mpr continuousOn_linesD
  exact hb.prodMk hd

/-! ### 2. Orientation-preserving `SO(3)` rotation onto the optical axis -/

private noncomputable def reflectCoordZero : Euc3 ≃ₗᵢ[ℝ] Euc3 where
  toFun x := WithLp.toLp 2 ![-x 0, x 1, x 2]
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply]
    fin_cases k
    · change -(x.ofLp 0 + y.ofLp 0) = -x.ofLp 0 + -y.ofLp 0
      ring
    · rfl
    · rfl
  map_smul' c x := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    fin_cases k
    · change -(c * x.ofLp 0) = c * -x.ofLp 0
      ring
    · rfl
    · rfl
  invFun x := WithLp.toLp 2 ![-x 0, x 1, x 2]
  left_inv x := by
    ext k
    fin_cases k <;> simp
  right_inv x := by
    ext k
    fin_cases k <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (-x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

private lemma reflectCoordZero_opticalAxis : reflectCoordZero opticalAxis = opticalAxis := by
  ext k
  fin_cases k <;> simp [reflectCoordZero, opticalAxis_apply]

private lemma det_reflectCoordZero :
    LinearMap.det (reflectCoordZero : Euc3 →ₗ[ℝ] Euc3) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [b, reflectCoordZero, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]

private lemma det_linearIsometryEquiv_sq (R : Euc3 ≃ₗᵢ[ℝ] Euc3) :
    (LinearMap.det (R : Euc3 →ₗ[ℝ] Euc3)) ^ 2 = 1 := by
  let ob := EuclideanSpace.basisFun (Fin 3) ℝ
  let b := ob.toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (R : Euc3 →ₗ[ℝ] Euc3)
  have hM : ∀ m k : Fin 3, M m k = (R (ob k)) m := fun m k ↦ by
    simp [M, b, ob, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  have horth : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Fin.sum_univ_three, hM]
    have hinner : ⟪R (ob i), R (ob j)⟫ = ⟪ob i, ob j⟫ := R.inner_map_map (ob i) (ob j)
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hinner
    simp only [RCLike.inner_apply, conj_trivial, mul_comm] at hinner
    rw [hinner]
    fin_cases i <;> fin_cases j <;> simp [ob, PiLp.inner_apply]
  have hdet : M.det ^ 2 = 1 := by
    calc
      M.det ^ 2 = Mᵀ.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [horth]
      _ = 1 := Matrix.det_one
  rw [← LinearMap.det_toMatrix b]
  exact hdet

/-- Every projective line `L ∈ ℝℙ²` can be mapped onto the optical axis line by a special
orthogonal rotation `R : ℝ³ ≃ₗᵢ[ℝ] ℝ³` with `det R = 1`. -/
theorem exists_rotation_mapLine_eq_opticalAxis (L : ℙ ℝ Euc3) :
    ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3,
      LinearMap.det (R : Euc3 →ₗ[ℝ] Euc3) = 1 ∧
        mapLine R L = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero := by
  obtain ⟨R₀, hR₀⟩ := exists_linearIsometryEquiv_mapLine_eq_opticalAxis L
  rcases sq_eq_one_iff.mp (det_linearIsometryEquiv_sq R₀) with hdet1 | hdetm1
  · exact ⟨R₀, hdet1, hR₀⟩
  · refine ⟨R₀.trans reflectCoordZero, ?_, ?_⟩
    · have hcomp : ((R₀.trans reflectCoordZero : Euc3 ≃ₗᵢ[ℝ] Euc3) : Euc3 →ₗ[ℝ] Euc3) =
          (reflectCoordZero : Euc3 →ₗ[ℝ] Euc3).comp (R₀ : Euc3 →ₗ[ℝ] Euc3) := rfl
      rw [hcomp, LinearMap.det_comp, det_reflectCoordZero, hdetm1]
      ring
    · have hmap : mapLine (R₀.trans reflectCoordZero) L =
          mapLine reflectCoordZero (mapLine R₀ L) := by
        rw [← L.mk_rep, mapLine_mk, mapLine_mk, mapLine_mk]
        rfl
      rw [hmap, hR₀, mapLine_mk]
      simp only [reflectCoordZero_opticalAxis]

/-- Every projective line `L ∈ ℝℙ²` can be mapped onto the optical axis line by an element of
`TauCeti.specialOrthogonalGroup Euc3`. -/
theorem exists_mem_specialOrthogonalGroup_mapLine_eq_opticalAxis (L : ℙ ℝ Euc3) :
    ∃ R ∈ TauCeti.specialOrthogonalGroup Euc3,
      mapLine (Unitary.linearIsometryEquiv R) L =
        Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero := by
  obtain ⟨R₀, hdet, hmap⟩ := exists_rotation_mapLine_eq_opticalAxis L
  refine ⟨Unitary.linearIsometryEquiv.symm R₀, ?_, ?_⟩
  · rw [TauCeti.mem_specialOrthogonalGroup_iff, Unitary.coe_symm_linearIsometryEquiv_apply]
    exact hdet
  · rw [MulEquiv.apply_symm_apply]
    exact hmap

/-! ### 3. Tetrahedron rigidity: edge-only condition and uniqueness -/

/-- Edge-only version of Proposition `\label{prp:tetrahedron}`: any two quadruples of points in
`ℝ³` whose six strictly ordered edge distances (`i < j`) agree are related by an affine isometry
equivalence of `ℝ³`. -/
theorem tetrahedron_determined_up_to_rigid_of_lt (P Q : Fin 4 → Euc3)
    (h : ∀ i j : Fin 4, i < j → dist (P i) (P j) = dist (Q i) (Q j)) :
    ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3, ∀ i : Fin 4, T (P i) = Q i := by
  apply tetrahedron_determined_up_to_rigid
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · simp
  · rw [dist_comm (P i) (P j), dist_comm (Q i) (Q j)]
    exact h j i hij

/-- Pointwise uniqueness in Proposition `\label{prp:tetrahedron}`: any two affine isometries
agreeing on `P₀, P₁, P₂, P₃` agree on the entire affine hull `affineSpan ℝ (Set.range P)`. -/
theorem tetrahedron_rigid_unique_on_affineSpan {P Q : Fin 4 → Euc3} {T₁ T₂ : Euc3 ≃ᵃⁱ[ℝ] Euc3}
    (h₁ : ∀ i : Fin 4, T₁ (P i) = Q i) (h₂ : ∀ i : Fin 4, T₂ (P i) = Q i)
    {x : Euc3} (hx : x ∈ affineSpan ℝ (Set.range P)) :
    T₁ x = T₂ x := by
  let S : AffineSubspace ℝ Euc3 :=
    { carrier := {y : Euc3 | T₁ y = T₂ y}
      smul_vsub_vadd_mem' := by
        intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
        change T₁ (c • (p₁ -ᵥ p₂) +ᵥ p₃) = T₂ (c • (p₁ -ᵥ p₂) +ᵥ p₃)
        change T₁ p₁ = T₂ p₁ at hp₁
        change T₁ p₂ = T₂ p₂ at hp₂
        change T₁ p₃ = T₂ p₃ at hp₃
        have hm (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) :
            T (c • (p₁ -ᵥ p₂) +ᵥ p₃) = c • (T p₁ -ᵥ T p₂) +ᵥ T p₃ := by
          change T.toAffineMap (c • (p₁ -ᵥ p₂) +ᵥ p₃) =
            c • (T.toAffineMap p₁ -ᵥ T.toAffineMap p₂) +ᵥ T.toAffineMap p₃
          rw [AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub]
        rw [hm T₁, hm T₂, hp₁, hp₂, hp₃] }
  have hsub : Set.range P ⊆ (S : Set Euc3) := by
    rintro _ ⟨i, rfl⟩
    exact (h₁ i).trans (h₂ i).symm
  exact (affineSpan_le.mpr hsub) hx

/-- Global uniqueness in Proposition `\label{prp:tetrahedron}`: if `P₀, P₁, P₂, P₃` are affinely
independent in `ℝ³`, then any two affine isometries mapping `P i ↦ Q i` are equal on all of
`ℝ³`. -/
theorem tetrahedron_rigid_unique_of_affineIndependent {P Q : Fin 4 → Euc3}
    (hP : AffineIndependent ℝ P) {T₁ T₂ : Euc3 ≃ᵃⁱ[ℝ] Euc3}
    (h₁ : ∀ i : Fin 4, T₁ (P i) = Q i) (h₂ : ∀ i : Fin 4, T₂ (P i) = Q i) :
    T₁ = T₂ := by
  have hspan : affineSpan ℝ (Set.range P) = ⊤ := by
    rw [hP.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  refine AffineIsometryEquiv.ext fun x ↦ ?_
  exact tetrahedron_rigid_unique_on_affineSpan h₁ h₂ (by rw [hspan]; trivial)

/-! ### 4. Direct depth-transformation proposition -/

/-- Direct statement of Proposition `\label{prp:z-transform}`: in the setting of
Proposition `\label{prp:equations}`, if `pOrigᵢ` are the representatives of `Lᵢ` on the
original `z = 1` canvas and `z` are rotated-canvas depths with `z₃ > 0`, then the depths of
`T(Pᵢ)` relative to the original canvas are given by
`originalCanvasDepth pOrig z i = (‖pOrig 3‖ / ⟪pOrig i, pOrig 3⟫) * z i`. -/
theorem prp_z_transform (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3)
    (hno : IsNonOrthogonalLines L) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTmem : ∀ i : Fin 4, T (P i) ∈ (L i).submodule)
    (hfront3 : 0 < (T (P 3)) 2) (pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i, IsOnCanvas (pOrig i))
    (hpL : ∀ i, Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero = L i)
    (z : Fin 4 → ℝ)
    (hz_rot : ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3,
      mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero ∧
        ∀ i : Fin 4, R (T (P i)) = z i • rotatedCanvasPoint R (L i))
    (hz3 : 0 < z 3) :
    (∀ i : Fin 4, T (P i) = originalCanvasDepth pOrig z i • pOrig i) ∧
      (∀ i : Fin 4, (T (P i)) 2 = originalCanvasDepth pOrig z i) := by
  rcases hz_rot with ⟨R, hR3, hRT⟩
  have hno_vec : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0 := by
    intro i
    have hi := hno i
    rw [← hpL i, ← hpL 3] at hi
    exact (nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero).mp hi
  have hTmem_vec : ∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i := by
    intro i
    have hm := hTmem i
    rw [← hpL i, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hm
    rcases hm with ⟨lam, hlam⟩
    exact ⟨lam, hlam.symm⟩
  have hz_eq : z = fun i ↦ (R (T (P i))) 2 := by
    funext i
    have hp_on : (rotatedCanvasPoint R (L i)) 2 = 1 := (rotatedCanvasPoint_spec hR3 (hno i)).1
    have h2 := congrArg (fun v : Euc3 ↦ v 2) (hRT i)
    change (R (T (P i))) 2 = z i * (rotatedCanvasPoint R (L i)) 2 at h2
    rw [hp_on, mul_one] at h2
    exact h2.symm
  have hz3_pos : 0 < (R (T (P 3))) 2 := by
    have h3 := congrFun hz_eq 3
    linarith
  have hR3' : mapLine R (Projectivization.mk ℝ (pOrig 3) (hpOrig 3).ne_zero) =
      Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero := by
    rw [hpL 3]
    exact hR3
  have hspec := originalCanvasDepth_spec P pOrig hpOrig hno_vec T hTmem_vec hfront3 R hR3' hz3_pos
  rw [hz_eq]
  exact hspec

/-- Joint non-vacuity witness for `prp_z_transform` on an affinely independent quadruple `P`
with `pOrig` on the `z = 1` canvas (`pOrig 3 = opticalAxis`) and `z = ![1, 2, 3, 4]`, showing all
hypotheses of `prp_z_transform` hold simultaneously and `originalCanvasDepth pOrig z i = z i`. -/
theorem example_prp_z_transform :
    ∃ (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3) (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
      (pOrig : Fin 4 → Euc3) (z : Fin 4 → ℝ),
      IsNonOrthogonalLines L ∧
      (∀ i : Fin 4, T (P i) ∈ (L i).submodule) ∧
      0 < (T (P 3)) 2 ∧
      (∃ hpOrig : ∀ i, IsOnCanvas (pOrig i),
        ∀ i, Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero = L i) ∧
      (∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3,
        mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero ∧
          ∀ i : Fin 4, R (T (P i)) = z i • rotatedCanvasPoint R (L i)) ∧
      0 < z 3 ∧
      AffineIndependent ℝ P ∧
      (∀ i : Fin 4, originalCanvasDepth pOrig z i = z i) ∧
      (∀ i : Fin 4, T (P i) = originalCanvasDepth pOrig z i • pOrig i) ∧
      (∀ i : Fin 4, (T (P i)) 2 = originalCanvasDepth pOrig z i) := by
  let pOrig : Fin 4 → Euc3 :=
    ![WithLp.toLp 2 ![1, 0, 1], WithLp.toLp 2 ![0, 1, 1],
      WithLp.toLp 2 ![1, 1, 1], opticalAxis]
  have hpOrig : ∀ i, IsOnCanvas (pOrig i) := by
    intro i
    fin_cases i <;> simp [pOrig, isOnCanvas_def]
  let L : Fin 4 → ℙ ℝ Euc3 := fun i ↦ Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero
  let z : Fin 4 → ℝ := ![1, 2, 3, 4]
  let P : Fin 4 → Euc3 := fun i ↦ z i • pOrig i
  let T : Euc3 ≃ᵃⁱ[ℝ] Euc3 := AffineIsometryEquiv.refl ℝ Euc3
  let R : Euc3 ≃ₗᵢ[ℝ] Euc3 := LinearIsometryEquiv.refl ℝ Euc3
  have hpOrig3 : pOrig 3 = opticalAxis := rfl
  have hno : IsNonOrthogonalLines L := by
    intro i
    change NonOrthogonalLine (Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero)
      (Projectivization.mk ℝ (pOrig 3) (hpOrig 3).ne_zero)
    rw [nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero, hpOrig3,
      (hpOrig i).inner_opticalAxis]
    exact one_ne_zero
  have hTmem : ∀ i : Fin 4, T (P i) ∈ (L i).submodule := by
    intro i
    change z i • pOrig i ∈ (Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero).submodule
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
    exact ⟨z i, rfl⟩
  have hfront3 : 0 < (T (P 3)) 2 := by
    change 0 < z 3 * pOrig 3 2
    rw [hpOrig 3, mul_one]
    norm_num [z]
  have hpL : ∀ i, Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero = L i := fun _ ↦ rfl
  have hR3 : mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero := by
    rw [← hpL 3, mapLine_mk]
    simp [R, hpOrig3]
  have hrot_pt : ∀ i : Fin 4, rotatedCanvasPoint R (L i) = pOrig i := by
    intro i
    have hspec := rotatedCanvasPoint_spec hR3 (hno i)
    have hmk : Projectivization.mk ℝ (rotatedCanvasPoint R (L i)) hspec.1.ne_zero =
        Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero := by
      rw [hspec.2, ← hpL i, mapLine_mk]
      simp [R]
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨a, ha⟩
    have h2 := congrArg (fun v : Euc3 ↦ v 2) ha
    change (a : ℝ) * pOrig i 2 = (rotatedCanvasPoint R (L i)) 2 at h2
    rw [hpOrig i, (hspec.1 : (rotatedCanvasPoint R (L i)) 2 = 1), mul_one] at h2
    have ha1 : a = 1 := Units.ext h2
    rw [← ha, ha1, one_smul]
  have hz_rot : ∃ R : Euc3 ≃ₗᵢ[ℝ] Euc3,
      mapLine R (L 3) = Projectivization.mk ℝ opticalAxis opticalAxis_ne_zero ∧
        ∀ i : Fin 4, R (T (P i)) = z i • rotatedCanvasPoint R (L i) := by
    refine ⟨R, hR3, fun i ↦ ?_⟩
    simp [R, T, P, hrot_pt i]
  have hz3 : 0 < z 3 := by norm_num [z]
  have hP_indep : AffineIndependent ℝ P := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ P 3]
    let e : Fin 3 ≃ {x : Fin 4 // x ≠ 3} :=
      { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun x ↦ ⟨x.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt)
          (fun h ↦ x.2 (Fin.ext h))⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun x ↦ by ext; rfl }
    rw [← linearIndependent_equiv e, Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : Euc3 ↦ v 0) hc
    have h1 := congrArg (fun v : Euc3 ↦ v 1) hc
    have h2 := congrArg (fun v : Euc3 ↦ v 2) hc
    have hcs2 : (2 : Fin 3).castSucc = 2 := rfl
    simp only [Fin.sum_univ_three, Function.comp_apply, e, Equiv.coe_fn_mk, vsub_eq_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      Fin.castSucc_zero, Fin.castSucc_one, hcs2] at h0 h1 h2
    have hP00 : P 0 0 = 1 := by simp [P, pOrig, z]
    have hP01 : P 0 1 = 0 := by simp [P, pOrig, z]
    have hP02 : P 0 2 = 1 := by simp [P, pOrig, z]
    have hP10 : P 1 0 = 0 := by simp [P, pOrig, z]
    have hP11 : P 1 1 = 2 := by simp [P, pOrig, z]
    have hP12 : P 1 2 = 2 := by simp [P, pOrig, z]
    have hP20 : P 2 0 = 3 := by simp [P, pOrig, z]
    have hP21 : P 2 1 = 3 := by simp [P, pOrig, z]
    have hP22 : P 2 2 = 3 := by simp [P, pOrig, z]
    have hP30 : P 3 0 = 0 := by simp [P, pOrig, z, opticalAxis_apply]
    have hP31 : P 3 1 = 0 := by simp [P, pOrig, z, opticalAxis_apply]
    have hP32 : P 3 2 = 4 := by simp [P, pOrig, z, opticalAxis_apply]
    rw [hP00, hP10, hP20, hP30] at h0
    rw [hP01, hP11, hP21, hP31] at h1
    rw [hP02, hP12, hP22, hP32] at h2
    fin_cases i <;> (dsimp; linarith)
  have hdepth : ∀ i : Fin 4, originalCanvasDepth pOrig z i = z i := by
    intro i
    rw [originalCanvasDepth_def, hpOrig3, norm_opticalAxis, (hpOrig i).inner_opticalAxis,
      div_one, one_mul]
  have hprp := prp_z_transform P L hno T hTmem hfront3 pOrig hpOrig hpL z hz_rot hz3
  exact ⟨P, L, T, pOrig, z, hno, hTmem, hfront3, ⟨hpOrig, hpL⟩, hz_rot, hz3,
    hP_indep, hdepth, hprp.1, hprp.2⟩

/-! ### 5. Cayley--Menger volume formula and semialgebraic range -/

/-- Exact Cayley--Menger volume identity (Remark `\label{rmr:cayley-menger}`) for ALL
(possibly degenerate) quadruples `P : Fin 4 → ℝ³`:
`det CM(P) = 288 · Vol(conv(P))²`. -/
theorem cayleyMengerDet_eq_288_mul_volume_sq (P : Fin 4 → Euc3) :
    (cayleyMengerMatrix P).det =
      288 * (MeasureTheory.volume (convexHull ℝ (Set.range P))).toReal ^ 2 := by
  by_cases hP : AffineIndependent ℝ P
  · let s : Affine.Simplex ℝ Euc3 3 := ⟨P, hP⟩
    have hdet : (cayleyMengerMatrix P).det = 288 * s.volume ^ 2 := by
      rw [cayleyMengerDet_simplex_eq s, s.cayleyMengerDet_three]
    have hvol : s.volume = (MeasureTheory.volume (convexHull ℝ (Set.range P))).toReal := by
      have hrank : Module.finrank ℝ Euc3 = 3 := by simp
      rw [s.volume_eq_volume_real_closedInterior hrank, MeasureTheory.measureReal_def,
        ← s.convexHull_eq_closedInterior]
    rw [hdet, hvol]
  · have hlin_dep : ¬ LinearIndependent ℝ (fun i : Fin 3 ↦ P i.castSucc - P 3) := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ P 3] at hP
      intro hli
      apply hP
      let e : Fin 3 ≃ {x : Fin 4 // x ≠ 3} :=
        { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
          invFun := fun x ↦ ⟨x.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt)
            (fun h ↦ x.2 (Fin.ext h))⟩
          left_inv := fun i ↦ by ext; rfl
          right_inv := fun x ↦ by ext; rfl }
      exact (linearIndependent_equiv e).mp hli
    have hdet0 : (cayleyMengerMatrix P).det = 0 := by
      rw [cayleyMengerDet_eq_gram]
      rw [Fintype.not_linearIndependent_iff] at hlin_dep
      rcases hlin_dep with ⟨c, hc_sum, i₀, hci₀⟩
      let G := Matrix.gram ℝ (fun i : Fin 3 ↦ P i.castSucc - P 3)
      have hGc : G *ᵥ c = 0 := by
        ext j
        rw [Matrix.mulVec, dotProduct]
        have hsum : ∑ i : Fin 3, G j i * c i =
            ⟪P j.castSucc - P 3, ∑ i : Fin 3, c i • (P i.castSucc - P 3)⟫ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_right, mul_comm]
          rfl
        rw [hsum, hc_sum, inner_zero_right, Pi.zero_apply]
      have hGdet : G.det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h ↦ hci₀ (congrFun h i₀), hGc⟩
      rw [hGdet, mul_zero]
    let W : Submodule ℝ Euc3 :=
      Submodule.span ℝ (Set.range (fun i : Fin 3 ↦ P i.castSucc - P 3))
    have hW_ne_top : W ≠ ⊤ := by
      intro hW
      apply hlin_dep
      rw [linearIndependent_iff_card_eq_finrank_span]
      change Fintype.card (Fin 3) = Module.finrank ℝ W
      rw [hW, finrank_top]
      simp
    let A : AffineSubspace ℝ Euc3 := AffineSubspace.mk' (P 3) W
    have hA_ne_top : A ≠ ⊤ := by
      intro hA
      apply hW_ne_top
      have hdir := congrArg AffineSubspace.direction hA
      simpa [A, AffineSubspace.direction_mk'] using hdir
    have hsubA : convexHull ℝ (Set.range P) ⊆ (A : Set Euc3) := by
      refine convexHull_min ?_ A.convex
      rintro _ ⟨k, rfl⟩
      change P k -ᵥ P 3 ∈ W
      rw [vsub_eq_sub]
      fin_cases k
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
        rw [h3, sub_self]
        exact W.zero_mem
    have hmeas0 : MeasureTheory.volume (convexHull ℝ (Set.range P)) = 0 :=
      MeasureTheory.measure_mono_null hsubA
        (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume A hA_ne_top)
    rw [hdet0, hmeas0, ENNReal.toReal_zero, sq, mul_zero, mul_zero]

private lemma pairSqDistOfDists_apply (c a : Fin 3 → ℝ) (u v : Fin 4) :
    pairSqDistOfDists c a u v =
      match u.val, v.val with
      | 0, 1 | 1, 0 => a 2 | 0, 2 | 2, 0 => a 1 | 1, 2 | 2, 1 => a 0
      | 0, 3 | 3, 0 => c 0 | 1, 3 | 3, 1 => c 1 | 2, 3 | 3, 2 => c 2
      | _, _ => 0 := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Pure semialgebraic characterization of `Set.range ptsDists`
(Remark `\label{rmr:cayley-menger}`): a `6`-tuple `(c₀, c₁, c₂, a₀, a₁, a₂)` arises from four
points in `ℝ³` if and only if all six entries are nonnegative, all four `4 × 4` two-dimensional
Cayley--Menger determinants are nonpositive (encoding the four face triangle inequalities), and
the `5 × 5` Cayley--Menger determinant is nonnegative. -/
theorem mem_range_ptsDists_iff_semialgebraic (c a : Fin 3 → ℝ) :
    (c, a) ∈ Set.range ptsDists ↔
      (∀ i, 0 ≤ c i ∧ 0 ≤ a i) ∧
        (cayleyMenger3Matrix (a 2) (a 1) (a 0)).det ≤ 0 ∧
        (cayleyMenger3Matrix (a 2) (c 0) (c 1)).det ≤ 0 ∧
        (cayleyMenger3Matrix (a 1) (c 0) (c 2)).det ≤ 0 ∧
        (cayleyMenger3Matrix (a 0) (c 1) (c 2)).det ≤ 0 ∧
        0 ≤ (cayleyMengerMatrixOfDists c a).det := by
  rw [mem_range_ptsDists_iff]
  have hcm3_iff : ∀ {d1 d2 d3 : ℝ}, 0 ≤ d1 → 0 ≤ d2 → 0 ≤ d3 →
      ((cayleyMenger3Matrix d1 d2 d3).det ≤ 0 ↔
        Real.sqrt d1 ≤ Real.sqrt d2 + Real.sqrt d3 ∧
          Real.sqrt d2 ≤ Real.sqrt d1 + Real.sqrt d3 ∧
          Real.sqrt d3 ≤ Real.sqrt d1 + Real.sqrt d2) := by
    intro d1 d2 d3 hd1 hd2 hd3
    have h := cayleyMenger3Det_le_zero_iff_triangle
      (Real.sqrt_nonneg d1) (Real.sqrt_nonneg d2) (Real.sqrt_nonneg d3)
    rw [Real.sq_sqrt hd1, Real.sq_sqrt hd2, Real.sq_sqrt hd3] at h
    exact h
  constructor
  · rintro ⟨hnn, htri, hcm⟩
    refine ⟨hnn, ?_, ?_, ?_, ?_, hcm⟩
    · rw [hcm3_iff (hnn 2).2 (hnn 1).2 (hnn 0).2]
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairSqDistOfDists_apply] using htri 0 2 1
      · simpa [pairSqDistOfDists_apply] using htri 0 1 2
      · simpa [pairSqDistOfDists_apply] using htri 1 0 2
    · rw [hcm3_iff (hnn 2).2 (hnn 0).1 (hnn 1).1]
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairSqDistOfDists_apply] using htri 0 3 1
      · simpa [pairSqDistOfDists_apply] using htri 0 1 3
      · simpa [pairSqDistOfDists_apply] using htri 1 0 3
    · rw [hcm3_iff (hnn 1).2 (hnn 0).1 (hnn 2).1]
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairSqDistOfDists_apply] using htri 0 3 2
      · simpa [pairSqDistOfDists_apply] using htri 0 2 3
      · simpa [pairSqDistOfDists_apply] using htri 2 0 3
    · rw [hcm3_iff (hnn 0).2 (hnn 1).1 (hnn 2).1]
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairSqDistOfDists_apply] using htri 1 3 2
      · simpa [pairSqDistOfDists_apply] using htri 1 2 3
      · simpa [pairSqDistOfDists_apply] using htri 2 1 3
  · rintro ⟨hnn, hf012, hf013, hf023, hf123, hcm⟩
    rcases (hcm3_iff (hnn 2).2 (hnn 1).2 (hnn 0).2).mp hf012 with ⟨t012a, t012b, t012c⟩
    rcases (hcm3_iff (hnn 2).2 (hnn 0).1 (hnn 1).1).mp hf013 with ⟨t013a, t013b, t013c⟩
    rcases (hcm3_iff (hnn 1).2 (hnn 0).1 (hnn 2).1).mp hf023 with ⟨t023a, t023b, t023c⟩
    rcases (hcm3_iff (hnn 0).2 (hnn 1).1 (hnn 2).1).mp hf123 with ⟨t123a, t123b, t123c⟩
    have hsqrt0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    have hs0 : 0 ≤ Real.sqrt (a 0) := Real.sqrt_nonneg _
    have hs1 : 0 ≤ Real.sqrt (a 1) := Real.sqrt_nonneg _
    have hs2 : 0 ≤ Real.sqrt (a 2) := Real.sqrt_nonneg _
    have hc0 : 0 ≤ Real.sqrt (c 0) := Real.sqrt_nonneg _
    have hc1 : 0 ≤ Real.sqrt (c 1) := Real.sqrt_nonneg _
    have hc2 : 0 ≤ Real.sqrt (c 2) := Real.sqrt_nonneg _
    refine ⟨hnn, fun i j k ↦ ?_, hcm⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_rw [pairSqDistOfDists_apply] <;>
      linarith

/-! ### 6. Non-algebraicity upstairs -/

private noncomputable def rayEvalPoly (f : MvPolynomial (Fin 7) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 7 ↦ match i.val with
      | 0 => 1
      | 3 => Polynomial.X
      | 6 => 1
      | _ => 0) f

private lemma eval_rayEvalPoly (f : MvPolynomial (Fin 7) ℝ) (t : ℝ) :
    Polynomial.eval t (rayEvalPoly f) =
      MvPolynomial.aeval (![1, 0, 0, t, 0, 0, 1] : Fin 7 → ℝ) f := by
  rw [rayEvalPoly, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    simp
  · funext i
    fin_cases i <;> simp

private lemma norm_euc3_x0_pos {t : ℝ} (ht : 0 < t) :
    ‖(WithLp.toLp 2 ![t, 0, 0] : Euc3)‖ = t := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
  norm_num
  exact Real.sqrt_sq ht.le

private lemma norm_euc3_neg_one_zero_zero :
    ‖(WithLp.toLp 2 ![(-1 : ℝ), 0, 0] : Euc3)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

private lemma euc3_x0_ne_zero {t : ℝ} (ht : t ≠ 0) :
    (WithLp.toLp 2 ![t, 0, 0] : Euc3) ≠ 0 := by
  intro h0
  have hc := congrArg (fun v : Euc3 ↦ v 0) h0
  have ht0 : t = 0 := by simpa using hc
  exact ht ht0

private lemma poly_eq_zero_of_eval_pos (p : Polynomial ℝ)
    (h : ∀ t : ℝ, 0 < t → Polynomial.eval t p = 0) : p = 0 := by
  apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun k : Fin (p.natDegree + 1) ↦ (k.val + 1 : ℝ))
  · intro a b hab
    ext
    exact Nat.cast_injective (add_right_cancel hab)
  · intro k
    exact h (k.val + 1 : ℝ) (by positivity)
  · simp

private lemma rayEval_pos_mem {t : ℝ} (ht : 0 < t) :
    (![1, 0, 0, t, 0, 0, 1] : Fin 7 → ℝ) ∈
      {w : Fin 7 → ℝ |
        let P3 : Euc3 := WithLp.toLp 2 ![w 0, w 1, w 2]
        let L3 : Euc3 := WithLp.toLp 2 ![w 3, w 4, w 5]
        let z3 : ℝ := w 6
        L3 ≠ 0 ∧ ‖L3‖ • P3 = z3 • L3} := by
  change (WithLp.toLp 2 ![t, 0, 0] : Euc3) ≠ 0 ∧
    ‖(WithLp.toLp 2 ![t, 0, 0] : Euc3)‖ • (WithLp.toLp 2 ![1, 0, 0] : Euc3) =
      (1 : ℝ) • (WithLp.toLp 2 ![t, 0, 0] : Euc3)
  refine ⟨euc3_x0_ne_zero ht.ne', ?_⟩
  ext k
  fin_cases k <;> simp [norm_euc3_x0_pos ht]

private lemma rayEval_vanish_of_mem {S : Set (MvPolynomial (Fin 7) ℝ)}
    (h : ∀ t : ℝ, 0 < t → ∀ f ∈ S,
      MvPolynomial.aeval (![1, 0, 0, t, 0, 0, 1] : Fin 7 → ℝ) f = 0) :
    ∀ f ∈ S, rayEvalPoly f = 0 := by
  intro f hf
  apply poly_eq_zero_of_eval_pos
  intro t ht
  rw [eval_rayEvalPoly]
  exact h t ht f hf

private lemma rayEval_neg_not_mem :
    (![1, 0, 0, -1, 0, 0, 1] : Fin 7 → ℝ) ∉
      {w : Fin 7 → ℝ |
        let P3 : Euc3 := WithLp.toLp 2 ![w 0, w 1, w 2]
        let L3 : Euc3 := WithLp.toLp 2 ![w 3, w 4, w 5]
        let z3 : ℝ := w 6
        L3 ≠ 0 ∧ ‖L3‖ • P3 = z3 • L3} := by
  rintro ⟨_, heq⟩
  have h0 := congrArg (fun v : Euc3 ↦ v 0) heq
  simp [norm_euc3_neg_one_zero_zero] at h0
  norm_num at h0

/-- Non-algebraicity upstairs (Remark `\label{r:nonalgebraic}`): the unreduced ray-incidence
locus `{ (P₃, L₃, z₃) | L₃ ≠ 0 ∧ ‖L₃‖ • P₃ = z₃ • L₃ }` is not the common zero set of any
family of polynomials in `ℝ[P₃, L₃, z₃]` (nor even its intersection with `L₃ ≠ 0`), because
`‖L₃‖` introduces a non-algebraic sign-branching square root. -/
theorem not_algebraic_ray_eq :
    ¬ ∃ S : Set (MvPolynomial (Fin 7) ℝ),
      {w : Fin 7 → ℝ |
        let P3 : Euc3 := WithLp.toLp 2 ![w 0, w 1, w 2]
        let L3 : Euc3 := WithLp.toLp 2 ![w 3, w 4, w 5]
        let z3 : ℝ := w 6
        L3 ≠ 0 ∧ ‖L3‖ • P3 = z3 • L3} =
      {w : Fin 7 → ℝ | ∀ f ∈ S, MvPolynomial.aeval w f = 0} := by
  rintro ⟨S, hS⟩
  have hvanish : ∀ f ∈ S, rayEvalPoly f = 0 :=
    rayEval_vanish_of_mem fun _ ht f hf ↦ (hS.subset (rayEval_pos_mem ht)) f hf
  apply rayEval_neg_not_mem
  rw [hS]
  intro f hf
  rw [← eval_rayEvalPoly, hvanish f hf, Polynomial.eval_zero]

/-- Single-polynomial corollary of `not_algebraic_ray_eq` (Remark `\label{r:nonalgebraic}`):
no single polynomial `f : MvPolynomial (Fin 7) ℝ` cuts out the unreduced ray-incidence locus. -/
theorem not_poly_zero_locus_ray_eq :
    ¬ ∃ f : MvPolynomial (Fin 7) ℝ,
      {w : Fin 7 → ℝ |
        let P3 : Euc3 := WithLp.toLp 2 ![w 0, w 1, w 2]
        let L3 : Euc3 := WithLp.toLp 2 ![w 3, w 4, w 5]
        let z3 : ℝ := w 6
        L3 ≠ 0 ∧ ‖L3‖ • P3 = z3 • L3} =
      {w : Fin 7 → ℝ | MvPolynomial.aeval w f = 0} := by
  rintro ⟨f, hf⟩
  apply not_algebraic_ray_eq
  refine ⟨{f}, ?_⟩
  simpa using hf

/-- Open-domain non-algebraicity upstairs (Remark `\label{r:nonalgebraic}`): even restricted to
the open locus `{(P₃, L₃, z₃) | L₃ ≠ 0}`, the unreduced ray-incidence equation
`‖L₃‖ • P₃ = z₃ • L₃` is not cut out by any family of polynomials in `ℝ[P₃, L₃, z₃]`. -/
theorem not_algebraic_ray_eq_on_nonzero :
    ¬ ∃ S : Set (MvPolynomial (Fin 7) ℝ),
      {w : Fin 7 → ℝ |
        let P3 : Euc3 := WithLp.toLp 2 ![w 0, w 1, w 2]
        let L3 : Euc3 := WithLp.toLp 2 ![w 3, w 4, w 5]
        let z3 : ℝ := w 6
        L3 ≠ 0 ∧ ‖L3‖ • P3 = z3 • L3} =
      {w : Fin 7 → ℝ |
        let L3 : Euc3 := WithLp.toLp 2 ![w 3, w 4, w 5]
        L3 ≠ 0 ∧ ∀ f ∈ S, MvPolynomial.aeval w f = 0} := by
  rintro ⟨S, hS⟩
  have hvanish : ∀ f ∈ S, rayEvalPoly f = 0 :=
    rayEval_vanish_of_mem fun _ ht f hf ↦ (hS.subset (rayEval_pos_mem ht)).2 f hf
  apply rayEval_neg_not_mem
  rw [hS]
  refine ⟨euc3_x0_ne_zero (by norm_num), fun f hf ↦ ?_⟩
  rw [← eval_rayEvalPoly, hvanish f hf, Polynomial.eval_zero]

private noncomputable def upstairsCurve (t : ℝ) : Fin 28 → ℝ := fun m ↦
  if m.val < 12 then if m.val % 3 = 0 then 1 else 0
  else if m.val < 24 then if (m.val - 12) % 3 = 0 then t else 0
  else 1

private noncomputable def upstairsEvalPoly (f : MvPolynomial (Fin 28) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun m : Fin 28 ↦
      if m.val < 12 then if m.val % 3 = 0 then 1 else 0
      else if m.val < 24 then if (m.val - 12) % 3 = 0 then Polynomial.X else 0
      else 1) f

private lemma eval_upstairsEvalPoly (f : MvPolynomial (Fin 28) ℝ) (t : ℝ) :
    Polynomial.eval t (upstairsEvalPoly f) =
      MvPolynomial.aeval (upstairsCurve t) f := by
  rw [upstairsEvalPoly, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom,
    MvPolynomial.hom_eval₂]
  congr 1
  · ext r
    simp
  · funext m
    simp only [upstairsCurve, Polynomial.coe_evalRingHom]
    split_ifs <;> simp

private lemma upstairsCurve_P_eq (t : ℝ) (i : Fin 4) :
    (WithLp.toLp 2 (fun k : Fin 3 ↦
      upstairsCurve t ⟨3 * i.val + k.val, by omega⟩) : Euc3) =
      WithLp.toLp 2 ![1, 0, 0] := by
  ext k
  fin_cases k <;>
    (simp only [upstairsCurve]
     split_ifs <;> first | rfl | omega)

private lemma upstairsCurve_L_eq (t : ℝ) (i : Fin 4) :
    (WithLp.toLp 2 (fun k : Fin 3 ↦
      upstairsCurve t ⟨12 + 3 * i.val + k.val, by omega⟩) : Euc3) =
      WithLp.toLp 2 ![t, 0, 0] := by
  ext k
  fin_cases k <;>
    (simp only [upstairsCurve]
     split_ifs <;> first | rfl | omega)

private lemma upstairsCurve_z_eq (t : ℝ) (i : Fin 4) :
    upstairsCurve t ⟨24 + i.val, by omega⟩ = 1 := by
  simp only [upstairsCurve]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private lemma upstairsCurve_pos {t : ℝ} (ht : 0 < t) :
    upstairsCurve t ∈
      {w : Fin 28 → ℝ |
        let P : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨3 * i.val + k.val, by omega⟩)
        let L : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨12 + 3 * i.val + k.val, by omega⟩)
        let z : Fin 4 → ℝ := fun i ↦ w ⟨24 + i.val, by omega⟩
        (∀ i : Fin 4, P i ≠ 0) ∧ (∀ i : Fin 4, L i ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ • P i = (z i * ‖L 3‖) • L i)} := by
  simp only [Set.mem_ofPred_eq, upstairsCurve_P_eq, upstairsCurve_L_eq, upstairsCurve_z_eq]
  have hnorm : ‖(WithLp.toLp 2 ![t, 0, 0] : Euc3)‖ = t := norm_euc3_x0_pos ht
  have hinner : ⟪(WithLp.toLp 2 ![t, 0, 0] : Euc3),
      (WithLp.toLp 2 ![t, 0, 0] : Euc3)⟫ = t * t := by
    simp [hnorm, sq]
  refine ⟨fun _ ↦ euc3_x0_ne_zero one_ne_zero, fun _ ↦ euc3_x0_ne_zero ht.ne',
    fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [hinner]
    exact mul_ne_zero ht.ne' ht.ne'
  · rw [hinner, hnorm]
    ext k
    fin_cases k <;> simp

private lemma upstairsEval_vanish_of_mem {S : Set (MvPolynomial (Fin 28) ℝ)}
    (h : ∀ t : ℝ, 0 < t → ∀ f ∈ S, MvPolynomial.aeval (upstairsCurve t) f = 0) :
    ∀ f ∈ S, upstairsEvalPoly f = 0 := by
  intro f hf
  apply poly_eq_zero_of_eval_pos
  intro t ht
  rw [eval_upstairsEvalPoly]
  exact h t ht f hf

private lemma upstairsCurve_neg_open :
    let P : Fin 4 → Euc3 :=
      fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ upstairsCurve (-1) ⟨3 * i.val + k.val, by omega⟩)
    let L : Fin 4 → Euc3 :=
      fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ upstairsCurve (-1) ⟨12 + 3 * i.val + k.val, by omega⟩)
    (∀ i : Fin 4, P i ≠ 0) ∧ (∀ i : Fin 4, L i ≠ 0) ∧ (∀ i : Fin 4, ⟪L i, L 3⟫ ≠ 0) := by
  simp only [upstairsCurve_P_eq, upstairsCurve_L_eq]
  refine ⟨fun _ ↦ euc3_x0_ne_zero one_ne_zero, fun _ ↦ euc3_x0_ne_zero (by norm_num),
    fun _ h0 ↦ ?_⟩
  simp at h0

private lemma upstairsCurve_neg_ray_false
    (heq : ∀ i : Fin 4,
      ⟪(WithLp.toLp 2 (fun k : Fin 3 ↦
          upstairsCurve (-1) ⟨12 + 3 * i.val + k.val, by omega⟩) : Euc3),
        (WithLp.toLp 2 (fun k : Fin 3 ↦
          upstairsCurve (-1) ⟨12 + 3 * (3 : Fin 4).val + k.val, by omega⟩) : Euc3)⟫ •
        (WithLp.toLp 2 (fun k : Fin 3 ↦
          upstairsCurve (-1) ⟨3 * i.val + k.val, by omega⟩) : Euc3) =
        (upstairsCurve (-1) ⟨24 + i.val, by omega⟩ *
          ‖(WithLp.toLp 2 (fun k : Fin 3 ↦
            upstairsCurve (-1) ⟨12 + 3 * (3 : Fin 4).val + k.val, by omega⟩) : Euc3)‖) •
        (WithLp.toLp 2 (fun k : Fin 3 ↦
          upstairsCurve (-1) ⟨12 + 3 * i.val + k.val, by omega⟩) : Euc3)) : False := by
  have h0eq := heq 0
  simp only [upstairsCurve_P_eq, upstairsCurve_L_eq, upstairsCurve_z_eq] at h0eq
  have h0 := congrArg (fun v : Euc3 ↦ v 0) h0eq
  simp [norm_euc3_neg_one_zero_zero] at h0
  norm_num at h0

private lemma upstairsCurve_neg_not_mem :
    upstairsCurve (-1) ∉
      {w : Fin 28 → ℝ |
        let P : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨3 * i.val + k.val, by omega⟩)
        let L : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨12 + 3 * i.val + k.val, by omega⟩)
        let z : Fin 4 → ℝ := fun i ↦ w ⟨24 + i.val, by omega⟩
        (∀ i : Fin 4, P i ≠ 0) ∧ (∀ i : Fin 4, L i ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ • P i = (z i * ‖L 3‖) • L i)} :=
  fun h ↦ upstairsCurve_neg_ray_false h.2.2.2

/-- Full 4-point non-algebraicity upstairs (Remark `\label{r:nonalgebraic}`): the full unreduced
ray-incidence system on `(ℝ³ \ {0})⁴ × (ℝ³ \ {0})⁴ × ℝ⁴` (encoded in `Fin 28 → ℝ` via
`(P, L, z)`) is not the common zero locus of any family of polynomials in `Fin 28` variables. -/
theorem not_algebraic_upstairs_ray_system :
    ¬ ∃ S : Set (MvPolynomial (Fin 28) ℝ),
      {w : Fin 28 → ℝ |
        let P : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨3 * i.val + k.val, by omega⟩)
        let L : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨12 + 3 * i.val + k.val, by omega⟩)
        let z : Fin 4 → ℝ := fun i ↦ w ⟨24 + i.val, by omega⟩
        (∀ i : Fin 4, P i ≠ 0) ∧ (∀ i : Fin 4, L i ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ • P i = (z i * ‖L 3‖) • L i)} =
      {w : Fin 28 → ℝ | ∀ f ∈ S, MvPolynomial.aeval w f = 0} := by
  rintro ⟨S, hS⟩
  have hvanish : ∀ f ∈ S, upstairsEvalPoly f = 0 :=
    upstairsEval_vanish_of_mem fun _ ht f hf ↦ (hS.subset (upstairsCurve_pos ht)) f hf
  apply upstairsCurve_neg_not_mem
  rw [hS]
  intro f hf
  rw [← eval_upstairsEvalPoly, hvanish f hf, Polynomial.eval_zero]

/-- Open-domain 4-point non-algebraicity upstairs (Remark `\label{r:nonalgebraic}`): even
restricted to the open domain `{(P, L, z) | ∀ i, P i ≠ 0 ∧ L i ≠ 0 ∧ ⟪L i, L 3⟫ ≠ 0}`, the
unreduced ray-incidence system `⟪L i, L 3⟫ • P i = (z i * ‖L 3‖) • L i` is not cut out by any
family of polynomials in `Fin 28` variables. -/
theorem not_algebraic_upstairs_ray_system_on_open :
    ¬ ∃ S : Set (MvPolynomial (Fin 28) ℝ),
      {w : Fin 28 → ℝ |
        let P : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨3 * i.val + k.val, by omega⟩)
        let L : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨12 + 3 * i.val + k.val, by omega⟩)
        let z : Fin 4 → ℝ := fun i ↦ w ⟨24 + i.val, by omega⟩
        (∀ i : Fin 4, P i ≠ 0) ∧ (∀ i : Fin 4, L i ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ • P i = (z i * ‖L 3‖) • L i)} =
      {w : Fin 28 → ℝ |
        let P : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨3 * i.val + k.val, by omega⟩)
        let L : Fin 4 → Euc3 :=
          fun i ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ w ⟨12 + 3 * i.val + k.val, by omega⟩)
        (∀ i : Fin 4, P i ≠ 0) ∧ (∀ i : Fin 4, L i ≠ 0) ∧
          (∀ i : Fin 4, ⟪L i, L 3⟫ ≠ 0) ∧
          ∀ f ∈ S, MvPolynomial.aeval w f = 0} := by
  rintro ⟨S, hS⟩
  have hvanish : ∀ f ∈ S, upstairsEvalPoly f = 0 :=
    upstairsEval_vanish_of_mem fun _ ht f hf ↦ (hS.subset (upstairsCurve_pos ht)).2.2.2 f hf
  apply upstairsCurve_neg_not_mem
  rw [hS]
  exact ⟨upstairsCurve_neg_open.1, upstairsCurve_neg_open.2.1, upstairsCurve_neg_open.2.2,
    fun f hf ↦ by rw [← eval_upstairsEvalPoly, hvanish f hf, Polynomial.eval_zero]⟩

end Papers.arxiv_2501_13058

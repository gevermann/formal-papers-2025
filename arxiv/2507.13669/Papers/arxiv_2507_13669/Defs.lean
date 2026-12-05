module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Rafael López, "A Note on Helicoidal Singular Minimal
Surfaces", arXiv:2507.13669 (2025-07-18), https://arxiv.org/abs/2507.13669v1.
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2507_13669/README.md. -/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Helicoidal Singular Minimal Surfaces

Foundational Euclidean geometry, mean curvature, helicoidal rigid motions, and singular minimal
surface predicates on `ℝ³ = EuclideanSpace ℝ (Fin 3)` and `ℝ² = EuclideanSpace ℝ (Fin 2)`:

1. **Halfspace and vertical twist axis**: `Papers.arxiv_2507_13669.halfSpace`,
   `Papers.arxiv_2507_13669.zAxis`, and
   `Papers.arxiv_2507_13669.zAxis_subset_orthogonal_iff`.
2. **Sum of principal curvatures**: `Papers.arxiv_2507_13669.sumMeanCurvature`
   ($H = \kappa_1 + \kappa_2 = 2 H_{\mathrm{avg}}$), bridged to `TauCeti.meanCurvatureVector` and
   the classical first/second fundamental form ratio, together with Euclidean motion and
   orientation-invariant transformation laws.
3. **$\alpha$-singular minimal surfaces**: `Papers.arxiv_2507_13669.IsSingularMinimalOn`
   encoding $H(p) = \alpha \langle N(p), \vec{v} \rangle / \langle p, \vec{v} \rangle$ inside
   `halfSpace v`, invariant under arbitrary `C²` nondegenerate reparametrizations (both
   orientation-preserving and orientation-reversing).
4. **Helicoidal motions and parametrizations**: `Papers.arxiv_2507_13669.helicoidalMotion`,
   `Papers.arxiv_2507_13669.helicoidalMotionEquiv`,
   `Papers.arxiv_2507_13669.helicoidalProfile`, and
   `Papers.arxiv_2507_13669.helicoidalParam`, together with $\mathcal{H}_t$-invariance of
   generated surfaces and the obstruction
   `Papers.arxiv_2507_13669.not_subset_halfSpace_of_helicoidalInvariant` showing why nontrivial
   $\mathcal{H}_t$-invariant surfaces cannot be globally contained in `halfSpace v` when
   $h \neq 0$ or $v_3 = 0$.

## Main declarations

- `Papers.arxiv_2507_13669.halfSpace`, `Papers.arxiv_2507_13669.isOpen_halfSpace`,
  `Papers.arxiv_2507_13669.zAxis`, `Papers.arxiv_2507_13669.zAxis_subset_orthogonal_iff`.
- `Papers.arxiv_2507_13669.sumMeanCurvature`,
  `Papers.arxiv_2507_13669.sumMeanCurvature_eq_inner_meanCurvatureVector`,
  `Papers.arxiv_2507_13669.sumMeanCurvature_eq_div_symm`.
- `Papers.arxiv_2507_13669.IsSingularMinimalOn`,
  `Papers.arxiv_2507_13669.IsSingularMinimalOn.comp_reparam`.
- `Papers.arxiv_2507_13669.helicoidalMotion`,
  `Papers.arxiv_2507_13669.helicoidalMotionEquiv`,
  `Papers.arxiv_2507_13669.helicoidalMotion_add`,
  `Papers.arxiv_2507_13669.isometry_helicoidalMotion`.
- `Papers.arxiv_2507_13669.helicoidalProfile`, `Papers.arxiv_2507_13669.helicoidalParam`,
  `Papers.arxiv_2507_13669.image_helicoidalMotion_helicoidalParam`,
  `Papers.arxiv_2507_13669.not_subset_halfSpace_of_helicoidalInvariant`.

## Source correspondence

Corresponds to Section 1 (lines 74–94) and Section 2 (lines 112–117) of
`helicoidal-singular-for-arxiv.tex`:
- Halfspace $\mathbb{R}^3_+$, $H = \kappa_1 + \kappa_2$, and singular minimal surface equation
  `\eqref{eq1}`: `halfSpace`, `sumMeanCurvature`, `IsSingularMinimalOn`.
- One-parameter group of helicoidal motions $\{\mathcal{H}_t : t \in \mathbb{R}\}$:
  `helicoidalMotion`, `helicoidalMotionEquiv`, `helicoidalMotion_add`,
  `isometry_helicoidalMotion`.
- Helicoidal surface parametrization `\eqref{para}`: `helicoidalProfile`, `helicoidalParam`,
  `image_helicoidalMotion_helicoidalParam`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13669

open Function Matrix ParametricSurface Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Open halfspace and twist axis -/

section HalfspaceAndAxis

/-- The open halfspace `{p ∈ ℝ³ | 0 < ⟪p, v⟫}` associated to `v : ℝ³`. -/
def halfSpace (v : ℝ³) : Set ℝ³ :=
  {p : ℝ³ | 0 < ⟪p, v⟫}

/-- Unfolding identity for `Papers.arxiv_2507_13669.halfSpace`. -/
theorem halfSpace_def (v : ℝ³) : halfSpace v = {p : ℝ³ | 0 < ⟪p, v⟫} := by
  rw [halfSpace]

@[simp, grind =]
theorem mem_halfSpace_iff {v p : ℝ³} : p ∈ halfSpace v ↔ 0 < ⟪p, v⟫ := Iff.rfl

/-- `halfSpace v` is open in `ℝ³`. -/
theorem isOpen_halfSpace (v : ℝ³) : IsOpen (halfSpace v) :=
  isOpen_lt continuous_const (continuous_id.inner continuous_const)

/-- The vertical `z`-axis `{p ∈ ℝ³ | p 0 = 0 ∧ p 1 = 0}` in `ℝ³`. -/
def zAxis : Set ℝ³ :=
  {p : ℝ³ | p 0 = 0 ∧ p 1 = 0}

/-- Unfolding identity for `Papers.arxiv_2507_13669.zAxis`. -/
theorem zAxis_def : zAxis = {p : ℝ³ | p 0 = 0 ∧ p 1 = 0} := by
  rw [zAxis]

@[simp, grind =]
theorem mem_zAxis_iff {p : ℝ³} : p ∈ zAxis ↔ p 0 = 0 ∧ p 1 = 0 := Iff.rfl

/-- The `z`-axis is contained in the hyperplane `{p : ℝ³ | ⟪p, v⟫ = 0}` if and only if
`v 2 = 0`. -/
theorem zAxis_subset_orthogonal_iff (v : ℝ³) :
    zAxis ⊆ {p : ℝ³ | ⟪p, v⟫ = 0} ↔ v 2 = 0 := by
  refine ⟨fun h ↦ ?_, fun hv p hp ↦ ?_⟩
  · have he2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ zAxis := by
      simp [mem_zAxis_iff]
    have hinner := h he2
    simpa [EuclideanSpace.inner_single_left] using hinner
  · rw [mem_zAxis_iff] at hp
    simp only [Set.mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three]
    rw [hp.1, hp.2, hv]
    ring

end HalfspaceAndAxis

/-! ### Sum of principal curvatures and the singular minimal surface equation -/

section SingularMinimal

/-- The scalar mean curvature `H = κ₁ + κ₂ = 2 * ParametricSurface.meanCurvature σ p`,
matching the sum-of-principal-curvatures convention. When `normalCross σ p = 0`, it vanishes
by convention. -/
def sumMeanCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  2 * meanCurvature σ p

/-- Defining formula for `Papers.arxiv_2507_13669.sumMeanCurvature`. -/
theorem sumMeanCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    sumMeanCurvature σ p = 2 * meanCurvature σ p := by
  rw [sumMeanCurvature]

@[simp]
theorem sumMeanCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) :
    sumMeanCurvature σ p = 0 := by
  rw [sumMeanCurvature_def, meanCurvature_of_normalCross_eq_zero h, mul_zero]

/-- At any point, `sumMeanCurvature σ p` equals the negative trace of `weingartenMatrix σ p`. -/
theorem sumMeanCurvature_eq_neg_trace_weingartenMatrix (σ : ℝ² → ℝ³) (p : ℝ²) :
    sumMeanCurvature σ p = -(weingartenMatrix σ p).trace := by
  rw [sumMeanCurvature_def, meanCurvature_def]
  ring

/-- At any `C²` point of `σ`, `sumMeanCurvature σ p` equals the normal component of
`TauCeti.meanCurvatureVector σ p`. -/
theorem sumMeanCurvature_eq_inner_meanCurvatureVector {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    sumMeanCurvature σ p = ⟪unitNormal σ p, TauCeti.meanCurvatureVector σ p⟫ := by
  rw [sumMeanCurvature_def, meanCurvature_eq_half_inner_meanCurvatureVector hσ]
  ring

/-- Classical coordinate quotient formula for `sumMeanCurvature`: at any regular point,
`H = (e G - (f₀₁ + f₁₀) F + g E) / (E G - F²)`. -/
theorem sumMeanCurvature_eq_div {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    let I := firstFundForm σ p
    let II := secondFundFormMat σ p
    sumMeanCurvature σ p =
      (II 0 0 * I 1 1 - (II 0 1 + II 1 0) * I 0 1 + II 1 1 * I 0 0) /
        (I 0 0 * I 1 1 - I 0 1 ^ 2) := by
  intro I II
  rw [sumMeanCurvature_def, meanCurvature_eq_div hnc]
  exact (mul_div_assoc' _ _ _).trans (mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0))

/-- Symmetric classical coordinate quotient formula for `sumMeanCurvature`: at any `C²` regular
point, `H = (e G - 2 f F + g E) / (E G - F²)`. -/
theorem sumMeanCurvature_eq_div_symm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    let I := firstFundForm σ p
    let II := secondFundFormMat σ p
    sumMeanCurvature σ p =
      (II 0 0 * I 1 1 - 2 * II 0 1 * I 0 1 + II 1 1 * I 0 0) /
        (I 0 0 * I 1 1 - I 0 1 ^ 2) := by
  intro I II
  rw [sumMeanCurvature_def, meanCurvature_eq_div_symm hσ hnc]
  exact (mul_div_assoc' _ _ _).trans (mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0))

/-- Ambient translation preserves `sumMeanCurvature`. -/
@[simp]
theorem sumMeanCurvature_add_const (σ : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    sumMeanCurvature (fun q ↦ σ q + c) p = sumMeanCurvature σ p := by
  rw [sumMeanCurvature_def, sumMeanCurvature_def, meanCurvature_add_const]

/-- Cross-product-preserving linear isometries preserve `sumMeanCurvature`. -/
theorem sumMeanCurvature_comp_isometry (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hQ : ∀ u v : ℝ³, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : ℝ² → ℝ³) (p : ℝ²) :
    sumMeanCurvature (Q ∘ σ) p = sumMeanCurvature σ p := by
  rw [sumMeanCurvature_def, sumMeanCurvature_def, meanCurvature_comp_isometry Q hQ]

/-- Vertical-axis rotation preserves `sumMeanCurvature`. -/
theorem sumMeanCurvature_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    sumMeanCurvature (rotationZ θ ∘ σ) p = sumMeanCurvature σ p := by
  rw [sumMeanCurvature_def, sumMeanCurvature_def, meanCurvature_comp_rotationZ]

/-- Orientation-preserving `C²` reparametrization preserves `sumMeanCurvature`. -/
theorem sumMeanCurvature_comp_of_det_pos {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det) :
    sumMeanCurvature (σ ∘ φ) p = sumMeanCurvature σ (φ p) := by
  rw [sumMeanCurvature_def, sumMeanCurvature_def, meanCurvature_comp_of_det_pos hσ hφ hdet]

/-- Orientation-reversing `C²` reparametrization negates `sumMeanCurvature`. -/
theorem sumMeanCurvature_comp_of_det_neg {σ : ℝ² → ℝ³} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ (φ p)) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det < 0) :
    sumMeanCurvature (σ ∘ φ) p = -sumMeanCurvature σ (φ p) := by
  rw [sumMeanCurvature_def, sumMeanCurvature_def, meanCurvature_comp_of_det_neg hσ hφ hdet, mul_neg]

/-- A parametrized surface `σ : ℝ² → ℝ³` satisfies the **$\alpha$-singular minimal surface
equation** with respect to `v : ℝ³` on `U ⊆ ℝ²` if every point `p ∈ U` is regular
(`normalCross σ p ≠ 0`), lies in the open halfspace `halfSpace v`, and satisfies
`sumMeanCurvature σ p = α * (⟪unitNormal σ p, v⟫ / ⟪σ p, v⟫)`. -/
def IsSingularMinimalOn (σ : ℝ² → ℝ³) (α : ℝ) (v : ℝ³) (U : Set ℝ²) : Prop :=
  ∀ p ∈ U, normalCross σ p ≠ 0 ∧ σ p ∈ halfSpace v ∧
    sumMeanCurvature σ p = α * (⟪unitNormal σ p, v⟫ / ⟪σ p, v⟫)

/-- Defining formula for `Papers.arxiv_2507_13669.IsSingularMinimalOn`. -/
theorem isSingularMinimalOn_def (σ : ℝ² → ℝ³) (α : ℝ) (v : ℝ³) (U : Set ℝ²) :
    IsSingularMinimalOn σ α v U =
      ∀ p ∈ U, normalCross σ p ≠ 0 ∧ σ p ∈ halfSpace v ∧
        sumMeanCurvature σ p = α * (⟪unitNormal σ p, v⟫ / ⟪σ p, v⟫) := by
  rw [IsSingularMinimalOn]

@[simp, grind =]
theorem isSingularMinimalOn_iff (σ : ℝ² → ℝ³) (α : ℝ) (v : ℝ³) (U : Set ℝ²) :
    IsSingularMinimalOn σ α v U ↔
      ∀ p ∈ U, normalCross σ p ≠ 0 ∧ σ p ∈ halfSpace v ∧
        sumMeanCurvature σ p = α * (⟪unitNormal σ p, v⟫ / ⟪σ p, v⟫) := Iff.rfl

/-- Restricting the domain preserves `IsSingularMinimalOn`. -/
theorem IsSingularMinimalOn.mono {σ : ℝ² → ℝ³} {α : ℝ} {v : ℝ³} {U V : Set ℝ²}
    (h : IsSingularMinimalOn σ α v U) (hVU : V ⊆ U) :
    IsSingularMinimalOn σ α v V := fun p hp ↦ h p (hVU hp)

/-- Any `C²` regular reparametrization `φ` (orientation-preserving or orientation-reversing)
pulls back `IsSingularMinimalOn`. -/
theorem IsSingularMinimalOn.comp_reparam {σ : ℝ² → ℝ³} {α : ℝ} {v : ℝ³} {U V : Set ℝ²}
    {φ : ℝ² → ℝ²} (h : IsSingularMinimalOn σ α v U) (hmaps : MapsTo φ V U)
    (hσ : ∀ p ∈ V, ContDiffAt ℝ 2 σ (φ p)) (hφ : ∀ p ∈ V, ContDiffAt ℝ 2 φ p)
    (hdet : ∀ p ∈ V, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ p)).det ≠ 0) :
    IsSingularMinimalOn (σ ∘ φ) α v V := by
  intro p hp
  obtain ⟨hnc, hhalf, hEq⟩ := h (φ p) (hmaps hp)
  have hσd := (hσ p hp).differentiableAt (by norm_num)
  have hφd := (hφ p hp).differentiableAt (by norm_num)
  have hdet_ne := hdet p hp
  refine ⟨?_, hhalf, ?_⟩
  · rw [normalCross_comp hσd hφd]
    exact smul_ne_zero hdet_ne hnc
  · rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · rw [sumMeanCurvature_comp_of_det_neg (hσ p hp) (hφ p hp) hneg,
        unitNormal_comp_of_det_neg hσd hφd hneg, inner_neg_left, neg_div, mul_neg, hEq]; rfl
    · rw [sumMeanCurvature_comp_of_det_pos (hσ p hp) (hφ p hp) hpos,
        unitNormal_comp_of_det_pos hσd hφd hpos, hEq]; rfl

end SingularMinimal

/-! ### Helicoidal rigid motions and parametrizations -/

section HelicoidalGroup

/-- The **helicoidal motion** $\mathcal{H}_t$ around the `z`-axis with pitch `h`, sending
`(x, y, z) ↦ (x cos t - y sin t, x sin t + y cos t, z + h t)`. -/
def helicoidalMotion (h t : ℝ) (p : ℝ³) : ℝ³ :=
  rotationZ t p + (h * t) • EuclideanSpace.single 2 1

/-- Unfolding identity for `Papers.arxiv_2507_13669.helicoidalMotion`. -/
theorem helicoidalMotion_def (h t : ℝ) (p : ℝ³) :
    helicoidalMotion h t p = rotationZ t p + (h * t) • EuclideanSpace.single 2 1 := by
  rw [helicoidalMotion]

@[simp, grind =]
theorem helicoidalMotion_apply_zero (h t : ℝ) (p : ℝ³) :
    helicoidalMotion h t p 0 = Real.cos t * p 0 - Real.sin t * p 1 := by
  rw [helicoidalMotion_def, PiLp.add_apply, PiLp.smul_apply, rotationZ_apply_zero]
  simp

@[simp, grind =]
theorem helicoidalMotion_apply_one (h t : ℝ) (p : ℝ³) :
    helicoidalMotion h t p 1 = Real.sin t * p 0 + Real.cos t * p 1 := by
  rw [helicoidalMotion_def, PiLp.add_apply, PiLp.smul_apply, rotationZ_apply_one]
  simp

@[simp, grind =]
theorem helicoidalMotion_apply_two (h t : ℝ) (p : ℝ³) :
    helicoidalMotion h t p 2 = p 2 + h * t := by
  rw [helicoidalMotion_def, PiLp.add_apply, PiLp.smul_apply, rotationZ_apply_two]
  simp [smul_eq_mul]

/-- At `t = 0`, `helicoidalMotion h 0` is the identity map. -/
@[simp]
theorem helicoidalMotion_zero (h : ℝ) (p : ℝ³) : helicoidalMotion h 0 p = p := by
  ext k; fin_cases k <;> simp

/-- Composition law for the one-parameter helicoidal group:
$\mathcal{H}_{t_1}(\mathcal{H}_{t_2}(p)) = \mathcal{H}_{t_1 + t_2}(p)$. -/
theorem helicoidalMotion_add (h t₁ t₂ : ℝ) (p : ℝ³) :
    helicoidalMotion h t₁ (helicoidalMotion h t₂ p) = helicoidalMotion h (t₁ + t₂) p := by
  ext k
  fin_cases k
  · simp [Real.cos_add, Real.sin_add]; ring
  · simp [Real.cos_add, Real.sin_add]; ring
  · simp; ring

/-- At pitch `h = 0`, `helicoidalMotion 0 t` reduces to pure rotation around the `z`-axis. -/
theorem helicoidalMotion_eq_rotationZ_of_pitch_zero (t : ℝ) (p : ℝ³) :
    helicoidalMotion 0 t p = rotationZ t p := by
  rw [helicoidalMotion_def, zero_mul, zero_smul, add_zero]

/-- The bundled isometric equivalence $\mathcal{H}_t : \mathbb{R}^3 \simeq_i \mathbb{R}^3$. -/
def helicoidalMotionEquiv (h t : ℝ) : ℝ³ ≃ᵢ ℝ³ where
  toFun := helicoidalMotion h t
  invFun := helicoidalMotion h (-t)
  left_inv p := by rw [helicoidalMotion_add, neg_add_cancel, helicoidalMotion_zero]
  right_inv p := by rw [helicoidalMotion_add, add_neg_cancel, helicoidalMotion_zero]
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q ↦ ?_
    change dist (rotationZ t p + (h * t) • EuclideanSpace.single 2 1)
      (rotationZ t q + (h * t) • EuclideanSpace.single 2 1) = dist p q
    rw [dist_add_right, (rotationZ t).isometry.dist_eq p q]

@[simp, grind =]
theorem helicoidalMotionEquiv_apply (h t : ℝ) (p : ℝ³) :
    helicoidalMotionEquiv h t p = helicoidalMotion h t p := by
  rw [helicoidalMotionEquiv]; rfl

@[simp]
theorem helicoidalMotionEquiv_symm (h t : ℝ) :
    (helicoidalMotionEquiv h t).symm = helicoidalMotionEquiv h (-t) := by
  ext p; rfl

/-- Every helicoidal motion `helicoidalMotion h t` is an ambient Euclidean isometry. -/
theorem isometry_helicoidalMotion (h t : ℝ) : Isometry (helicoidalMotion h t) :=
  (helicoidalMotionEquiv h t).isometry

/-- Helicoidal motions map the `z`-axis onto itself. -/
theorem helicoidalMotion_mem_zAxis_iff (h t : ℝ) (p : ℝ³) :
    helicoidalMotion h t p ∈ zAxis ↔ p ∈ zAxis := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hback : helicoidalMotion h (-t) (helicoidalMotion h t p) = p := by
      rw [helicoidalMotion_add, neg_add_cancel, helicoidalMotion_zero]
    rw [← hback, mem_zAxis_iff]
    rw [mem_zAxis_iff] at hp
    simp [hp.1, hp.2]
  · rw [mem_zAxis_iff] at hp ⊢
    simp [hp.1, hp.2]

/-- The planar profile curve `γ(s) = (x(s), 0, z(s))` in the `(x, z)`-plane `{y = 0}`. -/
def helicoidalProfile (x z : ℝ → ℝ) (s : ℝ) : ℝ³ :=
  toLp 2 ![x s, 0, z s]

/-- Unfolding identity for `Papers.arxiv_2507_13669.helicoidalProfile`. -/
theorem helicoidalProfile_def (x z : ℝ → ℝ) (s : ℝ) :
    helicoidalProfile x z s = toLp 2 ![x s, 0, z s] := by
  rw [helicoidalProfile]

@[simp, grind =]
theorem helicoidalProfile_apply_zero (x z : ℝ → ℝ) (s : ℝ) :
    helicoidalProfile x z s 0 = x s := by
  rw [helicoidalProfile_def]; rfl

@[simp, grind =]
theorem helicoidalProfile_apply_one (x z : ℝ → ℝ) (s : ℝ) :
    helicoidalProfile x z s 1 = 0 := by
  rw [helicoidalProfile_def]; rfl

@[simp, grind =]
theorem helicoidalProfile_apply_two (x z : ℝ → ℝ) (s : ℝ) :
    helicoidalProfile x z s 2 = z s := by
  rw [helicoidalProfile_def]; rfl

/-- The **helicoidal surface parametrization**
`Ψ(s, t) = H_t(x(s), 0, z(s)) = (x(s) cos t, x(s) sin t, z(s) + h t)` with `s = p 0` and
`t = p 1`. -/
def helicoidalParam (x z : ℝ → ℝ) (h : ℝ) (p : ℝ²) : ℝ³ :=
  helicoidalMotion h (p 1) (helicoidalProfile x z (p 0))

/-- Unfolding identity for `Papers.arxiv_2507_13669.helicoidalParam`. -/
theorem helicoidalParam_def (x z : ℝ → ℝ) (h : ℝ) (p : ℝ²) :
    helicoidalParam x z h p = helicoidalMotion h (p 1) (helicoidalProfile x z (p 0)) := by
  rw [helicoidalParam]

@[simp, grind =]
theorem helicoidalParam_apply_zero (x z : ℝ → ℝ) (h : ℝ) (p : ℝ²) :
    helicoidalParam x z h p 0 = x (p 0) * Real.cos (p 1) := by
  rw [helicoidalParam_def, helicoidalMotion_apply_zero]
  simp [mul_comm]

@[simp, grind =]
theorem helicoidalParam_apply_one (x z : ℝ → ℝ) (h : ℝ) (p : ℝ²) :
    helicoidalParam x z h p 1 = x (p 0) * Real.sin (p 1) := by
  rw [helicoidalParam_def, helicoidalMotion_apply_one]
  simp [mul_comm]

@[simp, grind =]
theorem helicoidalParam_apply_two (x z : ℝ → ℝ) (h : ℝ) (p : ℝ²) :
    helicoidalParam x z h p 2 = z (p 0) + h * p 1 := by
  rw [helicoidalParam_def, helicoidalMotion_apply_two]
  simp

/-- Action of `helicoidalMotion h t` on `helicoidalParam x z h` shifts the second parameter by `t`.
-/
theorem helicoidalMotion_helicoidalParam (x z : ℝ → ℝ) (h t : ℝ) (p : ℝ²) :
    helicoidalMotion h t (helicoidalParam x z h p) =
      helicoidalParam x z h (toLp 2 ![p 0, p 1 + t]) := by
  rw [helicoidalParam_def, helicoidalMotion_add, helicoidalParam_def]
  simp [add_comm]

/-- A surface `Ψ '' {p | p 0 ∈ I}` generated by `helicoidalParam x z h` is invariant under
`helicoidalMotion h t` for every `t : ℝ`. -/
theorem image_helicoidalMotion_helicoidalParam (x z : ℝ → ℝ) (h t : ℝ) (I : Set ℝ) :
    helicoidalMotion h t '' (helicoidalParam x z h '' {p : ℝ² | p 0 ∈ I}) =
      helicoidalParam x z h '' {p : ℝ² | p 0 ∈ I} := by
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨toLp 2 ![p 0, p 1 + t], ?_, (helicoidalMotion_helicoidalParam x z h t p).symm⟩
    simpa using hp
  · rintro ⟨p, hp, rfl⟩
    refine ⟨helicoidalParam x z h (toLp 2 ![p 0, p 1 - t]), ?_, ?_⟩
    · refine ⟨toLp 2 ![p 0, p 1 - t], ?_, rfl⟩
      simpa using hp
    · rw [helicoidalMotion_helicoidalParam]
      congr 1
      ext i
      fin_cases i <;> simp

/-- **Global halfspace obstruction for $\mathcal{H}_t$-invariant sets.** No nonempty set
`S ⊆ ℝ³` invariant under `{helicoidalMotion h t | t : ℝ}` can be globally contained in the
open halfspace `halfSpace v` when either `h ≠ 0` or `v 2 = 0`. Hence singular minimal helicoidal
surfaces are studied on their nonempty open intersection with `halfSpace v`. -/
theorem not_subset_halfSpace_of_helicoidalInvariant {S : Set ℝ³} {h : ℝ} {v : ℝ³}
    (hS : S.Nonempty) (hinv : ∀ t : ℝ, helicoidalMotion h t '' S = S)
    (hcase : h ≠ 0 ∨ v 2 = 0) :
    ¬ S ⊆ halfSpace v := by
  intro hsub
  obtain ⟨p, hp⟩ := hS
  have hmem : ∀ t : ℝ, 0 < ⟪helicoidalMotion h t p, v⟫ := fun t ↦
    hsub ((hinv t).subset ⟨p, hp, rfl⟩)
  by_cases hv2 : v 2 = 0
  · have hsum : ⟪helicoidalMotion h 0 p, v⟫ + ⟪helicoidalMotion h Real.pi p, v⟫ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        helicoidalMotion_apply_zero, helicoidalMotion_apply_one, helicoidalMotion_apply_two,
        Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, hv2]
      ring
    linarith [hmem 0, hmem Real.pi]
  · have hh : h ≠ 0 := hcase.resolve_right hv2
    let B : ℝ := (|p 0| + |p 1|) * (|v 0| + |v 1|)
    let t : ℝ := (-B - 1 - p 2 * v 2) / (h * v 2)
    have hhv2 : h * v 2 ≠ 0 := mul_ne_zero hh hv2
    have hlin : (p 2 + h * t) * v 2 = -B - 1 := by
      dsimp [t]
      field_simp [hhv2]
      ring
    have hxy :
        (Real.cos t * p 0 - Real.sin t * p 1) * v 0 +
          (Real.sin t * p 0 + Real.cos t * p 1) * v 1 ≤ B := by
      have h1 : |(Real.cos t * p 0 - Real.sin t * p 1) * v 0| ≤ (|p 0| + |p 1|) * |v 0| := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc
          |Real.cos t * p 0 - Real.sin t * p 1|
              ≤ |Real.cos t * p 0| + |Real.sin t * p 1| := abs_sub _ _
          _ = |Real.cos t| * |p 0| + |Real.sin t| * |p 1| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |p 0| + 1 * |p 1| := add_le_add
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _))
          _ = |p 0| + |p 1| := by ring
      have h2 : |(Real.sin t * p 0 + Real.cos t * p 1) * v 1| ≤ (|p 0| + |p 1|) * |v 1| := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc
          |Real.sin t * p 0 + Real.cos t * p 1|
              ≤ |Real.sin t * p 0| + |Real.cos t * p 1| := abs_add_le _ _
          _ = |Real.sin t| * |p 0| + |Real.cos t| * |p 1| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |p 0| + 1 * |p 1| := add_le_add
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg _))
          _ = |p 0| + |p 1| := by ring
      calc
        (Real.cos t * p 0 - Real.sin t * p 1) * v 0 +
            (Real.sin t * p 0 + Real.cos t * p 1) * v 1
            ≤ |(Real.cos t * p 0 - Real.sin t * p 1) * v 0| +
              |(Real.sin t * p 0 + Real.cos t * p 1) * v 1| :=
              add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ (|p 0| + |p 1|) * |v 0| + (|p 0| + |p 1|) * |v 1| := add_le_add h1 h2
        _ = B := by dsimp [B]; ring
    have hlt := hmem t
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      helicoidalMotion_apply_zero, helicoidalMotion_apply_one, helicoidalMotion_apply_two] at hlt
    linarith

end HelicoidalGroup

end

end Papers.arxiv_2507_13669

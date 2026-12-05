module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Papers.arxiv_2501_15015.SphericalFront

/-!
# Reflected Caustics of Cylinders over Planar Curves (`arXiv:2501.15015v1`, Sections 1--2)

Extrinsic differential geometry, Frenet-frame decomposition, virtual characteristic quadratics, and
explicit reflected wave front caustics (catacaustics) for vertical cylinders over unit-speed planar
curves under both flat parallel illumination and spherical point-source illumination from the
origin, following Sections 1 and 2 of Alexander Yampolsky and Oleksandr Fursenko, *Caustics of wave
fronts reflected by a surface* (`arXiv:2501.15015v1`).

## Main declarations

* **Horizontal plane embedding and cylinder over a unit-speed planar curve**:
  `Papers.arxiv_2501_15015.embedXY`, `Papers.arxiv_2501_15015.embedXY_def`,
  `Papers.arxiv_2501_15015.embedXY_apply_zero`, `Papers.arxiv_2501_15015.embedXY_apply_one`,
  `Papers.arxiv_2501_15015.embedXY_apply_two`, `Papers.arxiv_2501_15015.inner_embedXY_single_two`,
  `Papers.arxiv_2501_15015.planarCylinderSurf`, `Papers.arxiv_2501_15015.planarCylinderTau`,
  `Papers.arxiv_2501_15015.planarCylinderNormal`,
  `Papers.arxiv_2501_15015.planarCylinder_orthonormalFrame`,
  `Papers.arxiv_2501_15015.planarCylinder_deriv_embedXY_deriv`,
  `Papers.arxiv_2501_15015.planarCylinderNormal_eq_neg_unitNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_planarCylinder`,
  `Papers.arxiv_2501_15015.planarCylinder_firstFundForm`,
  `Papers.arxiv_2501_15015.planarCylinder_orientedSecondFundForm`,
  `Papers.arxiv_2501_15015.planarCylinder_orientedShapeMatrix`,
  `Papers.arxiv_2501_15015.planarCylinder_curvatures`.
* **Flat incident wave front reflected by a planar cylinder**:
  `Papers.arxiv_2501_15015.planarCylinderFlatCaustic`,
  `Papers.arxiv_2501_15015.planarCylinder_flatIncident_decomp`,
  `Papers.arxiv_2501_15015.planarCylinder_exists_flatIncident_angle`,
  `Papers.arxiv_2501_15015.planarCylinder_flatCausticQuadratic`,
  `Papers.arxiv_2501_15015.planarCylinder_flatCausticQuadratic_of_angle`,
  `Papers.arxiv_2501_15015.planarCylinderFlatCaustic_eq_of_angle`,
  `Papers.arxiv_2501_15015.planarCylinder_frontalFocalSet_flatReflectedFront`.
* **Spherical incident wave front reflected by a planar cylinder**:
  `Papers.arxiv_2501_15015.planarCylinderSphericalCrossCaustic`,
  `Papers.arxiv_2501_15015.planarCylinder_exists_sphericalIncident_angles`,
  `Papers.arxiv_2501_15015.planarCylinder_sphericalCausticQuadratic_of_angles`,
  `Papers.arxiv_2501_15015.planarCylinder_sphericalCrossCaustic_eq`,
  `Papers.arxiv_2501_15015.planarCylinder_frontalFocalSet_sphericalReflectedFront_crossSection`,
  `Papers.arxiv_2501_15015.planarCylinder_shiftedCircle_witness`.

## Source correspondence

Sections 1 and 2 of `CanacausticofSurface.tex`
(`arXiv:2501.15015v1`):
* Example 1.6 and Example 2.3 cylinder setup, Frenet tangent/normal frame
  $(\boldsymbol\tau, \mathbf{e}_3, \boldsymbol\nu)$, first and second fundamental forms, and
  curvatures $K = 0$, $2 H = k(s)$ (lines 265--278 and 346--359):
  `Papers.arxiv_2501_15015.embedXY`, `Papers.arxiv_2501_15015.planarCylinderSurf`,
  `Papers.arxiv_2501_15015.planarCylinderTau`, `Papers.arxiv_2501_15015.planarCylinderNormal`,
  `Papers.arxiv_2501_15015.planarCylinder_orthonormalFrame`,
  `Papers.arxiv_2501_15015.planarCylinder_deriv_embedXY_deriv`,
  `Papers.arxiv_2501_15015.planarCylinderNormal_eq_neg_unitNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_planarCylinder`,
  `Papers.arxiv_2501_15015.planarCylinder_firstFundForm`,
  `Papers.arxiv_2501_15015.planarCylinder_orientedSecondFundForm`,
  `Papers.arxiv_2501_15015.planarCylinder_orientedShapeMatrix`, and
  `Papers.arxiv_2501_15015.planarCylinder_curvatures`.
* Example 1.6 (cylinder over a naturally parameterized planar curve under flat illumination
  $\mathbf{a} \perp \mathbf{e}_3$, lines 265--291):
  `Papers.arxiv_2501_15015.planarCylinderFlatCaustic`,
  `Papers.arxiv_2501_15015.planarCylinder_flatIncident_decomp`,
  `Papers.arxiv_2501_15015.planarCylinder_exists_flatIncident_angle`,
  `Papers.arxiv_2501_15015.planarCylinder_flatCausticQuadratic`,
  `Papers.arxiv_2501_15015.planarCylinder_flatCausticQuadratic_of_angle`,
  `Papers.arxiv_2501_15015.planarCylinderFlatCaustic_eq_of_angle`, and
  `Papers.arxiv_2501_15015.planarCylinder_frontalFocalSet_flatReflectedFront`.
* Example 2.3 (cylinder over a naturally parameterized planar curve under spherical illumination
  from the origin and horizontal cross-section $\alpha = 0$, lines 346--373):
  `Papers.arxiv_2501_15015.planarCylinderSphericalCrossCaustic`,
  `Papers.arxiv_2501_15015.planarCylinder_exists_sphericalIncident_angles`,
  `Papers.arxiv_2501_15015.planarCylinder_sphericalCausticQuadratic_of_angles`,
  `Papers.arxiv_2501_15015.planarCylinder_sphericalCrossCaustic_eq`,
  `Papers.arxiv_2501_15015.planarCylinder_frontalFocalSet_sphericalReflectedFront_crossSection`, and
  `Papers.arxiv_2501_15015.planarCylinder_shiftedCircle_witness`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix ParametricSurface Set Topology WaveFront WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_15015

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Cylinder over a unit-speed planar curve -/

section PlanarCylinderGeometry

/-- Isometric embedding $(v_0, v_1) \mapsto (v_0, v_1, 0)$ of the horizontal coordinate plane
$\mathbb{R}^2$ into $\mathbb{R}^3$. -/
def embedXY : ℝ² →ₗᵢ[ℝ] ℝ³ where
  toFun v := toLp 2 ![v 0, v 1, 0]
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c v := by ext k; fin_cases k <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two]

/-- Definitional unfolding of `WaveFront.embedXY`. -/
theorem embedXY_def (v : ℝ²) : embedXY v = toLp 2 ![v 0, v 1, 0] := rfl
@[simp, grind =] theorem embedXY_apply_zero (v : ℝ²) : embedXY v 0 = v 0 := rfl
@[simp, grind =] theorem embedXY_apply_one (v : ℝ²) : embedXY v 1 = v 1 := rfl
@[simp, grind =] theorem embedXY_apply_two (v : ℝ²) : embedXY v 2 = 0 := rfl

/-- Orthogonality of `embedXY v` to the vertical unit basis vector `single 2 1`. -/
@[simp, grind =] theorem inner_embedXY_single_two (v : ℝ²) :
    inner ℝ (embedXY v) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- Parametric vertical cylinder $\mathbf{r}(s, t) = (\gamma_0(s), \gamma_1(s), 0) + t \mathbf{e}_3$
with rulings parallel to the vertical axis over a planar curve `γ : ℝ → ℝ²`. -/
def planarCylinderSurf (γ : ℝ → ℝ²) (q : ℝ²) : ℝ³ :=
  embedXY (γ (q 0)) + q 1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
/-- Definitional unfolding of `WaveFront.planarCylinderSurf`. -/
theorem planarCylinderSurf_def (γ : ℝ → ℝ²) :
    planarCylinderSurf γ =
      fun q ↦ embedXY (γ (q 0)) + q 1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl
@[simp, grind =] theorem planarCylinderSurf_apply (γ : ℝ → ℝ²) (q : ℝ²) :
    planarCylinderSurf γ q =
      embedXY (γ (q 0)) + q 1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

/-- Horizontal unit tangent vector $\boldsymbol\tau(s) = \mathrm{embedXY}(T_\gamma(s))$ of the
planar base curve `γ` embedded in $\mathbb{R}^3$. -/
def planarCylinderTau (γ : ℝ → ℝ²) (s : ℝ) : ℝ³ :=
  embedXY (EuclideanGeometry.planarUnitTangent γ s)
/-- Definitional unfolding of `WaveFront.planarCylinderTau`. -/
theorem planarCylinderTau_def (γ : ℝ → ℝ²) (s : ℝ) :
    planarCylinderTau γ s = embedXY (EuclideanGeometry.planarUnitTangent γ s) := rfl

/-- Horizontal Frenet unit normal field $\boldsymbol\nu(s, t) = \mathrm{embedXY}(N_\gamma(s))$ on
the cylinder `planarCylinderSurf γ`. -/
def planarCylinderNormal (γ : ℝ → ℝ²) (q : ℝ²) : ℝ³ :=
  embedXY (EuclideanGeometry.planarUnitNormal γ (q 0))
/-- Definitional unfolding of `WaveFront.planarCylinderNormal`. -/
theorem planarCylinderNormal_def (γ : ℝ → ℝ²) :
    planarCylinderNormal γ = fun q ↦ embedXY (EuclideanGeometry.planarUnitNormal γ (q 0)) := rfl
@[simp, grind =] theorem planarCylinderNormal_apply (γ : ℝ → ℝ²) (q : ℝ²) :
    planarCylinderNormal γ q = embedXY (EuclideanGeometry.planarUnitNormal γ (q 0)) := rfl

private lemma planarCylinderSurf_eq_clm (γ : ℝ → ℝ²) :
    planarCylinderSurf γ = fun q : ℝ² ↦
      embedXY.toContinuousLinearMap (γ (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q)) +
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl
private lemma contDiffAt_planarCylinderSurf {γ : ℝ → ℝ²} {q : ℝ²} {m : WithTop ℕ∞}
    (hγ : ContDiffAt ℝ m γ (q 0)) : ContDiffAt ℝ m (planarCylinderSurf γ) q := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [planarCylinderSurf_eq_clm]
  exact (embedXY.toContinuousLinearMap.contDiff.contDiffAt.comp q
    (hγ.comp q P0.contDiff.contDiffAt)).add (P1.contDiff.contDiffAt.smul contDiffAt_const)
private lemma differentiableAt_planarCylinderSurf {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : DifferentiableAt ℝ γ (q 0)) : DifferentiableAt ℝ (planarCylinderSurf γ) q := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [planarCylinderSurf_eq_clm]
  exact (embedXY.toContinuousLinearMap.differentiableAt.comp q
    (hγ.comp q P0.differentiableAt)).add (P1.differentiableAt.smul_const _)
private lemma partialU_planarCylinderSurf {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : DifferentiableAt ℝ γ (q 0)) :
    partialU (planarCylinderSurf γ) q = embedXY (deriv γ (q 0)) := by
  rw [partialU_eq_deriv (differentiableAt_planarCylinderSurf hγ)]
  have hd : HasDerivAt (fun s : ℝ ↦ planarCylinderSurf γ (toLp 2 ![s, q 1]))
      (embedXY.toContinuousLinearMap (deriv γ (q 0))) (q 0) := by
    rw [show (fun s : ℝ ↦ planarCylinderSurf γ (toLp 2 ![s, q 1])) =
        fun s ↦ embedXY.toContinuousLinearMap (γ s) +
          q 1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext s; simp [planarCylinderSurf_apply]]
    exact (embedXY.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (q 0)
      hγ.hasDerivAt).add_const _
  exact hd.deriv
private lemma partialV_planarCylinderSurf {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : DifferentiableAt ℝ γ (q 0)) :
    partialV (planarCylinderSurf γ) q = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [partialV_eq_deriv (differentiableAt_planarCylinderSurf hγ)]
  have hd : HasDerivAt (fun t : ℝ ↦ planarCylinderSurf γ (toLp 2 ![q 0, t]))
      ((1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (q 1) := by
    rw [show (fun t : ℝ ↦ planarCylinderSurf γ (toLp 2 ![q 0, t])) =
        fun t ↦ embedXY (γ (q 0)) + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext t; simp [planarCylinderSurf_apply]]
    exact ((hasDerivAt_id (q 1)).smul_const _).const_add _
  rw [hd.deriv, one_smul]

/-- Orthonormality of the adapted cylindrical frame
$(\boldsymbol\tau(q_0), \mathbf{e}_3, \boldsymbol\nu(q))$ at any unit-speed parameter `q 0`. -/
theorem planarCylinder_orthonormalFrame {γ : ℝ → ℝ²} {q : ℝ²} (hunit : ‖deriv γ (q 0)‖ = 1) :
    ‖planarCylinderTau γ (q 0)‖ = 1 ∧ ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 ∧
      ‖planarCylinderNormal γ q‖ = 1 ∧
      inner ℝ (planarCylinderTau γ (q 0)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 ∧
      inner ℝ (planarCylinderTau γ (q 0)) (planarCylinderNormal γ q) = 0 ∧
      inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (planarCylinderNormal γ q) = 0 := by
  have hne : deriv γ (q 0) ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_⟩
  · rw [planarCylinderTau_def, embedXY.norm_map, EuclideanGeometry.norm_planarUnitTangent hne]
  · rw [planarCylinderNormal_apply, embedXY.norm_map, EuclideanGeometry.norm_planarUnitNormal hne]
  · rw [planarCylinderTau_def, inner_embedXY_single_two]
  · rw [planarCylinderTau_def, planarCylinderNormal_apply, embedXY.inner_map_map,
      EuclideanGeometry.inner_planarUnitTangent_planarUnitNormal]
  · rw [real_inner_comm, planarCylinderNormal_apply, inner_embedXY_single_two]

/-- Ambient Frenet derivative identity
$\frac{d}{ds}\mathrm{embedXY}(\gamma'(s))|_{s = q_0} = k(q_0)\,\boldsymbol\nu(q)$ for a $C^2$
planar curve `γ` parameterized by arc length near `q 0`. -/
theorem planarCylinder_deriv_embedXY_deriv {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1) :
    deriv (fun s ↦ embedXY (deriv γ s)) (q 0) =
      EuclideanGeometry.planarSignedCurvature γ (q 0) • planarCylinderNormal γ q := by
  have hev : (fun s ↦ embedXY (deriv γ s)) =ᶠ[𝓝 (q 0)]
      (⇑embedXY.toContinuousLinearMap ∘ EuclideanGeometry.planarUnitTangent γ) :=
    hunit.mono fun s hs ↦ by
      dsimp only [Function.comp_apply]
      rw [EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one hs]; rfl
  have hd := embedXY.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (q 0)
    (EuclideanGeometry.hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one hγ hunit.self_of_nhds)
  rw [hev.deriv_eq, hd.deriv]; simp [planarCylinderNormal_apply]

private lemma normalCross_planarCylinderSurf {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : DifferentiableAt ℝ γ (q 0)) (hunit : ‖deriv γ (q 0)‖ = 1) :
    normalCross (planarCylinderSurf γ) q = -planarCylinderNormal γ q := by
  rw [normalCross_def, ← partialU_eq_paramTangent, ← partialV_eq_paramTangent,
    partialU_planarCylinderSurf hγ, partialV_planarCylinderSurf hγ,
    ← EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one hunit]
  ext k; fin_cases k <;>
    simp [cross_apply, planarCylinderNormal_apply, EuclideanGeometry.planarUnitNormal_def]

/-- At any differentiable unit-speed point `q 0` of `γ`, the Frenet cylinder normal
`planarCylinderNormal γ q` equals `-unitNormal (planarCylinderSurf γ) q`. -/
theorem planarCylinderNormal_eq_neg_unitNormal {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : DifferentiableAt ℝ γ (q 0)) (hunit : ‖deriv γ (q 0)‖ = 1) :
    planarCylinderNormal γ q = -unitNormal (planarCylinderSurf γ) q := by
  rw [unitNormal_def, normalCross_planarCylinderSurf hγ hunit, norm_neg,
    (planarCylinder_orthonormalFrame hunit).2.2.1, inv_one, one_smul, neg_neg]

/-- For a $C^2$ planar curve `γ` at `q 0` with unit speed near `q 0`, the cylinder pair
`(planarCylinderSurf γ, planarCylinderNormal γ)` is an oriented regular frontal at `q`. -/
theorem isRegularFrontalAt_planarCylinder {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1) :
    IsRegularFrontalAt (planarCylinderSurf γ) (planarCylinderNormal γ) q := by
  have hr2 : ContDiffAt ℝ 2 (planarCylinderSurf γ) q := contDiffAt_planarCylinderSurf hγ
  have hnc : normalCross (planarCylinderSurf γ) q ≠ 0 := by
    rw [normalCross_planarCylinderSurf (hγ.differentiableAt (by norm_num)) hunit.self_of_nhds]
    exact neg_ne_zero.mpr (norm_ne_zero_iff.mp
      (by rw [(planarCylinder_orthonormalFrame hunit.self_of_nhds).2.2.1]; exact one_ne_zero))
  have hreg_neg := isRegularFrontalAt_neg_unitNormal hr2 hnc
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hdiff_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ γ (p 0) :=
    P0.continuous.continuousAt.eventually ((hγ.eventually (by simp)).mono fun _ hs ↦
      hs.differentiableAt (by norm_num))
  have hunit_ev : ∀ᶠ p in 𝓝 q, ‖deriv γ (p 0)‖ = 1 :=
    P0.continuous.continuousAt.eventually hunit
  have hev : planarCylinderNormal γ =ᶠ[𝓝 q] fun p ↦ -unitNormal (planarCylinderSurf γ) p :=
    (hdiff_ev.and hunit_ev).mono fun p ⟨hp1, hp2⟩ ↦ planarCylinderNormal_eq_neg_unitNormal hp1 hp2
  refine ⟨hr2, hreg_neg.contDiffAt_normal.congr_of_eventuallyEq hev,
    hreg_neg.injective_fderiv, ?_⟩
  filter_upwards [hreg_neg.eventually_ortho, hev] with p hp hpeq
  rwa [hpeq]

/-- At any differentiable unit-speed point `q 0` of `γ`, the first fundamental form of
`planarCylinderSurf γ` at `q` is the $2 \times 2$ identity matrix `1`. -/
theorem planarCylinder_firstFundForm {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : DifferentiableAt ℝ γ (q 0)) (hunit : ‖deriv γ (q 0)‖ = 1) :
    firstFundForm (planarCylinderSurf γ) q = 1 := by
  obtain ⟨hτ, he₃, _, hτe₃, _, _⟩ := planarCylinder_orthonormalFrame (q := q) hunit
  have hp0 : paramTangent (planarCylinderSurf γ) q 0 = planarCylinderTau γ (q 0) := by
    rw [← partialU_eq_paramTangent, partialU_planarCylinderSurf hγ, planarCylinderTau_def,
      EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one hunit]
  have hp1 : paramTangent (planarCylinderSurf γ) q 1 =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    rw [← partialV_eq_paramTangent, partialV_planarCylinderSurf hγ]
  ext i j; fin_cases i <;> fin_cases j
  · simp [firstFundForm_apply, hp0, hτ]
  · simp [firstFundForm_apply, hp0, hp1, hτe₃]
  · simp [firstFundForm_apply, hp0, hp1, real_inner_comm, hτe₃]
  · simp [firstFundForm_apply, hp1, he₃]

/-- For a $C^2$ planar curve `γ` at `q 0` with unit speed near `q 0`, the oriented second
fundamental form of `(planarCylinderSurf γ, planarCylinderNormal γ)` at `q` is
$\mathrm{diag}(k(q_0), 0)$. -/
theorem planarCylinder_orientedSecondFundForm {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1) :
    orientedSecondFundForm (planarCylinderSurf γ) (planarCylinderNormal γ) q =
      Matrix.diagonal ![EuclideanGeometry.planarSignedCurvature γ (q 0), 0] := by
  have hr2 : ContDiffAt ℝ 2 (planarCylinderSurf γ) q := contDiffAt_planarCylinderSurf hγ
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hdiff_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ γ (p 0) :=
    P0.continuous.continuousAt.eventually ((hγ.eventually (by simp)).mono fun _ hs ↦
      hs.differentiableAt (by norm_num))
  have hp0_ev : (fun p ↦ paramTangent (planarCylinderSurf γ) p 0) =ᶠ[𝓝 q]
      ((fun s ↦ embedXY (deriv γ s)) ∘ ⇑P0) :=
    hdiff_ev.mono fun p hp ↦ by
      dsimp only [Function.comp_apply]
      rw [← partialU_eq_paramTangent, partialU_planarCylinderSurf hp]
      simp [P0]
  have hp1_ev : (fun p ↦ paramTangent (planarCylinderSurf γ) p 1) =ᶠ[𝓝 q]
      fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    hdiff_ev.mono fun p hp ↦ by
      dsimp only; rw [← partialV_eq_paramTangent, partialV_planarCylinderSurf hp]
  have hd01 : paramSecondDeriv (planarCylinderSurf γ) q 0 1 = 0 := by
    rw [paramSecondDeriv_def, hp1_ev.fderiv_eq]; simp
  have hd11 : paramSecondDeriv (planarCylinderSurf γ) q 1 1 = 0 := by
    rw [paramSecondDeriv_def, hp1_ev.fderiv_eq]; simp
  have hd10 : paramSecondDeriv (planarCylinderSurf γ) q 1 0 = 0 := by
    rw [paramSecondDeriv_comm hr2 1 0, hd01]
  have hd00 : paramSecondDeriv (planarCylinderSurf γ) q 0 0 =
      EuclideanGeometry.planarSignedCurvature γ (q 0) • planarCylinderNormal γ q := by
    have hdγ' : DifferentiableAt ℝ (deriv γ) (q 0) :=
      (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hP0q : P0 q = q 0 := by simp [P0]
    have hg : HasDerivAt (fun s ↦ embedXY (deriv γ s))
        (EuclideanGeometry.planarSignedCurvature γ (q 0) • planarCylinderNormal γ q) (P0 q) := by
      rw [hP0q, ← planarCylinder_deriv_embedXY_deriv hγ hunit]
      exact (embedXY.toContinuousLinearMap.differentiableAt.comp (q 0) hdγ').hasDerivAt
    have hcomp := hg.hasFDerivAt.comp q P0.hasFDerivAt
    rw [paramSecondDeriv_def, hp0_ev.fderiv_eq, hcomp.fderiv]
    simp [P0]
  have hν_sq : inner ℝ (planarCylinderNormal γ q) (planarCylinderNormal γ q) = 1 := by
    rw [real_inner_self_eq_norm_sq, (planarCylinder_orthonormalFrame hunit.self_of_nhds).2.2.1,
      one_pow]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    orientedSecondFundForm_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hd00, real_inner_smul_left, hν_sq, mul_one]
  · rw [hd01, inner_zero_left]
  · rw [hd10, inner_zero_left]
  · rw [hd11, inner_zero_left]

/-- For a $C^2$ planar curve `γ` at `q 0` with unit speed near `q 0`, the oriented shape matrix of
`(planarCylinderSurf γ, planarCylinderNormal γ)` at `q` is $\mathrm{diag}(k(q_0), 0)$. -/
theorem planarCylinder_orientedShapeMatrix {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1) :
    orientedShapeMatrix (planarCylinderSurf γ) (planarCylinderNormal γ) q =
      Matrix.diagonal ![EuclideanGeometry.planarSignedCurvature γ (q 0), 0] := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  rw [orientedShapeMatrix_def,
    planarCylinder_firstFundForm (hγ.differentiableAt (by norm_num)) hunit.self_of_nhds,
    h1, Matrix.one_mul, planarCylinder_orientedSecondFundForm hγ hunit]

/-- Extrinsic scalar curvatures $K(q) = 0$ and $2 H(q) = k(q_0)$ of `(planarCylinderSurf γ,
planarCylinderNormal γ)` for a $C^2$ planar curve `γ` parameterized by arc length near `q 0`. -/
theorem planarCylinder_curvatures {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1) :
    orientedGaussCurvature (planarCylinderSurf γ) (planarCylinderNormal γ) q = 0 ∧
      2 * orientedMeanCurvature (planarCylinderSurf γ) (planarCylinderNormal γ) q =
        EuclideanGeometry.planarSignedCurvature γ (q 0) := by
  rw [orientedGaussCurvature_def, orientedMeanCurvature_def,
    planarCylinder_orientedShapeMatrix hγ hunit, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp

private lemma planarCylinder_ambient_decomp {γ : ℝ → ℝ²} {q : ℝ²}
    (hunit : ‖deriv γ (q 0)‖ = 1) (v : ℝ³) :
    v = inner ℝ v (planarCylinderTau γ (q 0)) • planarCylinderTau γ (q 0) +
      inner ℝ v (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      inner ℝ v (planarCylinderNormal γ q) • planarCylinderNormal γ q := by
  have hne : deriv γ (q 0) ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  have hu : ‖EuclideanGeometry.planarUnitTangent γ (q 0)‖ = 1 :=
    EuclideanGeometry.norm_planarUnitTangent hne
  let w : ℝ² := toLp 2 ![v 0, v 1]
  have hv_split : v = embedXY w + v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext k; fin_cases k <;> simp [w]
  have hw_decomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu w
  have hi_τ : inner ℝ v (planarCylinderTau γ (q 0)) =
      inner ℝ w (EuclideanGeometry.planarUnitTangent γ (q 0)) := by
    conv_lhs => rw [hv_split]
    rw [planarCylinderTau_def, inner_add_left, embedXY.inner_map_map, real_inner_smul_left,
      real_inner_comm (embedXY _), inner_embedXY_single_two, mul_zero, add_zero]
  have hi_ν : inner ℝ v (planarCylinderNormal γ q) =
      inner ℝ w (EuclideanGeometry.planarUnitNormal γ (q 0)) := by
    conv_lhs => rw [hv_split]
    rw [planarCylinderNormal_apply, inner_add_left, embedXY.inner_map_map, real_inner_smul_left,
      real_inner_comm (embedXY _), inner_embedXY_single_two, mul_zero, add_zero]
  have hi_e : inner ℝ v (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = v 2 := by
    simp [EuclideanSpace.inner_single_right]
  conv_lhs => rw [hv_split, hw_decomp]
  rw [map_add, map_smul, map_smul, ← EuclideanGeometry.planarUnitNormal_def,
    ← planarCylinderTau_def, ← planarCylinderNormal_apply, hi_τ, hi_ν, hi_e]; abel

private lemma planarCylinder_norm_sq_eq {γ : ℝ → ℝ²} {q : ℝ²}
    (hunit : ‖deriv γ (q 0)‖ = 1) (v : ℝ³) :
    inner ℝ v (planarCylinderTau γ (q 0)) ^ 2 +
      inner ℝ v (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ^ 2 +
      inner ℝ v (planarCylinderNormal γ q) ^ 2 = ‖v‖ ^ 2 := by
  obtain ⟨hτ, he₃, hν, hτe, hτν, heν⟩ := planarCylinder_orthonormalFrame (q := q) hunit
  have hττ : inner ℝ (planarCylinderTau γ (q 0)) (planarCylinderTau γ (q 0)) = 1 := by
    rw [real_inner_self_eq_norm_sq, hτ, one_pow]
  have hee : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 1 := by
    rw [real_inner_self_eq_norm_sq, he₃, one_pow]
  have hνν : inner ℝ (planarCylinderNormal γ q) (planarCylinderNormal γ q) = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have heτ : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (planarCylinderTau γ (q 0)) =
      0 := by rw [real_inner_comm, hτe]
  have hντ : inner ℝ (planarCylinderNormal γ q) (planarCylinderTau γ (q 0)) = 0 := by
    rw [real_inner_comm, hτν]
  have hνe : inner ℝ (planarCylinderNormal γ q) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      0 := by rw [real_inner_comm, heν]
  rw [← real_inner_self_eq_norm_sq]; conv_rhs => rw [planarCylinder_ambient_decomp hunit v]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hττ, hee, hνν, hτe, hτν, heν, heτ, hντ, hνe]; ring

private lemma planarCylinder_inner_of_angle {γ : ℝ → ℝ²} {q : ℝ²} {a : ℝ³} {θ : ℝ}
    (hunit : ‖deriv γ (q 0)‖ = 1)
    (ha_decomp : a = Real.sin θ • planarCylinderTau γ (q 0) +
      Real.cos θ • planarCylinderNormal γ q) :
    inner ℝ a (planarCylinderTau γ (q 0)) = Real.sin θ ∧
      inner ℝ a (planarCylinderNormal γ q) = Real.cos θ ∧
      inner ℝ a (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  obtain ⟨hτ, _, hν, hτe, hτν, heν⟩ := planarCylinder_orthonormalFrame (q := q) hunit
  refine ⟨?_, ?_, ?_⟩
  · rw [ha_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hτ, real_inner_comm (planarCylinderTau γ (q 0)), hτν]; ring
  · rw [ha_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hτν,
      real_inner_self_eq_norm_sq, hν]; ring
  · rw [ha_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hτe,
      real_inner_comm (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)), heν]; ring
end PlanarCylinderGeometry

/-! ### 2. Flat incident wave front on a planar cylinder -/
section PlanarCylinderFlatFront

/-- Finite caustic cylinder $\boldsymbol\xi^*(q) = \mathbf{r}(q) +
\frac{\langle \mathbf{a}, \boldsymbol\nu(q) \rangle}{2 k(q_0)}
(-\langle \mathbf{a}, \boldsymbol\tau(q_0) \rangle \boldsymbol\tau(q_0) +
\langle \mathbf{a}, \boldsymbol\nu(q) \rangle \boldsymbol\nu(q))$ of a flat incident front with
direction `a` reflected by `(planarCylinderSurf γ, planarCylinderNormal γ)`. -/
def planarCylinderFlatCaustic (γ : ℝ → ℝ²) (a : ℝ³) (q : ℝ²) : ℝ³ :=
  let k := EuclideanGeometry.planarSignedCurvature γ (q 0)
  let τ := planarCylinderTau γ (q 0); let ν := planarCylinderNormal γ q
  planarCylinderSurf γ q + (inner ℝ a ν / (2 * k)) • (-inner ℝ a τ • τ + inner ℝ a ν • ν)
/-- Definitional unfolding of `WaveFront.planarCylinderFlatCaustic`. -/
theorem planarCylinderFlatCaustic_def (γ : ℝ → ℝ²) (a : ℝ³) (q : ℝ²) :
    planarCylinderFlatCaustic γ a q =
      let k := EuclideanGeometry.planarSignedCurvature γ (q 0)
      let τ := planarCylinderTau γ (q 0); let ν := planarCylinderNormal γ q
      planarCylinderSurf γ q + (inner ℝ a ν / (2 * k)) • (-inner ℝ a τ • τ + inner ℝ a ν • ν) := rfl

/-- Horizontal Frenet-frame decomposition $\mathbf{a} = \langle \mathbf{a}, \boldsymbol\tau(q_0)
\rangle \boldsymbol\tau(q_0) + \langle \mathbf{a}, \boldsymbol\nu(q) \rangle \boldsymbol\nu(q)$ for
any vector `a : ℝ³` orthogonal to the vertical ruling `single 2 1` at a unit-speed point `q 0`. -/
theorem planarCylinder_flatIncident_decomp {γ : ℝ → ℝ²} {q : ℝ²} {a : ℝ³}
    (hunit : ‖deriv γ (q 0)‖ = 1)
    (hae : inner ℝ a (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0) :
    a = inner ℝ a (planarCylinderTau γ (q 0)) • planarCylinderTau γ (q 0) +
      inner ℝ a (planarCylinderNormal γ q) • planarCylinderNormal γ q := by
  conv_lhs => rw [planarCylinder_ambient_decomp hunit a]
  rw [hae, zero_smul, add_zero]

/-- Any unit vector `a : ℝ³` orthogonal to `single 2 1` admits a real angle `θ` decomposing
$\mathbf{a} = \sin\theta\,\boldsymbol\tau(q_0) + \cos\theta\,\boldsymbol\nu(q)$ at a unit-speed
point `q 0`. -/
theorem planarCylinder_exists_flatIncident_angle {γ : ℝ → ℝ²} {q : ℝ²} {a : ℝ³}
    (hunit : ‖deriv γ (q 0)‖ = 1) (ha : ‖a‖ = 1)
    (hae : inner ℝ a (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0) :
    ∃ θ : ℝ, a = Real.sin θ • planarCylinderTau γ (q 0) +
      Real.cos θ • planarCylinderNormal γ q := by
  let θ₀ := incidenceAngle (planarCylinderNormal γ q) a
  have hν : ‖planarCylinderNormal γ q‖ = 1 := (planarCylinder_orthonormalFrame hunit).2.2.1
  have hcos : Real.cos θ₀ = inner ℝ a (planarCylinderNormal γ q) := cos_incidenceAngle hν ha
  have hsq : inner ℝ a (planarCylinderTau γ (q 0)) ^ 2 = Real.sin θ₀ ^ 2 := by
    have hsum := planarCylinder_norm_sq_eq hunit a
    rw [hae, ha] at hsum; rw [sin_sq_incidenceAngle hν ha]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hsin | hsin
  · exact ⟨θ₀, by rw [← hsin, hcos, ← planarCylinder_flatIncident_decomp hunit hae]⟩
  · exact ⟨-θ₀, by
      rw [Real.sin_neg, Real.cos_neg, ← hsin, hcos, ← planarCylinder_flatIncident_decomp hunit hae]⟩

/-- Characteristic quadratic and root factorization
$k^2 + 2(k_\gamma \cos\theta + (\cos\theta)^{-1} k_\gamma \sin^2\theta) k =
(k - 0)(k - (-2 k_\gamma / \langle \mathbf{a}, \boldsymbol\nu(q) \rangle))$ with
$\theta = \mathrm{incidenceAngle}(\boldsymbol\nu(q), \mathbf{a})$ for a flat incident front
orthogonal to the cylinder rulings at a non-grazing unit-speed $C^2$ point. -/
theorem planarCylinder_flatCausticQuadratic {γ : ℝ → ℝ²} {q : ℝ²} {a : ℝ³}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1)
    (ha : ‖a‖ = 1) (hae : inner ℝ a (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0)
    (han : inner ℝ a (planarCylinderNormal γ q) ≠ 0) (k : ℝ) :
    let θ := incidenceAngle (planarCylinderNormal γ q) a
    let k_γ := EuclideanGeometry.planarSignedCurvature γ (q 0)
    flatCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) a q k =
        k ^ 2 + 2 * (k_γ * Real.cos θ + (Real.cos θ)⁻¹ * k_γ * Real.sin θ ^ 2) * k ∧
      flatCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) a q k =
        (k - 0) * (k - (-2 * k_γ / inner ℝ a (planarCylinderNormal γ q))) := by
  intro θ k_γ
  have hreg := isRegularFrontalAt_planarCylinder hγ hunit
  obtain ⟨hK, hH⟩ := planarCylinder_curvatures hγ hunit
  have hcos : Real.cos θ = inner ℝ a (planarCylinderNormal γ q) :=
    cos_incidenceAngle hreg.norm_normal ha
  have hcos_ne : Real.cos θ ≠ 0 := hcos.symm ▸ han
  have hsin_sq : inner ℝ a (planarCylinderTau γ (q 0)) ^ 2 = Real.sin θ ^ 2 := by
    have hsum := planarCylinder_norm_sq_eq hunit.self_of_nhds a
    rw [hae, ha] at hsum; rw [sin_sq_incidenceAngle hreg.norm_normal ha]; linarith
  have hproj : tangentialProj (planarCylinderNormal γ q) a =
      fderiv ℝ (planarCylinderSurf γ) q (toLp 2 ![inner ℝ a (planarCylinderTau γ (q 0)), 0]) := by
    have hp0 : paramTangent (planarCylinderSurf γ) q 0 = planarCylinderTau γ (q 0) := by
      rw [← partialU_eq_paramTangent,
        partialU_planarCylinderSurf (hγ.differentiableAt (by norm_num)), planarCylinderTau_def,
        EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one hunit.self_of_nhds]
    rw [tangentialProj_def, fderiv_apply_fin_two, hp0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul,
      add_zero]
    exact sub_eq_of_eq_add (planarCylinder_flatIncident_decomp hunit.self_of_nhds hae)
  have hII : ambientSecondFundForm (planarCylinderSurf γ) (planarCylinderNormal γ) q
      (tangentialProj (planarCylinderNormal γ q) a) = k_γ * Real.sin θ ^ 2 := by
    rw [hproj, ambientSecondFundForm_fderiv hreg.injective_fderiv,
      planarCylinder_orientedSecondFundForm hγ hunit]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination k_γ * hsin_sq
  have hexp : flatCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) a q k =
      k ^ 2 + 2 * (k_γ * Real.cos θ + (Real.cos θ)⁻¹ * k_γ * Real.sin θ ^ 2) * k := by
    rw [flatCausticQuadratic_eq_ambientSecondFundForm (planarCylinderSurf γ) hreg.norm_normal
      ha han k, hH, hK, hII, ← hcos]; field_simp [hcos_ne]; ring
  refine ⟨hexp, hexp.trans ?_⟩
  rw [← hcos]; field_simp [hcos_ne]; linear_combination 2 * k_γ * k * Real.cos_sq_add_sin_sq θ

/-- Characteristic quadratic and root factorization for any angle `θ : ℝ` decomposing
$\mathbf{a} = \sin\theta\,\boldsymbol\tau(q_0) + \cos\theta\,\boldsymbol\nu(q)$ with non-grazing
incidence $\langle \mathbf{a}, \boldsymbol\nu(q) \rangle \neq 0$. -/
theorem planarCylinder_flatCausticQuadratic_of_angle {γ : ℝ → ℝ²} {q : ℝ²} {a : ℝ³} {θ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1)
    (ha_decomp : a = Real.sin θ • planarCylinderTau γ (q 0) +
      Real.cos θ • planarCylinderNormal γ q)
    (han : inner ℝ a (planarCylinderNormal γ q) ≠ 0) (k : ℝ) :
    let k_γ := EuclideanGeometry.planarSignedCurvature γ (q 0)
    flatCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) a q k =
        k ^ 2 + 2 * (k_γ * Real.cos θ + (Real.cos θ)⁻¹ * k_γ * Real.sin θ ^ 2) * k ∧
      flatCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) a q k =
        (k - 0) * (k - (-2 * k_γ / inner ℝ a (planarCylinderNormal γ q))) := by
  intro k_γ
  have hν : ‖planarCylinderNormal γ q‖ = 1 :=
    (planarCylinder_orthonormalFrame hunit.self_of_nhds).2.2.1
  obtain ⟨ha_τ, ha_ν, hae⟩ := planarCylinder_inner_of_angle hunit.self_of_nhds ha_decomp
  have ha_norm : ‖a‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← planarCylinder_norm_sq_eq hunit.self_of_nhds a, ha_τ, ha_ν, hae]
    linear_combination Real.sin_sq_add_cos_sq θ
  obtain ⟨hq1, hq2⟩ := planarCylinder_flatCausticQuadratic hγ hunit ha_norm hae han k
  dsimp only at hq1 hq2
  rw [cos_incidenceAngle hν ha_norm, sin_sq_incidenceAngle hν ha_norm, ha_ν, ← Real.sin_sq] at hq1
  exact ⟨hq1, hq2⟩

/-- Equivalence of the trigonometric and inner-product parameterizations of the flat-front cylinder
caustic whenever $\mathbf{a} = \sin\theta\,\boldsymbol\tau(q_0) + \cos\theta\,\boldsymbol\nu(q)$ at
a unit-speed point `q 0`. -/
theorem planarCylinderFlatCaustic_eq_of_angle {γ : ℝ → ℝ²} {q : ℝ²} {a : ℝ³} {θ : ℝ}
    (hunit : ‖deriv γ (q 0)‖ = 1)
    (ha_decomp : a = Real.sin θ • planarCylinderTau γ (q 0) +
      Real.cos θ • planarCylinderNormal γ q) :
    planarCylinderSurf γ q -
        (Real.cos θ / (2 * EuclideanGeometry.planarSignedCurvature γ (q 0))) •
          (Real.sin θ • planarCylinderTau γ (q 0) - Real.cos θ • planarCylinderNormal γ q) =
      planarCylinderFlatCaustic γ a q := by
  obtain ⟨ha_τ, ha_ν, _⟩ := planarCylinder_inner_of_angle hunit ha_decomp
  rw [planarCylinderFlatCaustic_def]; dsimp only; rw [ha_τ, ha_ν]; module

/-- Pointwise reflected focal set `{planarCylinderFlatCaustic γ a q}` for a flat incident wave front
with unit direction `a` orthogonal to the vertical rulings reflected by a $C^2$ unit-speed planar
cylinder at a point of non-grazing incidence and nonvanishing planar curvature. -/
theorem planarCylinder_frontalFocalSet_flatReflectedFront {γ : ℝ → ℝ²} {q : ℝ²} {a : ℝ³}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1)
    (ha : ‖a‖ = 1) (hae : inner ℝ a (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0)
    (han : inner ℝ a (planarCylinderNormal γ q) ≠ 0)
    (hk : EuclideanGeometry.planarSignedCurvature γ (q 0) ≠ 0) (L : ℝ) :
    frontalFocalSet (flatReflectedFront (planarCylinderSurf γ) (planarCylinderNormal γ) a L)
        (flatReflectedDir (planarCylinderNormal γ) a) q =
      {planarCylinderFlatCaustic γ a q} := by
  let k_γ := EuclideanGeometry.planarSignedCurvature γ (q 0)
  have hreg := isRegularFrontalAt_planarCylinder hγ hunit
  have hk₂ : -2 * k_γ / inner ℝ a (planarCylinderNormal γ q) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hk) han
  have hfac : ∀ k : ℝ,
      flatCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) a q k =
        (k - 0) * (k - (-2 * k_γ / inner ℝ a (planarCylinderNormal γ q))) :=
    fun k ↦ (planarCylinder_flatCausticQuadratic hγ hunit ha hae han k).2
  rw [IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_zero_left hreg ha han rfl hk₂
    hfac L]
  congr 1
  have hb : flatReflectedDir (planarCylinderNormal γ) a q =
      inner ℝ a (planarCylinderTau γ (q 0)) • planarCylinderTau γ (q 0) -
        inner ℝ a (planarCylinderNormal γ q) • planarCylinderNormal γ q := by
    rw [flatReflectedDir_apply, reflectedRayVec_def]
    conv_lhs => arg 1; rw [planarCylinder_flatIncident_decomp hunit.self_of_nhds hae]
    module
  have hinv : (-2 * k_γ / inner ℝ a (planarCylinderNormal γ q))⁻¹ =
      -(inner ℝ a (planarCylinderNormal γ q) / (2 * k_γ)) := by field_simp [hk, han]
  rw [hb, hinv, planarCylinderFlatCaustic_def]; dsimp only [k_γ]; module
end PlanarCylinderFlatFront

/-! ### 3. Spherical incident wave front on a planar cylinder -/
section PlanarCylinderSphericalFront

/-- Horizontal cross-section caustic point
$\boldsymbol\xi^*(q) = \mathbf{r}(q) +
\frac{\langle \mathbf{r}(q), \boldsymbol\nu(q) \rangle}{\langle \mathbf{r}(q), \boldsymbol\nu(q)
\rangle + 2 \|\mathbf{r}(q)\|^2 k(q_0)}
(-\langle \mathbf{r}(q), \boldsymbol\tau(q_0) \rangle \boldsymbol\tau(q_0) +
\langle \mathbf{r}(q), \boldsymbol\nu(q) \rangle \boldsymbol\nu(q))$ of a spherical incident front
from the origin reflected by `(planarCylinderSurf γ, planarCylinderNormal γ)`. -/
def planarCylinderSphericalCrossCaustic (γ : ℝ → ℝ²) (q : ℝ²) : ℝ³ :=
  let r := planarCylinderSurf γ q
  let k := EuclideanGeometry.planarSignedCurvature γ (q 0)
  let τ := planarCylinderTau γ (q 0)
  let ν := planarCylinderNormal γ q
  r + (inner ℝ r ν / (inner ℝ r ν + 2 * ‖r‖ ^ 2 * k)) • (-inner ℝ r τ • τ + inner ℝ r ν • ν)
/-- Definitional unfolding of `WaveFront.planarCylinderSphericalCrossCaustic`. -/
theorem planarCylinderSphericalCrossCaustic_def (γ : ℝ → ℝ²) (q : ℝ²) :
    planarCylinderSphericalCrossCaustic γ q =
      let r := planarCylinderSurf γ q; let k := EuclideanGeometry.planarSignedCurvature γ (q 0)
      let τ := planarCylinderTau γ (q 0); let ν := planarCylinderNormal γ q
      r + (inner ℝ r ν / (inner ℝ r ν + 2 * ‖r‖ ^ 2 * k)) •
        (-inner ℝ r τ • τ + inner ℝ r ν • ν) := rfl

/-- Spherical-frame angle decomposition: at any unit-speed cylinder point `q` away from the origin
under non-grazing spherical incidence, there exist real angles `(θ, α)` with `Real.cos θ ≠ 0` such
that $\mathbf{a}(q) = \sin\theta \cos\alpha\,\boldsymbol\tau(q_0) +
\sin\theta \sin\alpha\,\mathbf{e}_3 + \cos\theta\,\boldsymbol\nu(q)$. -/
theorem planarCylinder_exists_sphericalIncident_angles {γ : ℝ → ℝ²} {q : ℝ²}
    (hunit : ‖deriv γ (q 0)‖ = 1) (hrq : planarCylinderSurf γ q ≠ 0)
    (han : inner ℝ (sphericalIncidentDir (planarCylinderSurf γ) q) (planarCylinderNormal γ q) ≠ 0) :
    ∃ θ α : ℝ, Real.cos θ ≠ 0 ∧
      sphericalIncidentDir (planarCylinderSurf γ) q =
        (Real.sin θ * Real.cos α) • planarCylinderTau γ (q 0) +
          (Real.sin θ * Real.sin α) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          Real.cos θ • planarCylinderNormal γ q := by
  let a := sphericalIncidentDir (planarCylinderSurf γ) q
  let τ := planarCylinderTau γ (q 0); let e₃ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let ν := planarCylinderNormal γ q
  have ha_norm : ‖a‖ = 1 := norm_sphericalIncidentDir hrq
  have hν_norm : ‖ν‖ = 1 := (planarCylinder_orthonormalFrame hunit).2.2.1
  let θ := incidenceAngle ν a
  have hcosθ : Real.cos θ = inner ℝ a ν := cos_incidenceAngle hν_norm ha_norm
  have hcos_ne : Real.cos θ ≠ 0 := hcosθ.symm ▸ han
  have hsin_sq : inner ℝ a τ ^ 2 + inner ℝ a e₃ ^ 2 = Real.sin θ ^ 2 := by
    have hsum := planarCylinder_norm_sq_eq hunit a
    rw [ha_norm] at hsum; rw [sin_sq_incidenceAngle hν_norm ha_norm]; linarith
  by_cases hs0 : Real.sin θ = 0
  · rw [hs0, zero_pow two_ne_zero] at hsin_sq
    have hτ0 : inner ℝ a τ = 0 := by nlinarith
    have he0 : inner ℝ a e₃ = 0 := by nlinarith
    refine ⟨θ, 0, hcos_ne, ?_⟩; change a = _
    conv_lhs => rw [planarCylinder_ambient_decomp hunit a]
    simp [τ, e₃, ν, hτ0, he0, hs0, hcosθ]
  · let x := inner ℝ a τ / Real.sin θ; let y := inner ℝ a e₃ / Real.sin θ
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      dsimp only [x, y]; rw [div_pow, div_pow, ← add_div, hsin_sq, div_self (pow_ne_zero 2 hs0)]
    have hx_le : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
    let α₀ := Real.arccos x
    have hcosα : Real.cos α₀ = x := Real.cos_arccos hx_le.1 hx_le.2
    have hsinα_sq : y ^ 2 = Real.sin α₀ ^ 2 := by rw [Real.sin_sq, hcosα]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsinα_sq with hy | hy
    · refine ⟨θ, α₀, hcos_ne, ?_⟩
      have hx' : Real.sin θ * Real.cos α₀ = inner ℝ a τ := hcosα ▸ mul_div_cancel₀ _ hs0
      have hy' : Real.sin θ * Real.sin α₀ = inner ℝ a e₃ := hy ▸ mul_div_cancel₀ _ hs0
      change a = _; conv_lhs => rw [planarCylinder_ambient_decomp hunit a]
      rw [hx', hy', hcosθ]
    · refine ⟨θ, -α₀, hcos_ne, ?_⟩
      have hx' : Real.sin θ * Real.cos (-α₀) = inner ℝ a τ := by
        rw [Real.cos_neg, hcosα]; exact mul_div_cancel₀ _ hs0
      have hy' : Real.sin θ * Real.sin (-α₀) = inner ℝ a e₃ := by
        rw [Real.sin_neg, ← hy]; exact mul_div_cancel₀ _ hs0
      change a = _; conv_lhs => rw [planarCylinder_ambient_decomp hunit a]
      rw [hx', hy', hcosθ]

/-- Shifted characteristic quadratic and root factorization
$(k + r^{-1})^2 + 2(k_\gamma \cos\theta + (\cos\theta)^{-1} k_\gamma \sin^2\theta \cos^2\alpha)
(k + r^{-1}) = (k - (-r^{-1}))(k - (-r^{-1} - (2 k_\gamma / \cos\theta)(\cos^2\theta +
\sin^2\theta \cos^2\alpha)))$ for any spherical-frame decomposition angles `(θ, α)` with
`Real.cos θ ≠ 0` on a $C^2$ unit-speed planar cylinder away from the origin. -/
theorem planarCylinder_sphericalCausticQuadratic_of_angles {γ : ℝ → ℝ²} {q : ℝ²} {θ α : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1)
    (hrq : planarCylinderSurf γ q ≠ 0) (hcos : Real.cos θ ≠ 0)
    (ha_decomp : sphericalIncidentDir (planarCylinderSurf γ) q =
      (Real.sin θ * Real.cos α) • planarCylinderTau γ (q 0) +
        (Real.sin θ * Real.sin α) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        Real.cos θ • planarCylinderNormal γ q)
    (k : ℝ) :
    let r_norm := ‖planarCylinderSurf γ q‖
    let k_γ := EuclideanGeometry.planarSignedCurvature γ (q 0)
    sphericalCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) q k =
        (k + r_norm⁻¹) ^ 2 +
          2 * (k_γ * Real.cos θ + (Real.cos θ)⁻¹ * k_γ * Real.sin θ ^ 2 * Real.cos α ^ 2) *
            (k + r_norm⁻¹) ∧
      sphericalCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) q k =
        (k - (-r_norm⁻¹)) *
          (k - (-r_norm⁻¹ -
            (2 * k_γ / Real.cos θ) * (Real.cos θ ^ 2 + Real.sin θ ^ 2 * Real.cos α ^ 2))) := by
  intro r_norm k_γ
  let a := sphericalIncidentDir (planarCylinderSurf γ) q
  have hreg := isRegularFrontalAt_planarCylinder hγ hunit
  obtain ⟨hK, hH⟩ := planarCylinder_curvatures hγ hunit
  obtain ⟨_, _, hν, _, hτν, heν⟩ := planarCylinder_orthonormalFrame (q := q) hunit.self_of_nhds
  have ha_ν : inner ℝ a (planarCylinderNormal γ q) = Real.cos θ := by
    change inner ℝ (sphericalIncidentDir (planarCylinderSurf γ) q) (planarCylinderNormal γ q) = _
    rw [ha_decomp, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hτν, heν, real_inner_self_eq_norm_sq, hν]; ring
  have han : inner ℝ a (planarCylinderNormal γ q) ≠ 0 := ha_ν ▸ hcos
  have hproj : tangentialProj (planarCylinderNormal γ q) a =
      fderiv ℝ (planarCylinderSurf γ) q
        (toLp 2 ![Real.sin θ * Real.cos α, Real.sin θ * Real.sin α]) := by
    have hp0 : paramTangent (planarCylinderSurf γ) q 0 = planarCylinderTau γ (q 0) := by
      rw [← partialU_eq_paramTangent,
        partialU_planarCylinderSurf (hγ.differentiableAt (by norm_num)), planarCylinderTau_def,
        EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one hunit.self_of_nhds]
    have hp1 : paramTangent (planarCylinderSurf γ) q 1 =
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      rw [← partialV_eq_paramTangent,
        partialV_planarCylinderSurf (hγ.differentiableAt (by norm_num))]
    rw [tangentialProj_def, ha_ν, fderiv_apply_fin_two, hp0, hp1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact sub_eq_of_eq_add ha_decomp
  have hII : ambientSecondFundForm (planarCylinderSurf γ) (planarCylinderNormal γ) q
      (tangentialProj (planarCylinderNormal γ q) a) =
      k_γ * Real.sin θ ^ 2 * Real.cos α ^ 2 := by
    rw [hproj, ambientSecondFundForm_fderiv hreg.injective_fderiv,
      planarCylinder_orientedSecondFundForm hγ hunit]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hexp : sphericalCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) q k =
      (k + r_norm⁻¹) ^ 2 +
        2 * (k_γ * Real.cos θ + (Real.cos θ)⁻¹ * k_γ * Real.sin θ ^ 2 * Real.cos α ^ 2) *
          (k + r_norm⁻¹) := by
    rw [sphericalCausticQuadratic_eq_flatCausticQuadratic,
      flatCausticQuadratic_eq_ambientSecondFundForm (planarCylinderSurf γ) hreg.norm_normal
        (norm_sphericalIncidentDir hrq) han (k + r_norm⁻¹), hH, hK, hII, ha_ν]
    field_simp [hcos]; ring
  refine ⟨hexp, hexp.trans ?_⟩; field_simp [hcos]; ring

/-- Horizontal cross-section ($\alpha = 0$) caustic identities: when
$\mathbf{a}(q) = \sin\theta\,\boldsymbol\tau(q_0) + \cos\theta\,\boldsymbol\nu(q)$ with
`Real.cos θ ≠ 0` and $\langle \mathbf{r}(q), \boldsymbol\nu(q) \rangle + 2 \|\mathbf{r}(q)\|^2
k(q_0) \neq 0$, the second virtual curvature root
$k_2^* = -\|\mathbf{r}(q)\|^{-1} - 2 k(q_0) / \cos\theta$ is nonzero, and the corresponding focal
point $\mathbf{r}(q) + (k_2^*)^{-1}\mathbf{b}(q)$ equals both the trigonometric expression
$\mathbf{r}(q) - \frac{\cos\theta}{\cos\theta / \|\mathbf{r}(q)\| + 2 k(q_0)}
(\sin\theta\,\boldsymbol\tau(q_0) - \cos\theta\,\boldsymbol\nu(q))$ and
`planarCylinderSphericalCrossCaustic γ q`. -/
theorem planarCylinder_sphericalCrossCaustic_eq {γ : ℝ → ℝ²} {q : ℝ²} {θ : ℝ}
    (hunit : ‖deriv γ (q 0)‖ = 1) (hrq : planarCylinderSurf γ q ≠ 0)
    (ha_decomp : sphericalIncidentDir (planarCylinderSurf γ) q =
      Real.sin θ • planarCylinderTau γ (q 0) + Real.cos θ • planarCylinderNormal γ q)
    (hcos : Real.cos θ ≠ 0)
    (hden : inner ℝ (planarCylinderSurf γ q) (planarCylinderNormal γ q) +
      2 * ‖planarCylinderSurf γ q‖ ^ 2 * EuclideanGeometry.planarSignedCurvature γ (q 0) ≠ 0) :
    let r := planarCylinderSurf γ q; let k_γ := EuclideanGeometry.planarSignedCurvature γ (q 0)
    let τ := planarCylinderTau γ (q 0); let ν := planarCylinderNormal γ q
    let k₂ := -‖r‖⁻¹ - 2 * k_γ / Real.cos θ
    k₂ ≠ 0 ∧
      r + k₂⁻¹ • sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ) q =
        r - (Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) • (Real.sin θ • τ - Real.cos θ • ν) ∧
      r - (Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) • (Real.sin θ • τ - Real.cos θ • ν) =
        planarCylinderSphericalCrossCaustic γ q := by
  intro r k_γ τ ν k₂
  have hR_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hrq
  obtain ⟨ha_τ, ha_ν, _⟩ := planarCylinder_inner_of_angle hunit ha_decomp
  have hr_eq : r = ‖r‖ • sphericalIncidentDir (planarCylinderSurf γ) q := by
    rw [sphericalIncidentDir_apply, smul_smul, mul_inv_cancel₀ hR_ne, one_smul]
  have hr_τ : inner ℝ r τ = ‖r‖ * Real.sin θ := by
    conv_lhs => rw [hr_eq]; rw [real_inner_smul_left, ha_τ]
  have hr_ν : inner ℝ r ν = ‖r‖ * Real.cos θ := by
    conv_lhs => rw [hr_eq]; rw [real_inner_smul_left, ha_ν]
  have hden_eq : inner ℝ r ν + 2 * ‖r‖ ^ 2 * k_γ =
      ‖r‖ ^ 2 * (Real.cos θ / ‖r‖ + 2 * k_γ) := by rw [hr_ν]; field_simp [hR_ne]
  have htrig_den : Real.cos θ / ‖r‖ + 2 * k_γ ≠ 0 := right_ne_zero_of_mul (hden_eq ▸ hden)
  have hk₂_eq : k₂ = -(Real.cos θ / ‖r‖ + 2 * k_γ) / Real.cos θ := by
    dsimp only [k₂]; field_simp [hR_ne, hcos]; ring
  have hk₂_ne : k₂ ≠ 0 := hk₂_eq ▸ div_ne_zero (neg_ne_zero.mpr htrig_den) hcos
  have hk₂_inv : k₂⁻¹ = -(Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) := by
    rw [hk₂_eq]; field_simp [htrig_den, hcos]
  have hb_eq : sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ) q =
      Real.sin θ • τ - Real.cos θ • ν := by
    rw [sphericalReflectedDir_apply, reflectedRayVec_def, ha_ν, ha_decomp]; module
  refine ⟨hk₂_ne, ?_, ?_⟩
  · rw [hk₂_inv, hb_eq, neg_smul, ← sub_eq_add_neg]
  · rw [planarCylinderSphericalCrossCaustic_def]; dsimp only
    change r - (Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) • (Real.sin θ • τ - Real.cos θ • ν) =
      r + (inner ℝ r ν / (inner ℝ r ν + 2 * ‖r‖ ^ 2 * k_γ)) • (-inner ℝ r τ • τ + inner ℝ r ν • ν)
    have hc1 : -(Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) * Real.sin θ =
        (inner ℝ r ν / (inner ℝ r ν + 2 * ‖r‖ ^ 2 * k_γ)) * (-inner ℝ r τ) := by
      rw [hden_eq, hr_ν, hr_τ]; field_simp [hR_ne, htrig_den]
    have hc2 : (Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) * Real.cos θ =
        (inner ℝ r ν / (inner ℝ r ν + 2 * ‖r‖ ^ 2 * k_γ)) * inner ℝ r ν := by
      rw [hden_eq, hr_ν]; field_simp [hR_ne, htrig_den]
    rw [sub_eq_add_neg, ← neg_smul, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul, show -( -(Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) *
        Real.cos θ) = (Real.cos θ / (Real.cos θ / ‖r‖ + 2 * k_γ)) * Real.cos θ by ring,
      hc1, hc2]

/-- Exact reflected spherical focal set on the horizontal cross-section `q 1 = 0`: at any $C^2$
unit-speed cylinder point `q` on `q 1 = 0` away from the origin with non-grazing incidence and
$\langle \mathbf{r}(q), \boldsymbol\nu(q) \rangle + 2 \|\mathbf{r}(q)\|^2 k(q_0) \neq 0$, the focal
set of `sphericalReflectedFront` at `q` consists of the mirror-image point
$\mathbf{r}(q) - \|\mathbf{r}(q)\|\,\mathbf{b}(q)$ and `planarCylinderSphericalCrossCaustic γ q`
for every path parameter `L`. -/
theorem planarCylinder_frontalFocalSet_sphericalReflectedFront_crossSection {γ : ℝ → ℝ²} {q : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (q 0)) (hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1)
    (hq1 : q 1 = 0) (hrq : planarCylinderSurf γ q ≠ 0)
    (han : inner ℝ (sphericalIncidentDir (planarCylinderSurf γ) q) (planarCylinderNormal γ q) ≠ 0)
    (hden : inner ℝ (planarCylinderSurf γ q) (planarCylinderNormal γ q) +
      2 * ‖planarCylinderSurf γ q‖ ^ 2 * EuclideanGeometry.planarSignedCurvature γ (q 0) ≠ 0)
    (L : ℝ) :
    frontalFocalSet (sphericalReflectedFront (planarCylinderSurf γ) (planarCylinderNormal γ) L)
        (sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ)) q =
      {planarCylinderSurf γ q -
        ‖planarCylinderSurf γ q‖ •
          sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ) q,
        planarCylinderSphericalCrossCaustic γ q} := by
  let r := planarCylinderSurf γ q; let k_γ := EuclideanGeometry.planarSignedCurvature γ (q 0)
  have hreg := isRegularFrontalAt_planarCylinder hγ hunit
  have ha1 : ‖sphericalIncidentDir (planarCylinderSurf γ) q‖ = 1 := norm_sphericalIncidentDir hrq
  have hae : inner ℝ (sphericalIncidentDir (planarCylinderSurf γ) q)
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    rw [sphericalIncidentDir_apply, planarCylinderSurf_apply, hq1, zero_smul, add_zero,
      real_inner_smul_left, inner_embedXY_single_two, mul_zero]
  obtain ⟨θ, ha_θ⟩ := planarCylinder_exists_flatIncident_angle hunit.self_of_nhds ha1 hae
  have hcos : Real.cos θ ≠ 0 := (planarCylinder_inner_of_angle hunit.self_of_nhds ha_θ).2.1 ▸ han
  have ha_angles : sphericalIncidentDir (planarCylinderSurf γ) q =
      (Real.sin θ * Real.cos 0) • planarCylinderTau γ (q 0) +
        (Real.sin θ * Real.sin 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        Real.cos θ • planarCylinderNormal γ q := by simpa using ha_θ
  have hfac : ∀ k : ℝ,
      sphericalCausticQuadratic (planarCylinderSurf γ) (planarCylinderNormal γ) q k =
        (k - (-‖r‖⁻¹)) * (k - (-‖r‖⁻¹ - 2 * k_γ / Real.cos θ)) := fun k ↦ by
    have hq_fac := (planarCylinder_sphericalCausticQuadratic_of_angles hγ hunit hrq hcos
      ha_angles k).2
    dsimp only at hq_fac
    rw [Real.cos_zero, one_pow, mul_one, Real.cos_sq_add_sin_sq, mul_one] at hq_fac
    exact hq_fac
  have hk₁ : -‖r‖⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hrq))
  obtain ⟨hk₂, heq1, heq2⟩ :=
    planarCylinder_sphericalCrossCaustic_eq hunit.self_of_nhds hrq ha_θ hcos hden
  rw [IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor_ne_zero hreg hrq han
    hk₁ hk₂ hfac L]
  have hpt1 : r + (-‖r‖⁻¹)⁻¹ •
      sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ) q =
      r - ‖r‖ • sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ) q := by
    rw [inv_neg, inv_inv, neg_smul, ← sub_eq_add_neg]
  rw [hpt1, heq1.trans heq2]

/-! ### 4. Concrete intended-domain non-vacuity witness -/
private def planarCylinderShiftedCircle (s : ℝ) : ℝ² := toLp 2 ![2 + Real.cos s, Real.sin s]
private lemma contDiff_planarCylinderShiftedCircle :
    ContDiff ℝ ∞ planarCylinderShiftedCircle := by
  rw [show planarCylinderShiftedCircle = fun s : ℝ ↦
      (2 + Real.cos s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
    funext s; ext i; fin_cases i <;> simp [planarCylinderShiftedCircle]]
  exact (((contDiff_const.add Real.contDiff_cos).smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const))
private lemma deriv_planarCylinderShiftedCircle (s : ℝ) :
    deriv planarCylinderShiftedCircle s = toLp 2 ![-Real.sin s, Real.cos s] := by
  have hd : HasDerivAt planarCylinderShiftedCircle
      ((-Real.sin s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.cos s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) s := by
    rw [show planarCylinderShiftedCircle = fun u : ℝ ↦
        (2 + Real.cos u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by
      funext u; ext i; fin_cases i <;> simp [planarCylinderShiftedCircle]]
    exact (((Real.hasDerivAt_cos s).const_add 2).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      ((Real.hasDerivAt_sin s).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [hd.deriv]; ext i; fin_cases i <;> simp
private lemma norm_deriv_planarCylinderShiftedCircle (s : ℝ) :
    ‖deriv planarCylinderShiftedCircle s‖ = 1 := by
  rw [deriv_planarCylinderShiftedCircle]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination Real.sin_sq_add_cos_sq s
private lemma planarSignedCurvature_planarCylinderShiftedCircle (s : ℝ) :
    EuclideanGeometry.planarSignedCurvature planarCylinderShiftedCircle s = 1 := by
  have hshift : planarCylinderShiftedCircle =
      fun u ↦ toLp 2 ![2, 0] +
        EuclideanGeometry.planarRot 0 (toLp 2 ![(1 : ℝ) * Real.cos u, (1 : ℝ) * Real.sin u]) := by
    funext u; ext i; fin_cases i <;> simp [planarCylinderShiftedCircle]
  rw [hshift, EuclideanGeometry.planarSignedCurvature_const_add_planarRot,
    EuclideanGeometry.planarSignedCurvature_circle zero_lt_one, inv_one]

/-- Concrete intended-domain non-vacuity witness on the vertical circular cylinder over the shifted
unit circle $\gamma(s) = (2 + \cos s, \sin s)$ at `q = 0`: every regularity, unit-speed,
non-grazing, and non-degeneracy hypothesis holds simultaneously for both the flat incident front
along `a = (1, 0, 0)` (yielding focal set `{(5 / 2, 0, 0)}`) and the spherical incident front on
the horizontal cross-section (yielding focal set `{(6, 0, 0), (12 / 5, 0, 0)}`). -/
theorem planarCylinder_shiftedCircle_witness (L : ℝ) :
    let γ : ℝ → ℝ² := fun s ↦ toLp 2 ![2 + Real.cos s, Real.sin s]
    let a : ℝ³ := toLp 2 ![1, 0, 0]
    let q : ℝ² := 0
    ContDiffAt ℝ 2 γ (q 0) ∧
      (∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1) ∧
      EuclideanGeometry.planarSignedCurvature γ (q 0) = 1 ∧
      ‖a‖ = 1 ∧
      inner ℝ a (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 ∧
      inner ℝ a (planarCylinderNormal γ q) < 0 ∧
      planarCylinderSurf γ q ≠ 0 ∧
      inner ℝ (sphericalIncidentDir (planarCylinderSurf γ) q) (planarCylinderNormal γ q) < 0 ∧
      inner ℝ (planarCylinderSurf γ q) (planarCylinderNormal γ q) +
        2 * ‖planarCylinderSurf γ q‖ ^ 2 * EuclideanGeometry.planarSignedCurvature γ (q 0) ≠ 0 ∧
      frontalFocalSet (flatReflectedFront (planarCylinderSurf γ) (planarCylinderNormal γ) a L)
          (flatReflectedDir (planarCylinderNormal γ) a) q =
        {toLp 2 ![5 / 2, 0, 0]} ∧
      frontalFocalSet (sphericalReflectedFront (planarCylinderSurf γ) (planarCylinderNormal γ) L)
          (sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ)) q =
        {toLp 2 ![6, 0, 0], toLp 2 ![12 / 5, 0, 0]} := by
  intro γ a q
  have hγ_eq : γ = planarCylinderShiftedCircle := rfl
  have hq0 : q 0 = 0 := rfl
  have hq1 : q 1 = 0 := rfl
  have hγ2 : ContDiffAt ℝ 2 γ (q 0) :=
    hγ_eq ▸ contDiff_planarCylinderShiftedCircle.contDiffAt.of_le (by simp)
  have hunit : ∀ᶠ s in 𝓝 (q 0), ‖deriv γ s‖ = 1 :=
    Eventually.of_forall fun s ↦ by rw [hγ_eq, norm_deriv_planarCylinderShiftedCircle]
  have hk : EuclideanGeometry.planarSignedCurvature γ (q 0) = 1 := by
    rw [hγ_eq, planarSignedCurvature_planarCylinderShiftedCircle]
  have hr_val : planarCylinderSurf γ q = toLp 2 ![3, 0, 0] := by
    ext m; fin_cases m <;> simp [planarCylinderSurf_apply, γ, q]; norm_num
  have hr_norm : ‖planarCylinderSurf γ q‖ = 3 := by
    rw [hr_val]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hr_ne : planarCylinderSurf γ q ≠ 0 := norm_ne_zero_iff.mp (by rw [hr_norm]; norm_num)
  have hτ_val : planarCylinderTau γ (q 0) = toLp 2 ![0, 1, 0] := by
    rw [planarCylinderTau_def,
      EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one hunit.self_of_nhds,
      hγ_eq, hq0, deriv_planarCylinderShiftedCircle]; ext m; fin_cases m <;> simp
  have hν_val : planarCylinderNormal γ q = toLp 2 ![-1, 0, 0] := by
    rw [planarCylinderNormal_apply, EuclideanGeometry.planarUnitNormal_def,
      EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one hunit.self_of_nhds,
      hγ_eq, hq0, deriv_planarCylinderShiftedCircle]; ext m; fin_cases m <;> simp
  have ha_norm : ‖a‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [a, Fin.sum_univ_three]
  have hae : inner ℝ a (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    simp [a, EuclideanSpace.inner_single_right]
  have han_val : inner ℝ a (planarCylinderNormal γ q) = -1 := by
    rw [hν_val, EuclideanSpace.inner_eq_star_dotProduct]; simp [a, dotProduct, Fin.sum_univ_three]
  have hsa_val : sphericalIncidentDir (planarCylinderSurf γ) q = a := by
    rw [sphericalIncidentDir_apply, hr_norm, hr_val]; ext m; fin_cases m <;> simp [a]
  have hsan_val : inner ℝ (sphericalIncidentDir (planarCylinderSurf γ) q)
      (planarCylinderNormal γ q) = -1 := by rw [hsa_val, han_val]
  have hrν_val : inner ℝ (planarCylinderSurf γ q) (planarCylinderNormal γ q) = -3 := by
    rw [hr_val, hν_val, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
  have hrτ_val : inner ℝ (planarCylinderSurf γ q) (planarCylinderTau γ (q 0)) = 0 := by
    rw [hr_val, hτ_val, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
  have haτ_val : inner ℝ a (planarCylinderTau γ (q 0)) = 0 := by
    rw [hτ_val, EuclideanSpace.inner_eq_star_dotProduct]; simp [a, dotProduct, Fin.sum_univ_three]
  have hden : inner ℝ (planarCylinderSurf γ q) (planarCylinderNormal γ q) +
      2 * ‖planarCylinderSurf γ q‖ ^ 2 * EuclideanGeometry.planarSignedCurvature γ (q 0) ≠ 0 := by
    rw [hrν_val, hr_norm, hk]; norm_num
  have hflat := planarCylinder_frontalFocalSet_flatReflectedFront hγ2 hunit ha_norm hae
    (by linarith) (by linarith) L
  have hflat_pt : planarCylinderFlatCaustic γ a q = toLp 2 ![5 / 2, 0, 0] := by
    rw [planarCylinderFlatCaustic_def]; dsimp only
    rw [han_val, haτ_val, hk, hr_val, hτ_val, hν_val]; ext m; fin_cases m <;> simp; norm_num
  have hsph := planarCylinder_frontalFocalSet_sphericalReflectedFront_crossSection hγ2 hunit hq1
    hr_ne (by linarith) hden L
  have hsb_val : sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ) q =
      toLp 2 ![-1, 0, 0] := by
    rw [sphericalReflectedDir_apply, reflectedRayVec_def, hsa_val, han_val, hν_val]
    ext m; fin_cases m <;> simp [a]; norm_num
  have hsph_pt1 : planarCylinderSurf γ q -
      ‖planarCylinderSurf γ q‖ •
        sphericalReflectedDir (planarCylinderSurf γ) (planarCylinderNormal γ) q =
      toLp 2 ![6, 0, 0] := by
    rw [hr_norm, hr_val, hsb_val]; ext m; fin_cases m <;> simp; norm_num
  have hsph_pt2 : planarCylinderSphericalCrossCaustic γ q = toLp 2 ![12 / 5, 0, 0] := by
    rw [planarCylinderSphericalCrossCaustic_def]; dsimp only
    rw [hrν_val, hrτ_val, hr_norm, hk, hr_val, hτ_val, hν_val]
    ext m; fin_cases m <;> simp; norm_num
  refine ⟨hγ2, hunit, hk, ha_norm, hae, by linarith, hr_ne, by linarith, hden, ?_, ?_⟩
  · rwa [hflat_pt] at hflat
  · rwa [hsph_pt1, hsph_pt2] at hsph
end PlanarCylinderSphericalFront
end
end Papers.arxiv_2501_15015

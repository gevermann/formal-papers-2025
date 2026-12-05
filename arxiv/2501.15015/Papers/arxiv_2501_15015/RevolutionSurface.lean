module

public import Papers.arxiv_2501_15015.FlatFront

/-!
# Reflected Caustics of Spheres and Surfaces of Revolution (`arXiv:2501.15015v1`, Section 1)

Explicit reflected wave front caustics (catacaustics) for inward-oriented unit spheres, the
illuminated unit hemisphere under vertical parallel rays, and general unit-speed surfaces of
revolution under axial parallel illumination, following Section 1 of Alexander Yampolsky and
Oleksandr Fursenko, *Caustics of wave fronts reflected by a surface* (`arXiv:2501.15015v1`).

## Main declarations

* **Inward-oriented unit sphere reflected caustics**:
  `Papers.arxiv_2501_15015.unitSphere_orientedSecondFundForm`,
  `Papers.arxiv_2501_15015.unitSphere_orientedShapeMatrix`,
  `Papers.arxiv_2501_15015.unitSphere_curvatures`,
  `Papers.arxiv_2501_15015.unitSphere_flatCausticQuadratic`,
  `Papers.arxiv_2501_15015.unitSphere_frontalFocalSet_flatReflectedFront`.
* **Unit hemisphere under vertical illumination**:
  `Papers.arxiv_2501_15015.unitHemisphereSurf`, `Papers.arxiv_2501_15015.unitHemisphereNormal`,
  `Papers.arxiv_2501_15015.hemisphereCaustic1`, `Papers.arxiv_2501_15015.hemisphereCaustic2`,
  `Papers.arxiv_2501_15015.unitNormal_unitHemisphere`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_unitHemisphere`,
  `Papers.arxiv_2501_15015.unitHemisphere_gaussCurvature`,
  `Papers.arxiv_2501_15015.cos_incidenceAngle_unitHemisphere`,
  `Papers.arxiv_2501_15015.frontalFocalSet_unitHemisphere_vertical`.
* **General surface of revolution under axial illumination**:
  `Papers.arxiv_2501_15015.revolutionSurf`, `Papers.arxiv_2501_15015.revolutionE1`,
  `Papers.arxiv_2501_15015.revolutionE2`, `Papers.arxiv_2501_15015.revolutionNormal`,
  `Papers.arxiv_2501_15015.revolutionK1`, `Papers.arxiv_2501_15015.revolutionK2`,
  `Papers.arxiv_2501_15015.revolutionCaustic1`, `Papers.arxiv_2501_15015.revolutionCaustic2`,
  `Papers.arxiv_2501_15015.unitNormal_revolutionSurf`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_revolutionSurf`,
  `Papers.arxiv_2501_15015.orientedShapeMatrix_revolutionSurf`,
  `Papers.arxiv_2501_15015.revolution_orientedMeanCurvature`,
  `Papers.arxiv_2501_15015.revolution_orientedGaussCurvature`,
  `Papers.arxiv_2501_15015.revolution_vertical_ray_decomp`,
  `Papers.arxiv_2501_15015.revolution_flatReflectedDir_vertical`,
  `Papers.arxiv_2501_15015.revolution_flatCausticQuadratic_vertical`,
  `Papers.arxiv_2501_15015.frontalFocalSet_revolutionSurf_vertical`,
  `Papers.arxiv_2501_15015.revolutionCaustic_cos_sin_eq_hemisphere`.

## Source correspondence

Section 1 of `CanacausticofSurface.tex` (`arXiv:2501.15015v1`,
lines 168--219):
* Example 1.3 (lines 168--176, general unit sphere of radius $1$):
  `Papers.arxiv_2501_15015.unitSphere_orientedSecondFundForm`,
  `Papers.arxiv_2501_15015.unitSphere_orientedShapeMatrix`,
  `Papers.arxiv_2501_15015.unitSphere_curvatures`,
  `Papers.arxiv_2501_15015.unitSphere_flatCausticQuadratic`, and
  `Papers.arxiv_2501_15015.unitSphere_frontalFocalSet_flatReflectedFront`.
* Example 1.3 (lines 177--185, explicit hemisphere $\mathbf{r} = \{\cos u \cos v, \cos u \sin v,
  \sin u\}$ on $u \in (0, \pi / 2)$ with $\mathbf{a} = \{0, 0, 1\}$):
  `Papers.arxiv_2501_15015.unitHemisphereSurf`, `Papers.arxiv_2501_15015.unitHemisphereNormal`,
  `Papers.arxiv_2501_15015.hemisphereCaustic1`, `Papers.arxiv_2501_15015.hemisphereCaustic2`,
  `Papers.arxiv_2501_15015.unitNormal_unitHemisphere`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_unitHemisphere`,
  `Papers.arxiv_2501_15015.unitHemisphere_gaussCurvature`,
  `Papers.arxiv_2501_15015.cos_incidenceAngle_unitHemisphere`, and
  `Papers.arxiv_2501_15015.frontalFocalSet_unitHemisphere_vertical`.
* Example 1.4 (lines 187--219, general unit-speed surface of revolution $\mathbf{r} = \{x(u)\cos v,
  x(u)\sin v, z(u)\}$ with $(x')^2 + (z')^2 = 1$ and $\mathbf{a} = \{0, 0, 1\}$):
  `Papers.arxiv_2501_15015.revolutionSurf`, `Papers.arxiv_2501_15015.revolutionE1`,
  `Papers.arxiv_2501_15015.revolutionE2`, `Papers.arxiv_2501_15015.revolutionNormal`,
  `Papers.arxiv_2501_15015.revolutionK1`, `Papers.arxiv_2501_15015.revolutionK2`,
  `Papers.arxiv_2501_15015.revolutionCaustic1`, `Papers.arxiv_2501_15015.revolutionCaustic2`,
  `Papers.arxiv_2501_15015.unitNormal_revolutionSurf`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_revolutionSurf`,
  `Papers.arxiv_2501_15015.orientedShapeMatrix_revolutionSurf`,
  `Papers.arxiv_2501_15015.revolution_orientedMeanCurvature`,
  `Papers.arxiv_2501_15015.revolution_orientedGaussCurvature`,
  `Papers.arxiv_2501_15015.revolution_vertical_ray_decomp`,
  `Papers.arxiv_2501_15015.revolution_flatReflectedDir_vertical`,
  `Papers.arxiv_2501_15015.revolution_flatCausticQuadratic_vertical`, and
  `Papers.arxiv_2501_15015.frontalFocalSet_revolutionSurf_vertical`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix ParametricSurface Set Topology WaveFront WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_15015

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private cylindrical-coordinate calculus helpers -/

section CylindricalCalculus

private def cylMap (f g : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![f (q 0) * Real.cos (q 1), f (q 0) * Real.sin (q 1), g (q 0)]

private lemma cylMap_eq_sum (f g : ℝ → ℝ) :
    cylMap f g = fun q : ℝ² ↦
      (f (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q) *
          Real.cos (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q)) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (f (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q) *
          Real.sin (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q)) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      g (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext q; ext k; fin_cases k <;> simp [cylMap]

private lemma contDiffAt_cylMap {f g : ℝ → ℝ} {q : ℝ²} {m : WithTop ℕ∞}
    (hf : ContDiffAt ℝ m f (q 0)) (hg : ContDiffAt ℝ m g (q 0)) :
    ContDiffAt ℝ m (cylMap f g) q := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf0 : ContDiffAt ℝ m (fun p : ℝ² ↦ f (P0 p)) q := hf.comp q P0.contDiff.contDiffAt
  have hg0 : ContDiffAt ℝ m (fun p : ℝ² ↦ g (P0 p)) q := hg.comp q P0.contDiff.contDiffAt
  have hc1 : ContDiffAt ℝ m (fun p : ℝ² ↦ Real.cos (P1 p)) q :=
    ((Real.contDiff_cos.comp P1.contDiff).of_le le_top).contDiffAt
  have hs1 : ContDiffAt ℝ m (fun p : ℝ² ↦ Real.sin (P1 p)) q :=
    ((Real.contDiff_sin.comp P1.contDiff).of_le le_top).contDiffAt
  rw [cylMap_eq_sum]
  exact (((hf0.mul hc1).smul contDiffAt_const).add ((hf0.mul hs1).smul contDiffAt_const)).add
    (hg0.smul contDiffAt_const)

private lemma differentiableAt_cylMap {f g : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hg : DifferentiableAt ℝ g (q 0)) :
    DifferentiableAt ℝ (cylMap f g) q := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf0 : DifferentiableAt ℝ (fun p : ℝ² ↦ f (P0 p)) q := hf.comp q P0.differentiableAt
  have hg0 : DifferentiableAt ℝ (fun p : ℝ² ↦ g (P0 p)) q := hg.comp q P0.differentiableAt
  have hc1 : DifferentiableAt ℝ (fun p : ℝ² ↦ Real.cos (P1 p)) q :=
    Real.differentiableAt_cos.comp q P1.differentiableAt
  have hs1 : DifferentiableAt ℝ (fun p : ℝ² ↦ Real.sin (P1 p)) q :=
    Real.differentiableAt_sin.comp q P1.differentiableAt
  rw [cylMap_eq_sum]
  exact (((hf0.mul hc1).smul_const _).add ((hf0.mul hs1).smul_const _)).add (hg0.smul_const _)

private lemma partialU_cylMap {f g : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hg : DifferentiableAt ℝ g (q 0)) :
    partialU (cylMap f g) q =
      toLp 2 ![deriv f (q 0) * Real.cos (q 1), deriv f (q 0) * Real.sin (q 1), deriv g (q 0)] := by
  rw [partialU_eq_deriv (differentiableAt_cylMap hf hg)]
  have hd : HasDerivAt (fun u : ℝ ↦ cylMap f g (toLp 2 ![u, q 1]))
      (((deriv f (q 0) * Real.cos (q 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (deriv f (q 0) * Real.sin (q 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        deriv g (q 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (q 0) := by
    rw [show (fun u : ℝ ↦ cylMap f g (toLp 2 ![u, q 1])) = fun u ↦
        (f u * Real.cos (q 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (f u * Real.sin (q 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          g u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext u; ext k; fin_cases k <;> simp [cylMap]]
    exact (((hf.hasDerivAt.mul_const _).smul_const _).add
      ((hf.hasDerivAt.mul_const _).smul_const _)).add (hg.hasDerivAt.smul_const _)
  rw [hd.deriv]; ext k; fin_cases k <;> simp

private lemma partialV_cylMap {f g : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hg : DifferentiableAt ℝ g (q 0)) :
    partialV (cylMap f g) q =
      toLp 2 ![-f (q 0) * Real.sin (q 1), f (q 0) * Real.cos (q 1), 0] := by
  rw [partialV_eq_deriv (differentiableAt_cylMap hf hg)]
  have hd : HasDerivAt (fun v : ℝ ↦ cylMap f g (toLp 2 ![q 0, v]))
      (((f (q 0) * (-Real.sin (q 1))) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (f (q 0) * Real.cos (q 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) + 0) (q 1) := by
    rw [show (fun v : ℝ ↦ cylMap f g (toLp 2 ![q 0, v])) = fun v ↦
        (f (q 0) * Real.cos v) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (f (q 0) * Real.sin v) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          g (q 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext v; ext k; fin_cases k <;> simp [cylMap]]
    exact ((((Real.hasDerivAt_cos (q 1)).const_mul _).smul_const _).add
      (((Real.hasDerivAt_sin (q 1)).const_mul _).smul_const _)).add (hasDerivAt_const _ _)
  rw [hd.deriv]; ext k; fin_cases k <;> simp [neg_mul]

private lemma contDiffAt_one_deriv {f : ℝ → ℝ} {u₀ : ℝ} (hf : ContDiffAt ℝ 2 f u₀) :
    ContDiffAt ℝ 1 (deriv f) u₀ := by
  rw [show deriv f = fun u ↦ fderiv ℝ f u 1 from rfl]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma norm_vertical_unit : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
  simp

private lemma vertical_unit_eq_toLp :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = toLp 2 ![0, 0, 1] := by
  ext k; fin_cases k <;> simp

end CylindricalCalculus

/-! ### 1. Inward-oriented unit sphere reflected caustics -/

section UnitSphere

/-- On a patch of the inward-oriented unit sphere where `n = -r` near an oriented regular frontal
point `p`, the oriented second fundamental form equals the first fundamental form. -/
theorem unitSphere_orientedSecondFundForm {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hn : ∀ᶠ q in 𝓝 p, n q = -r q) :
    orientedSecondFundForm r n p = firstFundForm r p := by
  have hdn : ∀ j : Fin 2, paramTangent n p j = -paramTangent r p j := fun j ↦ by
    have hev : n =ᶠ[𝓝 p] fun q ↦ -r q := hn
    rw [paramTangent_def, hev.fderiv_eq, fderiv_fun_neg, neg_apply, ← paramTangent_def]
  ext i j
  rw [h.orientedSecondFundForm_apply_eq_neg_inner, hdn j, inner_neg_right, neg_neg,
    firstFundForm_apply]

/-- On an inward-oriented unit sphere patch (`n = -r` near `p`), the oriented shape matrix is the
$2 \times 2$ identity matrix `1`. -/
theorem unitSphere_orientedShapeMatrix {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hn : ∀ᶠ q in 𝓝 p, n q = -r q) :
    orientedShapeMatrix r n p = 1 := by
  have hdet := (isUnit_firstFundForm_det_iff r p).mpr h.normalCross_ne_zero
  rw [orientedShapeMatrix_def, unitSphere_orientedSecondFundForm h hn,
    Matrix.nonsing_inv_mul _ hdet]

/-- On an inward-oriented unit sphere patch (`n = -r` near `p`), the oriented mean curvature,
oriented Gaussian curvature, and ambient normal curvature along every nonzero tangent vector `w`
all equal `1`. -/
theorem unitSphere_curvatures {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hn : ∀ᶠ q in 𝓝 p, n q = -r q) :
    orientedMeanCurvature r n p = 1 ∧
      orientedGaussCurvature r n p = 1 ∧
      ∀ w : ℝ³, w ≠ 0 → inner ℝ w (n p) = 0 → ambientNormalCurvature r n p w = 1 := by
  have hS := unitSphere_orientedShapeMatrix h hn
  have hH : orientedMeanCurvature r n p = 1 := by
    rw [orientedMeanCurvature_def, hS, Matrix.trace_fin_two]; norm_num
  have hK : orientedGaussCurvature r n p = 1 := by
    rw [orientedGaussCurvature_def, hS, Matrix.det_one]
  refine ⟨hH, hK, fun w hw0 hw_orth ↦ ?_⟩
  let u : ℝ² := toLp 2 (tangentCoordVec r p w)
  have hfu : fderiv ℝ r p u = w := by
    rw [fderiv_eq_sum_paramTangent]
    exact h.sum_tangentCoordVec_smul_paramTangent hw_orth
  have hII : ambientSecondFundForm r n p w = ‖w‖ ^ 2 := by
    rw [← hfu, ambientSecondFundForm_fderiv h.injective_fderiv,
      unitSphere_orientedSecondFundForm h hn, ← inner_fderiv_eq_dotProduct_firstFundForm_mulVec,
      real_inner_self_eq_norm_sq]
  rw [ambientNormalCurvature_def, hII, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0))]

/-- Characteristic quadratic and root factorization
$k^2 + 2(\cos\theta + (\cos\theta)^{-1}) k + 4 = (k + 2\cos\theta)(k + 2 / \cos\theta)$ for a flat
incident front of unit direction `a` reflected by an inward-oriented unit sphere patch at a
non-grazing point `p`. -/
theorem unitSphere_flatCausticQuadratic {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hn : ∀ᶠ q in 𝓝 p, n q = -r q)
    {a : ℝ³} (ha : ‖a‖ = 1) (han : inner ℝ a (n p) ≠ 0) (k : ℝ) :
    let θ := incidenceAngle (n p) a
    flatCausticQuadratic r n a p k = k ^ 2 + 2 * (Real.cos θ + (Real.cos θ)⁻¹) * k + 4 ∧
      flatCausticQuadratic r n a p k = (k - (-2 * Real.cos θ)) * (k - (-2 / Real.cos θ)) := by
  intro θ
  obtain ⟨hH, hK, hk_norm⟩ := unitSphere_curvatures h hn
  have hcos : Real.cos θ = inner ℝ a (n p) := cos_incidenceAngle h.norm_normal ha
  have hcos_ne : Real.cos θ ≠ 0 := hcos.symm ▸ han
  have hII_proj : ambientSecondFundForm r n p (tangentialProj (n p) a) = 1 - Real.cos θ ^ 2 := by
    let w := tangentialProj (n p) a
    have hw_orth : inner ℝ w (n p) = 0 := inner_tangentialProj_normal h.norm_normal a
    have hw_sq : ‖w‖ ^ 2 = 1 - Real.cos θ ^ 2 := by
      rw [norm_tangentialProj_sq h.norm_normal a, ha, one_pow, hcos]
    rw [← ambientNormalCurvature_mul_norm_sq r n p w]
    by_cases hw0 : w = 0
    · rw [show ‖w‖ ^ 2 = 0 by simp [hw0]] at hw_sq ⊢; linarith
    · rw [hk_norm w hw0 hw_orth, one_mul, hw_sq]
  have hexp : flatCausticQuadratic r n a p k =
      k ^ 2 + 2 * (Real.cos θ + (Real.cos θ)⁻¹) * k + 4 := by
    rw [flatCausticQuadratic_eq_ambientSecondFundForm r h.norm_normal ha han k, hH, hK, hII_proj,
      ← hcos]
    field_simp [hcos_ne]
    ring
  refine ⟨hexp, hexp.trans ?_⟩
  field_simp [hcos_ne]
  ring

/-- Pointwise reflected focal set
$\{\mathbf{r}(p) - (2\cos\theta)^{-1}\mathbf{b}(p), \mathbf{r}(p) - (\cos\theta / 2)\mathbf{b}(p)\}$
for a flat incident front reflected by an inward-oriented unit sphere patch at a non-grazing point
`p`, independent of the total path parameter `L`. -/
theorem unitSphere_frontalFocalSet_flatReflectedFront {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hn : ∀ᶠ q in 𝓝 p, n q = -r q)
    {a : ℝ³} (ha : ‖a‖ = 1) (han : inner ℝ a (n p) ≠ 0) (L : ℝ) :
    let θ := incidenceAngle (n p) a
    frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
      {r p - (2 * Real.cos θ)⁻¹ • flatReflectedDir n a p,
        r p - (Real.cos θ / 2) • flatReflectedDir n a p} := by
  intro θ
  have hcos : Real.cos θ = inner ℝ a (n p) := cos_incidenceAngle h.norm_normal ha
  have hcos_ne : Real.cos θ ≠ 0 := hcos.symm ▸ han
  have hk1 : -2 * Real.cos θ ≠ 0 := mul_ne_zero (by norm_num) hcos_ne
  have hk2 : -2 / Real.cos θ ≠ 0 := div_ne_zero (by norm_num) hcos_ne
  have hfac : ∀ k : ℝ, flatCausticQuadratic r n a p k =
      (k - (-2 * Real.cos θ)) * (k - (-2 / Real.cos θ)) :=
    fun k ↦ (unitSphere_flatCausticQuadratic h hn ha han k).2
  rw [IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor_ne_zero h ha han hk1 hk2
    hfac L]
  have hi1 : (-2 * Real.cos θ)⁻¹ = -(2 * Real.cos θ)⁻¹ := by
    rw [show -2 * Real.cos θ = -(2 * Real.cos θ) by ring, inv_neg]
  have hi2 : (-2 / Real.cos θ)⁻¹ = -(Real.cos θ / 2) := by
    field_simp [hcos_ne]
  rw [hi1, hi2, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]

end UnitSphere

/-! ### 2. Explicit unit hemisphere under vertical illumination -/

section UnitHemisphere

/-- Spherical-latitude parameterization $\mathbf{r}(u, v) = (\cos u \cos v, \cos u \sin v, \sin u)$
of the unit hemisphere in $\mathbb{R}^3$. -/
def unitHemisphereSurf (q : ℝ²) : ℝ³ :=
  toLp 2 ![Real.cos (q 0) * Real.cos (q 1), Real.cos (q 0) * Real.sin (q 1), Real.sin (q 0)]

/-- Definitional unfolding of `WaveFront.unitHemisphereSurf`. -/
theorem unitHemisphereSurf_def :
    unitHemisphereSurf = fun q : ℝ² ↦
      toLp 2 ![Real.cos (q 0) * Real.cos (q 1), Real.cos (q 0) * Real.sin (q 1), Real.sin (q 0)] :=
  rfl

/-- Pointwise evaluation of `WaveFront.unitHemisphereSurf`. -/
@[simp, grind =] theorem unitHemisphereSurf_apply (q : ℝ²) :
    unitHemisphereSurf q =
      toLp 2 ![Real.cos (q 0) * Real.cos (q 1), Real.cos (q 0) * Real.sin (q 1), Real.sin (q 0)] :=
  rfl

/-- Inward unit normal field $\mathbf{n}(q) = -\mathbf{r}(q)$ on `unitHemisphereSurf`. -/
def unitHemisphereNormal (q : ℝ²) : ℝ³ := -unitHemisphereSurf q

/-- Definitional unfolding of `WaveFront.unitHemisphereNormal`. -/
theorem unitHemisphereNormal_def : unitHemisphereNormal = fun q ↦ -unitHemisphereSurf q := rfl

/-- Pointwise evaluation of `WaveFront.unitHemisphereNormal`. -/
@[simp, grind =] theorem unitHemisphereNormal_apply (q : ℝ²) :
    unitHemisphereNormal q = -unitHemisphereSurf q := rfl

/-- Degenerate axial caustic sheet $\boldsymbol\xi_1^*(u, v) = (0, 0, 1 / (2 \sin u))$ of the unit
hemisphere under vertical illumination. -/
def hemisphereCaustic1 (q : ℝ²) : ℝ³ := toLp 2 ![0, 0, 1 / (2 * Real.sin (q 0))]

/-- Definitional unfolding of `WaveFront.hemisphereCaustic1`. -/
theorem hemisphereCaustic1_def :
    hemisphereCaustic1 = fun q : ℝ² ↦ toLp 2 ![0, 0, 1 / (2 * Real.sin (q 0))] := rfl

/-- Pointwise evaluation of `WaveFront.hemisphereCaustic1`. -/
@[simp, grind =] theorem hemisphereCaustic1_apply (q : ℝ²) :
    hemisphereCaustic1 q = toLp 2 ![0, 0, 1 / (2 * Real.sin (q 0))] := rfl

/-- Nephroid-of-revolution caustic sheet
$\boldsymbol\xi_2^*(u, v) = (\cos^3 u \cos v, \cos^3 u \sin v, \frac{\sin u}{2}(2\cos^2 u + 1))$
of the unit hemisphere under vertical illumination. -/
def hemisphereCaustic2 (q : ℝ²) : ℝ³ :=
  toLp 2 ![Real.cos (q 0) ^ 3 * Real.cos (q 1), Real.cos (q 0) ^ 3 * Real.sin (q 1),
    (Real.sin (q 0) / 2) * (2 * Real.cos (q 0) ^ 2 + 1)]

/-- Definitional unfolding of `WaveFront.hemisphereCaustic2`. -/
theorem hemisphereCaustic2_def :
    hemisphereCaustic2 = fun q : ℝ² ↦
      toLp 2 ![Real.cos (q 0) ^ 3 * Real.cos (q 1), Real.cos (q 0) ^ 3 * Real.sin (q 1),
        (Real.sin (q 0) / 2) * (2 * Real.cos (q 0) ^ 2 + 1)] := rfl

/-- Pointwise evaluation of `WaveFront.hemisphereCaustic2`. -/
@[simp, grind =] theorem hemisphereCaustic2_apply (q : ℝ²) :
    hemisphereCaustic2 q =
      toLp 2 ![Real.cos (q 0) ^ 3 * Real.cos (q 1), Real.cos (q 0) ^ 3 * Real.sin (q 1),
        (Real.sin (q 0) / 2) * (2 * Real.cos (q 0) ^ 2 + 1)] := rfl

private lemma unitHemisphereSurf_eq_cylMap : unitHemisphereSurf = cylMap Real.cos Real.sin := rfl

private lemma norm_unitHemisphereNormal (q : ℝ²) : ‖unitHemisphereNormal q‖ = 1 := by
  rw [unitHemisphereNormal_apply, norm_neg]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, unitHemisphereSurf_apply, Real.norm_eq_abs, sq_abs]
  dsimp
  linear_combination Real.cos (q 0) ^ 2 * Real.cos_sq_add_sin_sq (q 1) +
    Real.cos_sq_add_sin_sq (q 0)

private lemma normalCross_unitHemisphere (q : ℝ²) :
    normalCross unitHemisphereSurf q = Real.cos (q 0) • unitHemisphereNormal q := by
  have hU : paramTangent unitHemisphereSurf q 0 =
      toLp 2 ![-Real.sin (q 0) * Real.cos (q 1), -Real.sin (q 0) * Real.sin (q 1),
        Real.cos (q 0)] := by
    rw [← partialU_eq_paramTangent, unitHemisphereSurf_eq_cylMap,
      partialU_cylMap Real.differentiableAt_cos Real.differentiableAt_sin,
      Real.deriv_cos, Real.deriv_sin]
  have hV : paramTangent unitHemisphereSurf q 1 =
      toLp 2 ![-Real.cos (q 0) * Real.sin (q 1), Real.cos (q 0) * Real.cos (q 1), 0] := by
    rw [← partialV_eq_paramTangent, unitHemisphereSurf_eq_cylMap,
      partialV_cylMap Real.differentiableAt_cos Real.differentiableAt_sin]
  rw [normalCross_def, hU, hV, unitHemisphereNormal_apply, unitHemisphereSurf_apply]
  ext k; fin_cases k
  · simp [cross_apply]
  · simp [cross_apply]
  · simp only [Fin.reduceFinMk, cross_apply, PiLp.smul_apply, PiLp.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul]
    linear_combination -Real.sin (q 0) * Real.cos (q 0) * Real.cos_sq_add_sin_sq (q 1)

/-- On the open upper hemisphere `q 0 ∈ Set.Ioo 0 (Real.pi / 2)`, the canonical cross-product unit
normal `unitNormal unitHemisphereSurf q` agrees with the inward normal `unitHemisphereNormal q`. -/
theorem unitNormal_unitHemisphere {q : ℝ²} (hq : q 0 ∈ Set.Ioo 0 (Real.pi / 2)) :
    unitNormal unitHemisphereSurf q = unitHemisphereNormal q := by
  have hcos : 0 < Real.cos (q 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, Real.pi_pos], hq.2⟩
  rw [unitNormal_def, normalCross_unitHemisphere, norm_smul, norm_unitHemisphereNormal, mul_one,
    Real.norm_eq_abs, abs_of_pos hcos, smul_smul, inv_mul_cancel₀ hcos.ne', one_smul]

/-- At every point `q` of the open upper hemisphere `q 0 ∈ Set.Ioo 0 (Real.pi / 2)`, the pair
`(unitHemisphereSurf, unitHemisphereNormal)` is an oriented regular frontal. -/
theorem isRegularFrontalAt_unitHemisphere {q : ℝ²} (hq : q 0 ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsRegularFrontalAt unitHemisphereSurf unitHemisphereNormal q := by
  have hcos : 0 < Real.cos (q 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, Real.pi_pos], hq.2⟩
  have hr2 : ContDiffAt ℝ 2 unitHemisphereSurf q := by
    rw [unitHemisphereSurf_eq_cylMap]
    exact contDiffAt_cylMap (Real.contDiff_cos.contDiffAt.of_le le_top)
      (Real.contDiff_sin.contDiffAt.of_le le_top)
  have hnc : normalCross unitHemisphereSurf q ≠ 0 := by
    rw [normalCross_unitHemisphere]
    exact smul_ne_zero hcos.ne' (norm_ne_zero_iff.mp (by rw [norm_unitHemisphereNormal]; norm_num))
  have hreg_un := isRegularFrontalAt_unitNormal hr2 hnc
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hev_ioo : ∀ᶠ p in 𝓝 q, p 0 ∈ Set.Ioo 0 (Real.pi / 2) :=
    P0.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hq)
  have hev_eq : unitNormal unitHemisphereSurf =ᶠ[𝓝 q] unitHemisphereNormal :=
    hev_ioo.mono fun p hp ↦ unitNormal_unitHemisphere hp
  refine ⟨hr2, hreg_un.contDiffAt_normal.congr_of_eventuallyEq hev_eq.symm,
    hreg_un.injective_fderiv, ?_⟩
  filter_upwards [hreg_un.eventually_ortho, hev_eq] with p hp hpeq
  rwa [← hpeq]

/-- Unoriented Gaussian curvature `gaussCurvature unitHemisphereSurf q = 1` on the open upper
hemisphere `q 0 ∈ Set.Ioo 0 (Real.pi / 2)`. -/
theorem unitHemisphere_gaussCurvature {q : ℝ²} (hq : q 0 ∈ Set.Ioo 0 (Real.pi / 2)) :
    gaussCurvature unitHemisphereSurf q = 1 := by
  have hreg := isRegularFrontalAt_unitHemisphere hq
  rw [← hreg.orientedGaussCurvature_eq_gaussCurvature]
  exact (unitSphere_curvatures hreg (Eventually.of_forall fun _ ↦ rfl)).2.1

/-- On the open upper hemisphere `q 0 ∈ Set.Ioo 0 (Real.pi / 2)`, vertical unit rays
`e₂ = (0, 0, 1)` satisfy $\cos\theta = \langle \mathbf{a}, \mathbf{n}(q) \rangle = -\sin(q_0) < 0$,
confirming strict illuminating incidence jointly with `isRegularFrontalAt_unitHemisphere` and
`unitHemisphere_gaussCurvature`. -/
theorem cos_incidenceAngle_unitHemisphere {q : ℝ²} (hq : q 0 ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cos (incidenceAngle (unitHemisphereNormal q)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = -Real.sin (q 0) ∧
      inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (unitHemisphereNormal q) =
        -Real.sin (q 0) ∧
      -Real.sin (q 0) < 0 := by
  have hsin : 0 < Real.sin (q 0) :=
    Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2, Real.pi_pos])
  have hinn : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (unitHemisphereNormal q) =
      -Real.sin (q 0) := by
    simp [EuclideanSpace.inner_single_left]
  refine ⟨?_, hinn, by linarith⟩
  rw [cos_incidenceAngle (norm_unitHemisphereNormal q) norm_vertical_unit, hinn]

/-- Explicit reflected focal set `{hemisphereCaustic1 q, hemisphereCaustic2 q}` of the open upper
hemisphere `q 0 ∈ Set.Ioo 0 (Real.pi / 2)` illuminated by vertical parallel rays `e₂ = (0, 0, 1)`
for every path parameter `L`. -/
theorem frontalFocalSet_unitHemisphere_vertical {q : ℝ²}
    (hq : q 0 ∈ Set.Ioo 0 (Real.pi / 2)) (L : ℝ) :
    frontalFocalSet
      (flatReflectedFront unitHemisphereSurf unitHemisphereNormal
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) L)
      (flatReflectedDir unitHemisphereNormal (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) q =
      {hemisphereCaustic1 q, hemisphereCaustic2 q} := by
  let a : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hreg := isRegularFrontalAt_unitHemisphere hq
  obtain ⟨hcos, hinn, hneg⟩ := cos_incidenceAngle_unitHemisphere hq
  have hsin_ne : Real.sin (q 0) ≠ 0 := by linarith
  have hfoc := unitSphere_frontalFocalSet_flatReflectedFront hreg
    (Eventually.of_forall fun _ ↦ rfl) norm_vertical_unit (hinn ▸ hneg.ne) L
  dsimp only at hfoc
  rw [hfoc, hcos, flatReflectedDir_apply, reflectedRayVec_def, hinn, vertical_unit_eq_toLp]
  congr 1
  · ext k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.neg_apply, unitHemisphereNormal_apply, unitHemisphereSurf_apply,
        hemisphereCaustic1_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
    · field_simp [hsin_ne]; ring
    · field_simp [hsin_ne]; ring
    · field_simp [hsin_ne]; ring
  · congr 1
    ext k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.neg_apply, unitHemisphereNormal_apply, unitHemisphereSurf_apply,
        hemisphereCaustic2_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
    · linear_combination -Real.cos (q 0) * Real.cos (q 1) * Real.cos_sq_add_sin_sq (q 0)
    · linear_combination -Real.cos (q 0) * Real.sin (q 1) * Real.cos_sq_add_sin_sq (q 0)
    · linear_combination -Real.sin (q 0) * Real.cos_sq_add_sin_sq (q 0)

end UnitHemisphere

/-! ### 3. General surface of revolution under axial illumination -/

section RevolutionSurface

/-- Parameterization $\mathbf{r}(u, v) = (x(u) \cos v, x(u) \sin v, z(u))$ of the surface of
revolution generated by rotating the meridian curve $u \mapsto (x(u), z(u))$ around the vertical
axis. -/
def revolutionSurf (x z : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![x (q 0) * Real.cos (q 1), x (q 0) * Real.sin (q 1), z (q 0)]
/-- Definitional unfolding of `WaveFront.revolutionSurf`. -/
theorem revolutionSurf_def (x z : ℝ → ℝ) :
    revolutionSurf x z = fun q : ℝ² ↦
      toLp 2 ![x (q 0) * Real.cos (q 1), x (q 0) * Real.sin (q 1), z (q 0)] := rfl
/-- Pointwise evaluation of `WaveFront.revolutionSurf`. -/
@[simp, grind =] theorem revolutionSurf_apply (x z : ℝ → ℝ) (q : ℝ²) :
    revolutionSurf x z q =
      toLp 2 ![x (q 0) * Real.cos (q 1), x (q 0) * Real.sin (q 1), z (q 0)] := rfl

/-- Meridian tangent frame vector $\mathbf{e}_1(u, v) = (x'(u) \cos v, x'(u) \sin v, z'(u))$ of a
surface of revolution. -/
def revolutionE1 (x z : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![deriv x (q 0) * Real.cos (q 1), deriv x (q 0) * Real.sin (q 1), deriv z (q 0)]
/-- Definitional unfolding of `WaveFront.revolutionE1`. -/
theorem revolutionE1_def (x z : ℝ → ℝ) :
    revolutionE1 x z = fun q : ℝ² ↦
      toLp 2 ![deriv x (q 0) * Real.cos (q 1), deriv x (q 0) * Real.sin (q 1), deriv z (q 0)] :=
  rfl
/-- Pointwise evaluation of `WaveFront.revolutionE1`. -/
@[simp, grind =] theorem revolutionE1_apply (x z : ℝ → ℝ) (q : ℝ²) :
    revolutionE1 x z q =
      toLp 2 ![deriv x (q 0) * Real.cos (q 1), deriv x (q 0) * Real.sin (q 1), deriv z (q 0)] :=
  rfl

/-- Azimuthal unit tangent frame vector $\mathbf{e}_2(u, v) = (-\sin v, \cos v, 0)$ of a surface of
revolution. -/
def revolutionE2 (q : ℝ²) : ℝ³ := toLp 2 ![-Real.sin (q 1), Real.cos (q 1), 0]
/-- Definitional unfolding of `WaveFront.revolutionE2`. -/
theorem revolutionE2_def :
    revolutionE2 = fun q : ℝ² ↦ toLp 2 ![-Real.sin (q 1), Real.cos (q 1), 0] := rfl
/-- Pointwise evaluation of `WaveFront.revolutionE2`. -/
@[simp, grind =] theorem revolutionE2_apply (q : ℝ²) :
    revolutionE2 q = toLp 2 ![-Real.sin (q 1), Real.cos (q 1), 0] := rfl

/-- Oriented unit normal frame vector
$\mathbf{e}_3(u, v) = (-z'(u) \cos v, -z'(u) \sin v, x'(u))$ of a unit-speed surface of
revolution. -/
def revolutionNormal (x z : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![-deriv z (q 0) * Real.cos (q 1), -deriv z (q 0) * Real.sin (q 1), deriv x (q 0)]
/-- Definitional unfolding of `WaveFront.revolutionNormal`. -/
theorem revolutionNormal_def (x z : ℝ → ℝ) :
    revolutionNormal x z = fun q : ℝ² ↦
      toLp 2 ![-deriv z (q 0) * Real.cos (q 1), -deriv z (q 0) * Real.sin (q 1), deriv x (q 0)] :=
  rfl
/-- Pointwise evaluation of `WaveFront.revolutionNormal`. -/
@[simp, grind =] theorem revolutionNormal_apply (x z : ℝ → ℝ) (q : ℝ²) :
    revolutionNormal x z q =
      toLp 2 ![-deriv z (q 0) * Real.cos (q 1), -deriv z (q 0) * Real.sin (q 1), deriv x (q 0)] :=
  rfl

/-- Meridian principal curvature $k_1(u) = z''(u) x'(u) - z'(u) x''(u)$ of a unit-speed surface of
revolution relative to `revolutionNormal`. -/
def revolutionK1 (x z : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (deriv z) u * deriv x u - deriv z u * deriv (deriv x) u

/-- Definitional unfolding of `WaveFront.revolutionK1`. -/
theorem revolutionK1_def (x z : ℝ → ℝ) (u : ℝ) :
    revolutionK1 x z u = deriv (deriv z) u * deriv x u - deriv z u * deriv (deriv x) u := rfl

/-- Parallel-circle principal curvature $k_2(u) = z'(u) / x(u)$ of a unit-speed surface of
revolution relative to `revolutionNormal`. -/
def revolutionK2 (x z : ℝ → ℝ) (u : ℝ) : ℝ := deriv z u / x u

/-- Definitional unfolding of `WaveFront.revolutionK2`. -/
theorem revolutionK2_def (x z : ℝ → ℝ) (u : ℝ) : revolutionK2 x z u = deriv z u / x u := rfl

/-- Non-degenerate surface-of-revolution caustic sheet $\boldsymbol\xi_1^*(u, v)$ generated by the
planar caustic of the meridian curve under axial parallel illumination. -/
def revolutionCaustic1 (x z : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  let u := q 0
  let v := q 1
  let d := revolutionK1 x z u
  toLp 2 ![(x u - deriv x u ^ 2 * deriv z u / d) * Real.cos v,
    (x u - deriv x u ^ 2 * deriv z u / d) * Real.sin v,
    z u - deriv x u * (deriv z u ^ 2 - deriv x u ^ 2) / (2 * d)]

/-- Definitional unfolding of `WaveFront.revolutionCaustic1`. -/
theorem revolutionCaustic1_def (x z : ℝ → ℝ) (q : ℝ²) :
    revolutionCaustic1 x z q =
      let u := q 0
      let v := q 1
      let d := revolutionK1 x z u
      toLp 2 ![(x u - deriv x u ^ 2 * deriv z u / d) * Real.cos v,
        (x u - deriv x u ^ 2 * deriv z u / d) * Real.sin v,
        z u - deriv x u * (deriv z u ^ 2 - deriv x u ^ 2) / (2 * d)] := rfl

/-- Pointwise evaluation of `WaveFront.revolutionCaustic1`. -/
@[simp, grind =] theorem revolutionCaustic1_apply (x z : ℝ → ℝ) (q : ℝ²) :
    revolutionCaustic1 x z q =
      toLp 2 ![(x (q 0) - deriv x (q 0) ^ 2 * deriv z (q 0) / revolutionK1 x z (q 0)) *
          Real.cos (q 1),
        (x (q 0) - deriv x (q 0) ^ 2 * deriv z (q 0) / revolutionK1 x z (q 0)) * Real.sin (q 1),
        z (q 0) - deriv x (q 0) * (deriv z (q 0) ^ 2 - deriv x (q 0) ^ 2) /
          (2 * revolutionK1 x z (q 0))] := rfl

/-- Degenerate axial caustic sheet
$\boldsymbol\xi_2^*(u, v) = (0, 0, z(u) - x(u)((z'(u))^2 - (x'(u))^2) / (2 x'(u) z'(u)))$ of a
surface of revolution under axial parallel illumination. -/
def revolutionCaustic2 (x z : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  let u := q 0
  toLp 2 ![0, 0, z u - x u * (deriv z u ^ 2 - deriv x u ^ 2) / (2 * deriv x u * deriv z u)]

/-- Definitional unfolding of `WaveFront.revolutionCaustic2`. -/
theorem revolutionCaustic2_def (x z : ℝ → ℝ) (q : ℝ²) :
    revolutionCaustic2 x z q =
      let u := q 0
      toLp 2 ![0, 0, z u - x u * (deriv z u ^ 2 - deriv x u ^ 2) / (2 * deriv x u * deriv z u)] :=
  rfl

/-- Pointwise evaluation of `WaveFront.revolutionCaustic2`. -/
@[simp, grind =] theorem revolutionCaustic2_apply (x z : ℝ → ℝ) (q : ℝ²) :
    revolutionCaustic2 x z q =
      toLp 2 ![0, 0, z (q 0) - x (q 0) * (deriv z (q 0) ^ 2 - deriv x (q 0) ^ 2) /
        (2 * deriv x (q 0) * deriv z (q 0))] := rfl

private lemma revolutionSurf_eq_cylMap (x z : ℝ → ℝ) : revolutionSurf x z = cylMap x z := rfl

private lemma revolutionNormal_eq_cylMap (x z : ℝ → ℝ) :
    revolutionNormal x z = cylMap (fun u ↦ -deriv z u) (deriv x) := rfl

private lemma partialU_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : DifferentiableAt ℝ x (q 0)) (hz : DifferentiableAt ℝ z (q 0)) :
    partialU (revolutionSurf x z) q = revolutionE1 x z q := by
  rw [revolutionSurf_eq_cylMap, partialU_cylMap hx hz, revolutionE1_apply]

private lemma partialV_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : DifferentiableAt ℝ x (q 0)) (hz : DifferentiableAt ℝ z (q 0)) :
    partialV (revolutionSurf x z) q = x (q 0) • revolutionE2 q := by
  rw [revolutionSurf_eq_cylMap, partialV_cylMap hx hz, revolutionE2_apply]
  ext k; fin_cases k <;> simp [mul_neg]

private lemma norm_revolutionNormal {x z : ℝ → ℝ} {q : ℝ²}
    (hspeed : deriv x (q 0) ^ 2 + deriv z (q 0) ^ 2 = 1) :
    ‖revolutionNormal x z q‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, revolutionNormal_apply, Real.norm_eq_abs, sq_abs]
  dsimp
  linear_combination deriv z (q 0) ^ 2 * Real.cos_sq_add_sin_sq (q 1) + hspeed

private lemma normalCross_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : DifferentiableAt ℝ x (q 0)) (hz : DifferentiableAt ℝ z (q 0)) :
    normalCross (revolutionSurf x z) q = x (q 0) • revolutionNormal x z q := by
  rw [normalCross_def, ← partialU_eq_paramTangent, ← partialV_eq_paramTangent,
    partialU_revolutionSurf hx hz, partialV_revolutionSurf hx hz]
  ext k; fin_cases k
  · simp [cross_apply]; ring
  · simp [cross_apply]; ring
  · simp [cross_apply]
    linear_combination x (q 0) * deriv x (q 0) * Real.cos_sq_add_sin_sq (q 1)

/-- At any differentiable off-axis point `0 < x (q 0)` of a unit-speed meridian
`deriv x (q 0) ^ 2 + deriv z (q 0) ^ 2 = 1`, `unitNormal (revolutionSurf x z) q` agrees with
`revolutionNormal x z q`. -/
theorem unitNormal_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : DifferentiableAt ℝ x (q 0)) (hz : DifferentiableAt ℝ z (q 0))
    (hspeed : deriv x (q 0) ^ 2 + deriv z (q 0) ^ 2 = 1) (hxpos : 0 < x (q 0)) :
    unitNormal (revolutionSurf x z) q = revolutionNormal x z q := by
  rw [unitNormal_def, normalCross_revolutionSurf hx hz, norm_smul, norm_revolutionNormal hspeed,
    mul_one, Real.norm_eq_abs, abs_of_pos hxpos, smul_smul, inv_mul_cancel₀ hxpos.ne', one_smul]

/-- For $C^2$ meridian functions `x, z` at `q 0` with unit speed near `q 0` and off-axis radius
`0 < x (q 0)`, `(revolutionSurf x z, revolutionNormal x z)` is an oriented regular frontal at
`q`. -/
theorem isRegularFrontalAt_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : ContDiffAt ℝ 2 x (q 0)) (hz : ContDiffAt ℝ 2 z (q 0))
    (hspeed : ∀ᶠ u in 𝓝 (q 0), deriv x u ^ 2 + deriv z u ^ 2 = 1) (hxpos : 0 < x (q 0)) :
    IsRegularFrontalAt (revolutionSurf x z) (revolutionNormal x z) q := by
  have hr2 : ContDiffAt ℝ 2 (revolutionSurf x z) q := by
    rw [revolutionSurf_eq_cylMap]; exact contDiffAt_cylMap hx hz
  have hn1 : ContDiffAt ℝ 1 (revolutionNormal x z) q := by
    rw [revolutionNormal_eq_cylMap]
    exact contDiffAt_cylMap (contDiffAt_one_deriv hz).neg (contDiffAt_one_deriv hx)
  have hxd : DifferentiableAt ℝ x (q 0) := hx.differentiableAt (by norm_num)
  have hzd : DifferentiableAt ℝ z (q 0) := hz.differentiableAt (by norm_num)
  have hnc : normalCross (revolutionSurf x z) q ≠ 0 := by
    rw [normalCross_revolutionSurf hxd hzd]
    exact smul_ne_zero hxpos.ne'
      (norm_ne_zero_iff.mp (by rw [norm_revolutionNormal hspeed.self_of_nhds]; norm_num))
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hx_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ x (p 0) :=
    P0.continuous.continuousAt.eventually ((hx.eventually (by simp)).mono fun _ hu ↦
      hu.differentiableAt (by norm_num))
  have hz_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ z (p 0) :=
    P0.continuous.continuousAt.eventually ((hz.eventually (by simp)).mono fun _ hu ↦
      hu.differentiableAt (by norm_num))
  have hsp_ev : ∀ᶠ p in 𝓝 q, deriv x (p 0) ^ 2 + deriv z (p 0) ^ 2 = 1 :=
    P0.continuous.continuousAt.eventually hspeed
  refine ⟨hr2, hn1, (injective_fderiv_iff_normalCross_ne_zero _ _).mpr hnc, ?_⟩
  filter_upwards [hx_ev, hz_ev, hsp_ev] with p hxp hzp hspp
  refine ⟨norm_revolutionNormal hspp, ?_, ?_⟩
  · rw [partialU_revolutionSurf hxp hzp, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      revolutionE1_apply, revolutionNormal_apply]
    dsimp
    linear_combination -deriv x (p 0) * deriv z (p 0) * Real.cos_sq_add_sin_sq (p 1)
  · rw [partialV_revolutionSurf hxp hzp, real_inner_smul_left,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      revolutionE2_apply, revolutionNormal_apply]
    dsimp; ring

private lemma firstFundForm_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : DifferentiableAt ℝ x (q 0)) (hz : DifferentiableAt ℝ z (q 0))
    (hspeed : deriv x (q 0) ^ 2 + deriv z (q 0) ^ 2 = 1) :
    firstFundForm (revolutionSurf x z) q 0 0 = 1 ∧
      firstFundForm (revolutionSurf x z) q 0 1 = 0 ∧
      firstFundForm (revolutionSurf x z) q 1 1 = x (q 0) ^ 2 := by
  have h0 : paramTangent (revolutionSurf x z) q 0 = revolutionE1 x z q := by
    rw [← partialU_eq_paramTangent, partialU_revolutionSurf hx hz]
  have h1 : paramTangent (revolutionSurf x z) q 1 = x (q 0) • revolutionE2 q := by
    rw [← partialV_eq_paramTangent, partialV_revolutionSurf hx hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [firstFundForm_apply, h0, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial, revolutionE1_apply]
    dsimp
    linear_combination deriv x (q 0) ^ 2 * Real.cos_sq_add_sin_sq (q 1) + hspeed
  · rw [firstFundForm_apply, h0, h1, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      revolutionE1_apply, revolutionE2_apply]
    dsimp; ring
  · rw [firstFundForm_apply, h1, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial, revolutionE2_apply]
    dsimp
    linear_combination x (q 0) ^ 2 * Real.cos_sq_add_sin_sq (q 1)

private lemma orientedSecondFundForm_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : ContDiffAt ℝ 2 x (q 0)) (hz : ContDiffAt ℝ 2 z (q 0))
    (hspeed : ∀ᶠ u in 𝓝 (q 0), deriv x u ^ 2 + deriv z u ^ 2 = 1) (hxpos : 0 < x (q 0)) :
    orientedSecondFundForm (revolutionSurf x z) (revolutionNormal x z) q 0 0 =
        revolutionK1 x z (q 0) ∧
      orientedSecondFundForm (revolutionSurf x z) (revolutionNormal x z) q 0 1 = 0 ∧
      orientedSecondFundForm (revolutionSurf x z) (revolutionNormal x z) q 1 1 =
        x (q 0) * deriv z (q 0) := by
  have hreg := isRegularFrontalAt_revolutionSurf hx hz hspeed hxpos
  have hxd : DifferentiableAt ℝ x (q 0) := hx.differentiableAt (by norm_num)
  have hzd : DifferentiableAt ℝ z (q 0) := hz.differentiableAt (by norm_num)
  have hdxd : DifferentiableAt ℝ (deriv x) (q 0) :=
    (contDiffAt_one_deriv hx).differentiableAt one_ne_zero
  have hdzd : DifferentiableAt ℝ (deriv z) (q 0) :=
    (contDiffAt_one_deriv hz).differentiableAt one_ne_zero
  have hr0 : paramTangent (revolutionSurf x z) q 0 = revolutionE1 x z q := by
    rw [← partialU_eq_paramTangent, partialU_revolutionSurf hxd hzd]
  have hr1 : paramTangent (revolutionSurf x z) q 1 = x (q 0) • revolutionE2 q := by
    rw [← partialV_eq_paramTangent, partialV_revolutionSurf hxd hzd]
  have hn0 : paramTangent (revolutionNormal x z) q 0 =
      toLp 2 ![-deriv (deriv z) (q 0) * Real.cos (q 1),
        -deriv (deriv z) (q 0) * Real.sin (q 1), deriv (deriv x) (q 0)] := by
    rw [← partialU_eq_paramTangent, revolutionNormal_eq_cylMap, partialU_cylMap hdzd.fun_neg hdxd]
    have hneg : deriv (fun u ↦ -deriv z u) (q 0) = -deriv (deriv z) (q 0) := deriv.neg
    rw [hneg]
  have hn1 : paramTangent (revolutionNormal x z) q 1 = -deriv z (q 0) • revolutionE2 q := by
    rw [← partialV_eq_paramTangent, revolutionNormal_eq_cylMap, partialV_cylMap hdzd.fun_neg hdxd]
    ext k; fin_cases k <;> simp [revolutionE2_apply, neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hreg.orientedSecondFundForm_apply_eq_neg_inner, hr0, hn0, revolutionK1_def,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial, revolutionE1_apply]
    dsimp
    linear_combination deriv (deriv z) (q 0) * deriv x (q 0) * Real.cos_sq_add_sin_sq (q 1)
  · rw [hreg.orientedSecondFundForm_apply_eq_neg_inner, hr0, hn1,
      real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      revolutionE1_apply, revolutionE2_apply]
    dsimp; ring
  · rw [hreg.orientedSecondFundForm_apply_eq_neg_inner, hr1, hn1,
      real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial, revolutionE2_apply]
    dsimp
    linear_combination x (q 0) * deriv z (q 0) * Real.cos_sq_add_sin_sq (q 1)

/-- Diagonal oriented shape matrix $\mathrm{diag}(k_1(u), k_2(u))$ of a $C^2$ unit-speed surface
of revolution off the axis of symmetry (`0 < x (q 0)`). -/
theorem orientedShapeMatrix_revolutionSurf {x z : ℝ → ℝ} {q : ℝ²}
    (hx : ContDiffAt ℝ 2 x (q 0)) (hz : ContDiffAt ℝ 2 z (q 0))
    (hspeed : ∀ᶠ u in 𝓝 (q 0), deriv x u ^ 2 + deriv z u ^ 2 = 1) (hxpos : 0 < x (q 0)) :
    orientedShapeMatrix (revolutionSurf x z) (revolutionNormal x z) q =
      Matrix.diagonal ![revolutionK1 x z (q 0), revolutionK2 x z (q 0)] := by
  have hreg := isRegularFrontalAt_revolutionSurf hx hz hspeed hxpos
  obtain ⟨hI00, hI01, hI11⟩ := firstFundForm_revolutionSurf
    (hx.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)) hspeed.self_of_nhds
  obtain ⟨hB00, hB01, hB11⟩ := orientedSecondFundForm_revolutionSurf hx hz hspeed hxpos
  rw [orientedShapeMatrix_of_orthogonal hreg.contDiffAt_surface hreg.injective_fderiv hI01 hB01,
    hB00, hI00, div_one, hB11, hI11, revolutionK2_def]
  congr 1; ext i; fin_cases i <;> simp
  field_simp [hxpos.ne']

/-- Scalar mean curvature relation $2 H(q) = k_1(q_0) + k_2(q_0)$ for a $C^2$ unit-speed surface
of revolution off the axis of symmetry. -/
theorem revolution_orientedMeanCurvature {x z : ℝ → ℝ} {q : ℝ²}
    (hx : ContDiffAt ℝ 2 x (q 0)) (hz : ContDiffAt ℝ 2 z (q 0))
    (hspeed : ∀ᶠ u in 𝓝 (q 0), deriv x u ^ 2 + deriv z u ^ 2 = 1) (hxpos : 0 < x (q 0)) :
    2 * orientedMeanCurvature (revolutionSurf x z) (revolutionNormal x z) q =
      revolutionK1 x z (q 0) + revolutionK2 x z (q 0) := by
  rw [orientedMeanCurvature_def, orientedShapeMatrix_revolutionSurf hx hz hspeed hxpos,
    Matrix.trace_fin_two]
  simp

/-- Oriented Gaussian curvature $K(q) = k_1(q_0) k_2(q_0)$ for a $C^2$ unit-speed surface of
revolution off the axis of symmetry. -/
theorem revolution_orientedGaussCurvature {x z : ℝ → ℝ} {q : ℝ²}
    (hx : ContDiffAt ℝ 2 x (q 0)) (hz : ContDiffAt ℝ 2 z (q 0))
    (hspeed : ∀ᶠ u in 𝓝 (q 0), deriv x u ^ 2 + deriv z u ^ 2 = 1) (hxpos : 0 < x (q 0)) :
    orientedGaussCurvature (revolutionSurf x z) (revolutionNormal x z) q =
      revolutionK1 x z (q 0) * revolutionK2 x z (q 0) := by
  rw [orientedGaussCurvature_def, orientedShapeMatrix_revolutionSurf hx hz hspeed hxpos,
    Matrix.det_fin_two]
  simp

/-- Orthonormal frame decomposition $\mathbf{a} = z'(q_0) \mathbf{e}_1(q) + x'(q_0)
\mathbf{e}_3(q)$ of the vertical unit vector `e₂ = (0, 0, 1)` along a unit-speed meridian. -/
theorem revolution_vertical_ray_decomp {x z : ℝ → ℝ} {q : ℝ²}
    (hspeed : deriv x (q 0) ^ 2 + deriv z (q 0) ^ 2 = 1) :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
      deriv z (q 0) • revolutionE1 x z q + deriv x (q 0) • revolutionNormal x z q := by
  ext k; fin_cases k <;> simp [revolutionE1_apply, revolutionNormal_apply]
  · ring
  · ring
  · linear_combination -hspeed

/-- Reflected ray direction
$\mathbf{b}(q) = z'(q_0)\mathbf{e}_1(q) - x'(q_0)\mathbf{e}_3(q) =
(2 x' z' \cos v, 2 x' z' \sin v, (z')^2 - (x')^2)$ for vertical parallel illumination of a
unit-speed surface of revolution. -/
theorem revolution_flatReflectedDir_vertical {x z : ℝ → ℝ} {q : ℝ²}
    (hspeed : deriv x (q 0) ^ 2 + deriv z (q 0) ^ 2 = 1) :
    flatReflectedDir (revolutionNormal x z) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q =
      toLp 2 ![2 * deriv x (q 0) * deriv z (q 0) * Real.cos (q 1),
        2 * deriv x (q 0) * deriv z (q 0) * Real.sin (q 1),
        deriv z (q 0) ^ 2 - deriv x (q 0) ^ 2] := by
  have hinn : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (revolutionNormal x z q) =
      deriv x (q 0) := by
    simp [EuclideanSpace.inner_single_left]
  rw [flatReflectedDir_apply, reflectedRayVec_def, hinn]
  ext k; fin_cases k <;> simp [revolutionNormal_apply]
  · ring
  · ring
  · linear_combination -hspeed

/-- Characteristic quadratic and root factorization
$k^2 + 2(k_1 / x' + x' k_2) k + 4 k_1 k_2 = (k + 2 k_1 / x')(k + 2 x' k_2)$ for vertical parallel
illumination of a $C^2$ unit-speed surface of revolution at a non-grazing off-axis point
(`0 < x (q 0)`, `deriv x (q 0) ≠ 0`). -/
theorem revolution_flatCausticQuadratic_vertical {x z : ℝ → ℝ} {q : ℝ²}
    (hx : ContDiffAt ℝ 2 x (q 0)) (hz : ContDiffAt ℝ 2 z (q 0))
    (hspeed : ∀ᶠ u in 𝓝 (q 0), deriv x u ^ 2 + deriv z u ^ 2 = 1) (hxpos : 0 < x (q 0))
    (hdx : deriv x (q 0) ≠ 0) (k : ℝ) :
    flatCausticQuadratic (revolutionSurf x z) (revolutionNormal x z)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q k =
      k ^ 2 + 2 * (revolutionK1 x z (q 0) / deriv x (q 0) +
        deriv x (q 0) * revolutionK2 x z (q 0)) * k +
        4 * revolutionK1 x z (q 0) * revolutionK2 x z (q 0) ∧
    flatCausticQuadratic (revolutionSurf x z) (revolutionNormal x z)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q k =
      (k - (-2 * revolutionK1 x z (q 0) / deriv x (q 0))) *
        (k - (-2 * deriv x (q 0) * revolutionK2 x z (q 0))) := by
  let a : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hreg := isRegularFrontalAt_revolutionSurf hx hz hspeed hxpos
  have hinn : inner ℝ a (revolutionNormal x z q) = deriv x (q 0) := by
    simp [a, EuclideanSpace.inner_single_left]
  have hproj : tangentialProj (revolutionNormal x z q) a =
      fderiv ℝ (revolutionSurf x z) q (toLp 2 ![deriv z (q 0), 0]) := by
    have h0 : paramTangent (revolutionSurf x z) q 0 = revolutionE1 x z q := by
      rw [← partialU_eq_paramTangent, partialU_revolutionSurf (hx.differentiableAt (by norm_num))
        (hz.differentiableAt (by norm_num))]
    rw [tangentialProj_def, hinn, fderiv_apply_fin_two, h0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul,
      add_zero]
    exact sub_eq_of_eq_add (revolution_vertical_ray_decomp hspeed.self_of_nhds)
  obtain ⟨hB00, hB01, _⟩ := orientedSecondFundForm_revolutionSurf hx hz hspeed hxpos
  have hB10 : orientedSecondFundForm (revolutionSurf x z) (revolutionNormal x z) q 1 0 = 0 := by
    rw [(orientedSecondFundForm_isSymm hreg.contDiffAt_surface _).apply 0 1, hB01]
  have hII : ambientSecondFundForm (revolutionSurf x z) (revolutionNormal x z) q
      (tangentialProj (revolutionNormal x z q) a) =
      deriv z (q 0) ^ 2 * revolutionK1 x z (q 0) := by
    rw [hproj, ambientSecondFundForm_fderiv hreg.injective_fderiv]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hB00, hB01, hB10]
    ring
  have hH := revolution_orientedMeanCurvature hx hz hspeed hxpos
  have hK := revolution_orientedGaussCurvature hx hz hspeed hxpos
  have hexp : flatCausticQuadratic (revolutionSurf x z) (revolutionNormal x z) a q k =
      k ^ 2 + 2 * (revolutionK1 x z (q 0) / deriv x (q 0) +
        deriv x (q 0) * revolutionK2 x z (q 0)) * k +
        4 * revolutionK1 x z (q 0) * revolutionK2 x z (q 0) := by
    rw [flatCausticQuadratic_eq_ambientSecondFundForm (revolutionSurf x z) hreg.norm_normal
      norm_vertical_unit (hinn ▸ hdx) k, hH, hK, hII, hinn]
    field_simp [hdx]
    linear_combination 2 * k * revolutionK1 x z (q 0) * hspeed.self_of_nhds
  refine ⟨hexp, hexp.trans ?_⟩
  field_simp [hdx]
  ring

/-- Explicit reflected focal set `{revolutionCaustic1 x z q, revolutionCaustic2 x z q}` of a $C^2$
unit-speed surface of revolution illuminated by vertical parallel rays `e₂ = (0, 0, 1)` at any
off-axis point where `deriv x (q 0) ≠ 0`, `deriv z (q 0) ≠ 0`, and `revolutionK1 x z (q 0) ≠ 0`. -/
theorem frontalFocalSet_revolutionSurf_vertical {x z : ℝ → ℝ} {q : ℝ²}
    (hx : ContDiffAt ℝ 2 x (q 0)) (hz : ContDiffAt ℝ 2 z (q 0))
    (hspeed : ∀ᶠ u in 𝓝 (q 0), deriv x u ^ 2 + deriv z u ^ 2 = 1) (hxpos : 0 < x (q 0))
    (hdx : deriv x (q 0) ≠ 0) (hdz : deriv z (q 0) ≠ 0)
    (hk1 : revolutionK1 x z (q 0) ≠ 0) (L : ℝ) :
    frontalFocalSet
      (flatReflectedFront (revolutionSurf x z) (revolutionNormal x z)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) L)
      (flatReflectedDir (revolutionNormal x z) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) q =
      {revolutionCaustic1 x z q, revolutionCaustic2 x z q} := by
  let a : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hreg := isRegularFrontalAt_revolutionSurf hx hz hspeed hxpos
  have hinn : inner ℝ a (revolutionNormal x z q) = deriv x (q 0) := by
    simp [a, EuclideanSpace.inner_single_left]
  have hk2 : revolutionK2 x z (q 0) ≠ 0 := by
    rw [revolutionK2_def]; exact div_ne_zero hdz hxpos.ne'
  have hr1 : -2 * revolutionK1 x z (q 0) / deriv x (q 0) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hk1) hdx
  have hr2 : -2 * deriv x (q 0) * revolutionK2 x z (q 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hdx) hk2
  have hfac : ∀ k : ℝ, flatCausticQuadratic (revolutionSurf x z) (revolutionNormal x z) a q k =
      (k - (-2 * revolutionK1 x z (q 0) / deriv x (q 0))) *
        (k - (-2 * deriv x (q 0) * revolutionK2 x z (q 0))) :=
    fun k ↦ (revolution_flatCausticQuadratic_vertical hx hz hspeed hxpos hdx k).2
  rw [IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor_ne_zero hreg
    norm_vertical_unit (hinn ▸ hdx) hr1 hr2 hfac L]
  have hb := revolution_flatReflectedDir_vertical hspeed.self_of_nhds (q := q)
  congr 1
  · rw [hb]
    ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        revolutionSurf_apply, revolutionCaustic1_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
    · field_simp [hk1, hdx]; ring
    · field_simp [hk1, hdx]; ring
    · field_simp [hk1, hdx]; ring
  · congr 1
    rw [hb]
    ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        revolutionSurf_apply, revolutionCaustic2_apply, revolutionK2_def, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul]
    · field_simp [hxpos.ne', hdx, hdz]; ring
    · field_simp [hxpos.ne', hdx, hdz]; ring
    · field_simp [hxpos.ne', hdx, hdz]; ring

/-- Specializing the general surface-of-revolution parametrization and caustic sheets to the
circular meridian `(Real.cos, Real.sin)` on `q 0 ∈ Set.Ioo 0 (Real.pi / 2)` recovers
`unitHemisphereSurf`, `unitHemisphereNormal`, `revolutionK1 = 1`, `revolutionK2 = 1`,
`hemisphereCaustic2`, and `hemisphereCaustic1` (providing an explicit concrete witness satisfying
every hypothesis of `frontalFocalSet_revolutionSurf_vertical`). -/
theorem revolutionCaustic_cos_sin_eq_hemisphere {q : ℝ²}
    (hq : q 0 ∈ Set.Ioo 0 (Real.pi / 2)) :
    revolutionSurf Real.cos Real.sin q = unitHemisphereSurf q ∧
      revolutionNormal Real.cos Real.sin q = unitHemisphereNormal q ∧
      revolutionK1 Real.cos Real.sin (q 0) = 1 ∧
      revolutionK2 Real.cos Real.sin (q 0) = 1 ∧
      revolutionCaustic1 Real.cos Real.sin q = hemisphereCaustic2 q ∧
      revolutionCaustic2 Real.cos Real.sin q = hemisphereCaustic1 q := by
  have hcos_pos : 0 < Real.cos (q 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, Real.pi_pos], hq.2⟩
  have hsin_pos : 0 < Real.sin (q 0) :=
    Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2, Real.pi_pos])
  have hcos_ne : Real.cos (q 0) ≠ 0 := hcos_pos.ne'
  have hsin_ne : Real.sin (q 0) ≠ 0 := hsin_pos.ne'
  have hk1 : revolutionK1 Real.cos Real.sin (q 0) = 1 := by
    have hdcos : deriv Real.cos = fun x ↦ -Real.sin x := funext fun _ ↦ Real.deriv_cos
    rw [revolutionK1_def, Real.deriv_sin, hdcos, deriv.fun_neg, Real.deriv_sin]
    linear_combination Real.cos_sq_add_sin_sq (q 0)
  have hk2 : revolutionK2 Real.cos Real.sin (q 0) = 1 := by
    rw [revolutionK2_def, Real.deriv_sin, div_self hcos_ne]
  refine ⟨rfl, ?_, hk1, hk2, ?_, ?_⟩
  · ext m; fin_cases m <;>
      simp [revolutionNormal_apply, unitHemisphereNormal_apply, unitHemisphereSurf_apply,
        Real.deriv_sin, Real.deriv_cos]
  · ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, revolutionCaustic1_apply,
        hemisphereCaustic2_apply, hk1, Real.deriv_sin, Real.deriv_cos, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · linear_combination -Real.cos (q 0) * Real.cos (q 1) * Real.cos_sq_add_sin_sq (q 0)
    · linear_combination -Real.cos (q 0) * Real.sin (q 1) * Real.cos_sq_add_sin_sq (q 0)
    · linear_combination -(Real.sin (q 0) / 2) * Real.cos_sq_add_sin_sq (q 0)
  · ext m; fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, revolutionCaustic2_apply,
        hemisphereCaustic1_apply, Real.deriv_sin, Real.deriv_cos, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    field_simp [hcos_ne, hsin_ne]
    linear_combination Real.cos_sq_add_sin_sq (q 0)

end RevolutionSurface
end
end Papers.arxiv_2501_15015

module

public import Papers.arxiv_2501_15015.FlatFront

/-!
# Caustics of Reflected Spherical Wave Fronts (`arXiv:2501.15015v1`, Section 2)

Extrinsic differential geometry, shifted virtual Weingarten operator, characteristic quadratic,
reflected caustic parameterization, and the centered unit sphere benchmark for a spherical incident
wave front emitted from a point source at the origin and reflected by an oriented regular mirror
surface in Euclidean $3$-space, following Section 2 of Alexander Yampolsky and Oleksandr Fursenko,
*Caustics of wave fronts reflected by a surface* (`arXiv:2501.15015v1`).

## Main declarations

* **Spherical incident rays and reflected wave fronts**:
  `Papers.arxiv_2501_15015.sphericalIncidentDir`,
  `Papers.arxiv_2501_15015.norm_sphericalIncidentDir`,
  `Papers.arxiv_2501_15015.paramTangent_sphericalIncidentDir`,
  `Papers.arxiv_2501_15015.sphericalReflectedDir`,
  `Papers.arxiv_2501_15015.norm_sphericalReflectedDir`,
  `Papers.arxiv_2501_15015.paramTangent_sphericalReflectedDir`,
  `Papers.arxiv_2501_15015.inner_fderiv_sphericalReflectedDir_self`,
  `Papers.arxiv_2501_15015.inner_paramTangent_sphericalReflectedDir`,
  `Papers.arxiv_2501_15015.sphericalPathAfterReflection`,
  `Papers.arxiv_2501_15015.sphericalPathAfterReflection_self`,
  `Papers.arxiv_2501_15015.fderiv_sphericalPathAfterReflection`,
  `Papers.arxiv_2501_15015.sphericalReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.inner_fderiv_sphericalReflectedFront_dir`,
  `Papers.arxiv_2501_15015.tripleProduct3_fderiv_sphericalReflectedFront`,
  `Papers.arxiv_2501_15015.IsFrontalOn.sphericalReflectedFront`.
* **Spherical virtual forms, shifted Weingarten matrix, and reflected caustics**:
  `Papers.arxiv_2501_15015.sphericalVirtualFirstFundForm`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.sphericalVirtualFirstFundForm_det`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.sphericalVirtualFirstFundForm_posDef`,
  `Papers.arxiv_2501_15015.sphericalVirtualSecondFundForm`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.neg_inner_paramTangent_sphericalReflectedDir`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.firstFundForm_sphericalReflectedFront_initial`,
  `IsRegularFrontalAt.orientedSecondFundForm_sphericalReflectedFront_initial`,
  `Papers.arxiv_2501_15015.sphericalVirtualWeingarten`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.sphericalVirtualWeingarten_eq_sub`,
  `Papers.arxiv_2501_15015.sphericalCausticQuadratic`,
  `Papers.arxiv_2501_15015.sphericalCausticQuadratic_eq_flatCausticQuadratic`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.det_sphericalVirtualWeingarten_sub_smul`,
  `Papers.arxiv_2501_15015.frontalFocalSet_sphericalReflectedFront_pencil`,
  `Papers.arxiv_2501_15015.frontalFocalSet_sphericalReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor`,
  `IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor_ne_zero`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_zero_left`,
  `Papers.arxiv_2501_15015.exists_sphericalReflectedCaustics`,
  `Papers.arxiv_2501_15015.exists_sphericalReflectedCaustics_of_neg_inner`.
* **Centered unit sphere caustic benchmark and intended-domain witness**:
  `Papers.arxiv_2501_15015.sphericalCenteredUnitSphere_invariants`,
  `Papers.arxiv_2501_15015.sphericalCenteredUnitSphere_quadratic`,
  `Papers.arxiv_2501_15015.sphericalCenteredUnitSphere_focalSet`,
  `Papers.arxiv_2501_15015.sphericalFocalSet_centeredHemisphere_witness`.

## Source correspondence

Section 2 of `CanacausticofSurface.tex` (`arXiv:2501.15015v1`,
lines 293--345):
* Spherical incident direction $\mathbf{a} = \mathbf{r} / |\mathbf{r}|$, reflected ray field
  $\mathbf{b} = \mathbf{a} - 2(\mathbf{a}, \mathbf{n})\mathbf{n}$, optical path length
  $\lambda = L - |\mathbf{r}|$, and reflected front $\boldsymbol\rho = \mathbf{r} + \lambda
  \mathbf{b}$ (lines 294--309): `Papers.arxiv_2501_15015.sphericalIncidentDir`,
  `Papers.arxiv_2501_15015.sphericalReflectedDir`,
  `Papers.arxiv_2501_15015.sphericalPathAfterReflection`,
  `Papers.arxiv_2501_15015.sphericalReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.inner_fderiv_sphericalReflectedFront_dir`,
  `Papers.arxiv_2501_15015.tripleProduct3_fderiv_sphericalReflectedFront`, and
  `Papers.arxiv_2501_15015.IsFrontalOn.sphericalReflectedFront`.
* Equation (2.1), shifted Weingarten matrix $W^* = A^* - r^{-1} E$, Equation (2.2), and
  Theorem 2.1 (lines 295--327): `Papers.arxiv_2501_15015.sphericalVirtualFirstFundForm`,
  `Papers.arxiv_2501_15015.sphericalVirtualSecondFundForm`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.neg_inner_paramTangent_sphericalReflectedDir`,
  `Papers.arxiv_2501_15015.sphericalVirtualWeingarten`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.sphericalVirtualWeingarten_eq_sub`,
  `Papers.arxiv_2501_15015.sphericalCausticQuadratic`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.det_sphericalVirtualWeingarten_sub_smul`,
  `Papers.arxiv_2501_15015.frontalFocalSet_sphericalReflectedFront`,
  `IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor`, and
  `Papers.arxiv_2501_15015.exists_sphericalReflectedCaustics`.
* Example 2.2 (centered unit sphere with point source at the origin, lines 329--335):
  `Papers.arxiv_2501_15015.sphericalCenteredUnitSphere_invariants`,
  `Papers.arxiv_2501_15015.sphericalCenteredUnitSphere_quadratic`,
  `Papers.arxiv_2501_15015.sphericalCenteredUnitSphere_focalSet`, and
  `Papers.arxiv_2501_15015.sphericalFocalSet_centeredHemisphere_witness`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix ParametricSurface Set Topology WaveFront WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_15015
noncomputable section
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Spherical incident wave front from a point source at the origin -/
section SphericalIncidentAndReflectedFront

/-- Radial incident ray direction $\mathbf{a}(q) = \|\mathbf{r}(q)\|^{-1} \mathbf{r}(q)$ emitted
from a point source at the origin toward the surface point `r q`. -/
def sphericalIncidentDir (r : ℝ² → ℝ³) (q : ℝ²) : ℝ³ := ‖r q‖⁻¹ • r q
/-- Definitional unfolding of `WaveFront.sphericalIncidentDir`. -/
theorem sphericalIncidentDir_def (r : ℝ² → ℝ³) :
    sphericalIncidentDir r = fun q ↦ ‖r q‖⁻¹ • r q := rfl
@[simp, grind =] theorem sphericalIncidentDir_apply (r : ℝ² → ℝ³) (q : ℝ²) :
    sphericalIncidentDir r q = ‖r q‖⁻¹ • r q := rfl

/-- At any surface point `r p ≠ 0` away from the origin, `sphericalIncidentDir r p` is a unit
vector. -/
theorem norm_sphericalIncidentDir {r : ℝ² → ℝ³} {p : ℝ²} (hrp : r p ≠ 0) :
    ‖sphericalIncidentDir r p‖ = 1 := by
  rw [sphericalIncidentDir_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrp)]

private lemma hasFDerivAt_sphericalNorm {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) :
    HasFDerivAt (fun q ↦ ‖r q‖) ((innerSL ℝ (sphericalIncidentDir r p)).comp (fderiv ℝ r p)) p := by
  have hnorm : DifferentiableAt ℝ (fun q ↦ ‖r q‖) p := hr.norm ℝ hrp
  have hd1 : HasFDerivAt (fun q ↦ ‖r q‖ ^ 2)
      ((2 • ‖r p‖ ^ (2 - 1)) • fderiv ℝ (fun q ↦ ‖r q‖) p) p := hnorm.hasFDerivAt.pow 2
  have hd2 : HasFDerivAt (fun q ↦ ‖r q‖ ^ 2)
      (2 • (innerSL ℝ (r p)).comp (fderiv ℝ r p)) p := hr.hasFDerivAt.norm_sq
  have heq : fderiv ℝ (fun q ↦ ‖r q‖) p =
      (innerSL ℝ (sphericalIncidentDir r p)).comp (fderiv ℝ r p) := by
    ext v; have hv := DFunLike.congr_fun (hd1.unique hd2) v
    simp only [Nat.reduceSub, pow_one, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, sphericalIncidentDir_apply,
      real_inner_smul_left] at hv ⊢
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hrp))
    calc
      2 * ‖r p‖ * fderiv ℝ (fun q ↦ ‖r q‖) p v = 2 * inner ℝ (r p) (fderiv ℝ r p v) := hv
      _ = 2 * ‖r p‖ * (‖r p‖⁻¹ * inner ℝ (r p) (fderiv ℝ r p v)) := by
        field_simp [norm_ne_zero_iff.mpr hrp]
  exact heq ▸ hnorm.hasFDerivAt
private lemma hasFDerivAt_sphericalIncidentDir {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) :
    HasFDerivAt (sphericalIncidentDir r)
      (‖r p‖⁻¹ • fderiv ℝ r p +
        ((-(‖r p‖ ^ 2)⁻¹) •
          ((innerSL ℝ (sphericalIncidentDir r p)).comp (fderiv ℝ r p))).smulRight (r p)) p :=
  ((hasDerivAt_inv (norm_ne_zero_iff.mpr hrp)).comp_hasFDerivAt p
    (hasFDerivAt_sphericalNorm hr hrp)).smul hr.hasFDerivAt
private lemma differentiableAt_sphericalIncidentDir {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) :
    DifferentiableAt ℝ (sphericalIncidentDir r) p :=
  (hasFDerivAt_sphericalIncidentDir hr hrp).differentiableAt
private lemma contDiffAt_sphericalIncidentDir {r : ℝ² → ℝ³} {p : ℝ²} {m : WithTop ℕ∞}
    (hr : ContDiffAt ℝ m r p) (hrp : r p ≠ 0) :
    ContDiffAt ℝ m (sphericalIncidentDir r) p :=
  ((hr.norm ℝ hrp).inv (norm_ne_zero_iff.mpr hrp)).smul hr

/-- Coordinate derivative $\partial_j \mathbf{a}(p) = \|\mathbf{r}(p)\|^{-1}
(\partial_j \mathbf{r}(p) - \langle \partial_j \mathbf{r}(p), \mathbf{a}(p) \rangle \mathbf{a}(p))$
of `sphericalIncidentDir` away from the origin. -/
theorem paramTangent_sphericalIncidentDir {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (j : Fin 2) :
    paramTangent (sphericalIncidentDir r) p j =
      ‖r p‖⁻¹ • tangentialProj (sphericalIncidentDir r p) (paramTangent r p j) := by
  have ha_smul :
      inner ℝ (paramTangent r p j) (sphericalIncidentDir r p) • sphericalIncidentDir r p =
        (inner ℝ (paramTangent r p j) (sphericalIncidentDir r p) * ‖r p‖⁻¹) • r p := by
    nth_rw 2 [sphericalIncidentDir_apply]; rw [smul_smul]
  rw [paramTangent_def, (hasFDerivAt_sphericalIncidentDir hr hrp).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, ← paramTangent_def,
    tangentialProj_def]
  rw [ha_smul, smul_sub, smul_smul, real_inner_comm (sphericalIncidentDir r p), sub_eq_add_neg,
    ← neg_smul]
  congr 2; field_simp [norm_ne_zero_iff.mpr hrp]

/-- Reflected ray direction field $\mathbf{b}(q) = \mathbf{a}(q) - 2 \langle \mathbf{a}(q),
\mathbf{n}(q) \rangle \mathbf{n}(q)$ for a spherical incident front from the origin reflected by
`(r, n)`. -/
def sphericalReflectedDir (r n : ℝ² → ℝ³) (q : ℝ²) : ℝ³ :=
  reflectedRayVec (n q) (sphericalIncidentDir r q)
/-- Definitional unfolding of `WaveFront.sphericalReflectedDir`. -/
theorem sphericalReflectedDir_def (r n : ℝ² → ℝ³) :
    sphericalReflectedDir r n = fun q ↦ reflectedRayVec (n q) (sphericalIncidentDir r q) := rfl
@[simp, grind =] theorem sphericalReflectedDir_apply (r n : ℝ² → ℝ³) (q : ℝ²) :
    sphericalReflectedDir r n q = reflectedRayVec (n q) (sphericalIncidentDir r q) := rfl

/-- At any point where `r p ≠ 0` and `‖n p‖ = 1`, `sphericalReflectedDir r n p` is a unit vector. -/
theorem norm_sphericalReflectedDir {r n : ℝ² → ℝ³} {p : ℝ²}
    (hrp : r p ≠ 0) (hn : ‖n p‖ = 1) : ‖sphericalReflectedDir r n p‖ = 1 := by
  rw [sphericalReflectedDir_apply, norm_reflectedRayVec hn, norm_sphericalIncidentDir hrp]
private lemma differentiableAt_sphericalReflectedDir {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (hn : DifferentiableAt ℝ n p) :
    DifferentiableAt ℝ (sphericalReflectedDir r n) p := by
  have ha : DifferentiableAt ℝ (sphericalIncidentDir r) p :=
    differentiableAt_sphericalIncidentDir hr hrp
  rw [show sphericalReflectedDir r n =
      fun q ↦ sphericalIncidentDir r q - (2 * inner ℝ (sphericalIncidentDir r q) (n q)) • n q from
    funext fun q ↦ by rw [sphericalReflectedDir_apply, reflectedRayVec_def]]
  exact ha.sub (((differentiableAt_const 2).mul (ha.inner ℝ hn)).smul hn)
private lemma contDiffAt_sphericalReflectedDir {r n : ℝ² → ℝ³} {p : ℝ²} {m : WithTop ℕ∞}
    (hr : ContDiffAt ℝ m r p) (hrp : r p ≠ 0) (hn : ContDiffAt ℝ m n p) :
    ContDiffAt ℝ m (sphericalReflectedDir r n) p := by
  have ha : ContDiffAt ℝ m (sphericalIncidentDir r) p := contDiffAt_sphericalIncidentDir hr hrp
  rw [show sphericalReflectedDir r n =
      fun q ↦ sphericalIncidentDir r q - (2 * inner ℝ (sphericalIncidentDir r q) (n q)) • n q from
    funext fun q ↦ by rw [sphericalReflectedDir_apply, reflectedRayVec_def]]
  exact ha.sub ((contDiffAt_const.mul (ha.inner ℝ hn)).smul hn)

/-- Coordinate tangent derivative $\partial_j \mathbf{b}(p)$ of `sphericalReflectedDir` away from
the origin. -/
theorem paramTangent_sphericalReflectedDir {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (hn : DifferentiableAt ℝ n p) (j : Fin 2) :
    paramTangent (sphericalReflectedDir r n) p j =
      paramTangent (sphericalIncidentDir r) p j -
        (2 * (inner ℝ (paramTangent (sphericalIncidentDir r) p j) (n p) +
          inner ℝ (sphericalIncidentDir r p) (paramTangent n p j))) • n p -
        (2 * inner ℝ (sphericalIncidentDir r p) (n p)) • paramTangent n p j := by
  let a := sphericalIncidentDir r
  have ha : DifferentiableAt ℝ a p := differentiableAt_sphericalIncidentDir hr hrp
  have hin : HasFDerivAt (fun q ↦ inner ℝ (a q) (n q))
      ((fderivInnerCLM ℝ (a p, n p)).comp (fderiv ℝ a p |>.prod (fderiv ℝ n p))) p :=
    ha.hasFDerivAt.inner ℝ hn.hasFDerivAt
  have hb : HasFDerivAt (sphericalReflectedDir r n)
      (fderiv ℝ a p - ((2 * inner ℝ (a p) (n p)) • fderiv ℝ n p +
        ((2 : ℝ) • ((fderivInnerCLM ℝ (a p, n p)).comp
          (fderiv ℝ a p |>.prod (fderiv ℝ n p)))).smulRight (n p))) p := by
    rw [show sphericalReflectedDir r n = fun q ↦ a q - (2 * inner ℝ (a q) (n q)) • n q from
      funext fun q ↦ by rw [sphericalReflectedDir_apply, reflectedRayVec_def]]
    exact ha.hasFDerivAt.sub ((hin.const_mul 2).smul hn.hasFDerivAt)
  rw [paramTangent_def, hb.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ← paramTangent_def, a]
  rw [real_inner_comm (n p) (paramTangent (sphericalIncidentDir r) p j)]; module

/-- When `r` is nonzero and `n` has unit norm near `p`, the Fréchet derivative of
`sphericalReflectedDir r n` at `p` is orthogonal to `sphericalReflectedDir r n p`. -/
theorem inner_fderiv_sphericalReflectedDir_self {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr_ne : ∀ᶠ q in 𝓝 p, r q ≠ 0) (hnorm : ∀ᶠ q in 𝓝 p, ‖n q‖ = 1) (v : ℝ²) :
    inner ℝ (fderiv ℝ (sphericalReflectedDir r n) p v) (sphericalReflectedDir r n p) = 0 := by
  by_cases hb : DifferentiableAt ℝ (sphericalReflectedDir r n) p
  · have hev : (fun q ↦ inner ℝ (sphericalReflectedDir r n q) (sphericalReflectedDir r n q))
        =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
      (hr_ne.and hnorm).mono fun q ⟨hrq, hnq⟩ ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq, norm_sphericalReflectedDir hrq hnq, one_pow]
    have h0 : fderiv ℝ
        (fun q ↦ inner ℝ (sphericalReflectedDir r n q) (sphericalReflectedDir r n q)) p v = 0 := by
      rw [hev.fderiv_eq]; simp
    rw [(hb.hasFDerivAt.inner ℝ hb.hasFDerivAt).fderiv] at h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at h0
    rw [real_inner_comm _ (sphericalReflectedDir r n p)] at h0; linarith
  · rw [fderiv_zero_of_not_differentiableAt hb]; simp

/-- Along any coordinate tangent vector orthogonal to `n p`, the inner product with
`sphericalReflectedDir r n p` agrees with the inner product with `sphericalIncidentDir r p`. -/
theorem inner_paramTangent_sphericalReflectedDir {r n : ℝ² → ℝ³} {p : ℝ²} {i : Fin 2}
    (horth : inner ℝ (paramTangent r p i) (n p) = 0) :
    inner ℝ (paramTangent r p i) (sphericalReflectedDir r n p) =
      inner ℝ (paramTangent r p i) (sphericalIncidentDir r p) := by
  rw [sphericalReflectedDir_apply, ← flatReflectedDir_apply,
    inner_paramTangent_flatReflectedDir horth]

/-- Signed optical path length $\lambda(q) = L - \|\mathbf{r}(q)\|$ after reflection of a spherical
incident wave front of total path parameter `L` emitted from the origin. -/
def sphericalPathAfterReflection (r : ℝ² → ℝ³) (L : ℝ) (q : ℝ²) : ℝ := L - ‖r q‖
/-- Definitional unfolding of `WaveFront.sphericalPathAfterReflection`. -/
theorem sphericalPathAfterReflection_def (r : ℝ² → ℝ³) (L : ℝ) :
    sphericalPathAfterReflection r L = fun q ↦ L - ‖r q‖ := rfl
@[simp, grind =] theorem sphericalPathAfterReflection_apply (r : ℝ² → ℝ³) (L : ℝ) (q : ℝ²) :
    sphericalPathAfterReflection r L q = L - ‖r q‖ := rfl
/-- At `L = ‖r p‖`, the post-reflection optical path length vanishes at `p`. -/
theorem sphericalPathAfterReflection_self (r : ℝ² → ℝ³) (p : ℝ²) :
    sphericalPathAfterReflection r ‖r p‖ p = 0 := sub_self _
private lemma hasFDerivAt_sphericalPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (L : ℝ) :
    HasFDerivAt (sphericalPathAfterReflection r L)
      (0 - (innerSL ℝ (sphericalIncidentDir r p)).comp (fderiv ℝ r p)) p :=
  (hasFDerivAt_const L p).sub (hasFDerivAt_sphericalNorm hr hrp)
private lemma differentiableAt_sphericalPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (L : ℝ) :
    DifferentiableAt ℝ (sphericalPathAfterReflection r L) p :=
  (hasFDerivAt_sphericalPathAfterReflection hr hrp L).differentiableAt
private lemma contDiffAt_sphericalPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²} {m : WithTop ℕ∞}
    (hr : ContDiffAt ℝ m r p) (hrp : r p ≠ 0) (L : ℝ) :
    ContDiffAt ℝ m (sphericalPathAfterReflection r L) p := contDiffAt_const.sub (hr.norm ℝ hrp)

/-- Fréchet derivative $d\lambda_p(v) = -\langle d\mathbf{r}_p(v), \mathbf{a}(p) \rangle$ of
`sphericalPathAfterReflection` away from the origin. -/
theorem fderiv_sphericalPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (L : ℝ) (v : ℝ²) :
    fderiv ℝ (sphericalPathAfterReflection r L) p v =
      -inner ℝ (fderiv ℝ r p v) (sphericalIncidentDir r p) := by
  rw [(hasFDerivAt_sphericalPathAfterReflection hr hrp L).fderiv, sub_apply, zero_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_sub, real_inner_comm]

/-- Parametric equation $\boldsymbol\rho(q) = \mathbf{r}(q) + (L - \|\mathbf{r}(q)\|)
\mathbf{b}(q)$ of the wave front reflected from `(r, n)` for a spherical incident front emitted
from the origin with total path parameter `L`. -/
def sphericalReflectedFront (r n : ℝ² → ℝ³) (L : ℝ) (q : ℝ²) : ℝ³ :=
  r q + sphericalPathAfterReflection r L q • sphericalReflectedDir r n q
/-- Definitional unfolding of `WaveFront.sphericalReflectedFront`. -/
theorem sphericalReflectedFront_def (r n : ℝ² → ℝ³) (L : ℝ) :
    sphericalReflectedFront r n L =
      fun q ↦ r q + sphericalPathAfterReflection r L q • sphericalReflectedDir r n q := rfl
@[simp, grind =] theorem sphericalReflectedFront_apply (r n : ℝ² → ℝ³) (L : ℝ) (q : ℝ²) :
    sphericalReflectedFront r n L q =
      r q + sphericalPathAfterReflection r L q • sphericalReflectedDir r n q := rfl
private lemma eikonal_sphericalPathAfterReflection {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0)
    (horth : inner ℝ (partialU r p) (n p) = 0 ∧ inner ℝ (partialV r p) (n p) = 0)
    (L : ℝ) (v : ℝ²) :
    fderiv ℝ (sphericalPathAfterReflection r L) p v =
      -inner ℝ (fderiv ℝ r p v) (sphericalReflectedDir r n p) := by
  rw [fderiv_sphericalPathAfterReflection hr hrp, fderiv_eq_partialU_add_partialV,
    inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, partialU_eq_paramTangent,
    partialV_eq_paramTangent,
    inner_paramTangent_sphericalReflectedDir (by rw [← partialU_eq_paramTangent]; exact horth.1),
    inner_paramTangent_sphericalReflectedDir (by rw [← partialV_eq_paramTangent]; exact horth.2)]
private lemma inner_fderiv_sphericalReflectedFront_dir_of_ortho {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (hn : DifferentiableAt ℝ n p)
    (hnorm : ∀ᶠ q in 𝓝 p, ‖n q‖ = 1)
    (horth : inner ℝ (partialU r p) (n p) = 0 ∧ inner ℝ (partialV r p) (n p) = 0)
    (L : ℝ) (v : ℝ²) :
    inner ℝ (fderiv ℝ (sphericalReflectedFront r n L) p v) (sphericalReflectedDir r n p) = 0 := by
  rw [sphericalReflectedFront_def]
  exact inner_fderiv_eikonal_offset hr (differentiableAt_sphericalReflectedDir hr hrp hn)
    (differentiableAt_sphericalPathAfterReflection hr hrp L)
    (norm_sphericalReflectedDir hrp hnorm.self_of_nhds)
    (inner_fderiv_sphericalReflectedDir_self (hr.continuousAt.eventually_ne hrp) hnorm)
    (eikonal_sphericalPathAfterReflection hr hrp horth L) v

/-- At an oriented regular frontal point with `r p ≠ 0`, the reflected ray field
`sphericalReflectedDir r n` is orthogonal to every tangent vector of
`sphericalReflectedFront r n L`. -/
theorem IsRegularFrontalAt.inner_fderiv_sphericalReflectedFront_dir
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0) (L : ℝ) (v : ℝ²) :
    inner ℝ (fderiv ℝ (sphericalReflectedFront r n L) p v) (sphericalReflectedDir r n p) = 0 :=
  inner_fderiv_sphericalReflectedFront_dir_of_ortho
    (h.contDiffAt_surface.differentiableAt (by norm_num)) hrp
    (h.contDiffAt_normal.differentiableAt one_ne_zero)
    (h.eventually_ortho.mono fun _ hq ↦ hq.1) h.eventually_ortho.self_of_nhds.2 L v

/-- Striction / principal-direction triple-product invariance
$\langle \partial_X \boldsymbol\rho \times \partial_X \mathbf{b}, \mathbf{b} \rangle =
\langle \partial_X \mathbf{r} \times \partial_X \mathbf{b}, \mathbf{b} \rangle$ for
`sphericalReflectedFront`, independent of the optical path parameter `L`. -/
theorem tripleProduct3_fderiv_sphericalReflectedFront {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (hn : DifferentiableAt ℝ n p) (L : ℝ) (X : ℝ²) :
    tripleProduct3 (fderiv ℝ (sphericalReflectedFront r n L) p X)
        (fderiv ℝ (sphericalReflectedDir r n) p X) (sphericalReflectedDir r n p) =
      tripleProduct3 (fderiv ℝ r p X) (fderiv ℝ (sphericalReflectedDir r n) p X)
        (sphericalReflectedDir r n p) := by
  rw [sphericalReflectedFront_def]
  exact tripleProduct3_fderiv_offset hr (differentiableAt_sphericalReflectedDir hr hrp hn)
    (differentiableAt_sphericalPathAfterReflection hr hrp L) X

/-- If `(r, n)` is a smooth frontal on an open set `U` missing the origin (`∀ q ∈ U, r q ≠ 0`),
then `(sphericalReflectedFront r n L, sphericalReflectedDir r n)` is a smooth frontal on `U` for
every path parameter `L`. -/
theorem IsFrontalOn.sphericalReflectedFront {r n : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn r n U) (hrU : ∀ q ∈ U, r q ≠ 0) (L : ℝ) :
    IsFrontalOn (Papers.arxiv_2501_15015.sphericalReflectedFront r n L)
      (sphericalReflectedDir r n) U := by
  have hr_norm_cd : ContDiffOn ℝ ∞ (fun q ↦ ‖r q‖) U := hf.contDiffOn_front.norm ℝ hrU
  have ha_cd : ContDiffOn ℝ ∞ (sphericalIncidentDir r) U :=
    (hr_norm_cd.inv fun q hq ↦ norm_ne_zero_iff.mpr (hrU q hq)).smul hf.contDiffOn_front
  have hb_cd : ContDiffOn ℝ ∞ (sphericalReflectedDir r n) U := by
    rw [show sphericalReflectedDir r n =
        fun q ↦ sphericalIncidentDir r q - (2 * inner ℝ (sphericalIncidentDir r q) (n q)) • n q from
      funext fun q ↦ by rw [sphericalReflectedDir_apply, reflectedRayVec_def]]
    exact ha_cd.sub
      ((contDiffOn_const.mul (ha_cd.inner ℝ hf.contDiffOn_normal)).smul hf.contDiffOn_normal)
  have hlam_cd : ContDiffOn ℝ ∞ (sphericalPathAfterReflection r L) U :=
    contDiffOn_const.sub hr_norm_cd
  refine ⟨hf.isOpen, hf.contDiffOn_front.add (hlam_cd.smul hb_cd), hb_cd, fun q hq ↦ ?_⟩
  have hmem : U ∈ 𝓝 q := hf.isOpen.mem_nhds hq
  have hrq : DifferentiableAt ℝ r q :=
    (hf.contDiffOn_front.contDiffAt hmem).differentiableAt (by simp)
  have hnq : DifferentiableAt ℝ n q :=
    (hf.contDiffOn_normal.contDiffAt hmem).differentiableAt (by simp)
  have hnorm : ∀ᶠ z in 𝓝 q, ‖n z‖ = 1 :=
    eventually_of_mem hmem fun _ hz ↦ hf.norm_normal_eq_one hz
  have horth : inner ℝ (partialU r q) (n q) = 0 ∧ inner ℝ (partialV r q) (n q) = 0 :=
    ⟨hf.inner_partialU_normal hq, hf.inner_partialV_normal hq⟩
  refine ⟨norm_sphericalReflectedDir (hrU q hq) (hf.norm_normal_eq_one hq), ?_, ?_⟩
  · rw [partialU_def]
    exact inner_fderiv_sphericalReflectedFront_dir_of_ortho hrq (hrU q hq) hnq hnorm horth L _
  · rw [partialV_def]
    exact inner_fderiv_sphericalReflectedFront_dir_of_ortho hrq (hrU q hq) hnq hnorm horth L _

end SphericalIncidentAndReflectedFront

/-! ### 2. Spherical virtual forms, shifted Weingarten matrix, and reflected caustics -/
section SphericalVirtualFormsAndCaustics

/-- Spherical virtual first fundamental form matrix
$g_{ij}^*(p) = g_{ij}(p) - \langle \partial_i \mathbf{r}(p), \mathbf{a}(p) \rangle
\langle \partial_j \mathbf{r}(p), \mathbf{a}(p) \rangle$ with
$\mathbf{a}(p) = \|\mathbf{r}(p)\|^{-1} \mathbf{r}(p)$. -/
def sphericalVirtualFirstFundForm (r : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  virtualFirstFundForm r (sphericalIncidentDir r p) p
/-- Definitional unfolding of `WaveFront.sphericalVirtualFirstFundForm`. -/
theorem sphericalVirtualFirstFundForm_def (r : ℝ² → ℝ³) (p : ℝ²) :
    sphericalVirtualFirstFundForm r p = virtualFirstFundForm r (sphericalIncidentDir r p) p := rfl
@[simp, grind =] theorem sphericalVirtualFirstFundForm_apply
    (r : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    sphericalVirtualFirstFundForm r p i j =
      firstFundForm r p i j -
        inner ℝ (paramTangent r p i) (sphericalIncidentDir r p) *
          inner ℝ (paramTangent r p j) (sphericalIncidentDir r p) := rfl

/-- Symmetry of `WaveFront.sphericalVirtualFirstFundForm`. -/
theorem sphericalVirtualFirstFundForm_isSymm (r : ℝ² → ℝ³) (p : ℝ²) :
    (sphericalVirtualFirstFundForm r p).IsSymm :=
  virtualFirstFundForm_isSymm r (sphericalIncidentDir r p) p

/-- Determinant identity $\det g^*(p) = \det g(p) \cdot \langle \mathbf{a}(p), \mathbf{n}(p)
\rangle^2$ for `sphericalVirtualFirstFundForm` at an oriented regular frontal point with
`r p ≠ 0`. -/
theorem IsRegularFrontalAt.sphericalVirtualFirstFundForm_det
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0) :
    (sphericalVirtualFirstFundForm r p).det =
      (firstFundForm r p).det * inner ℝ (sphericalIncidentDir r p) (n p) ^ 2 := by
  rw [sphericalVirtualFirstFundForm_def]
  exact IsRegularFrontalAt.virtualFirstFundForm_det h (norm_sphericalIncidentDir hrp)

/-- Under `r p ≠ 0` and non-grazing incidence `inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0`,
`sphericalVirtualFirstFundForm r p` is positive definite at an oriented regular frontal point. -/
theorem IsRegularFrontalAt.sphericalVirtualFirstFundForm_posDef
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) :
    (sphericalVirtualFirstFundForm r p).PosDef := by
  rw [sphericalVirtualFirstFundForm_def]
  exact IsRegularFrontalAt.virtualFirstFundForm_posDef h (norm_sphericalIncidentDir hrp) han

/-- Spherical virtual second fundamental form matrix
$B_{ij}^*(p) = -2 \langle \mathbf{a}(p), \mathbf{n}(p) \rangle B_{ij}(p) -
\|\mathbf{r}(p)\|^{-1} g_{ij}^*(p)$ for a spherical incident front from the origin. -/
def sphericalVirtualSecondFundForm (r n : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  flatVirtualSecondFundForm r n (sphericalIncidentDir r p) p -
    ‖r p‖⁻¹ • sphericalVirtualFirstFundForm r p
/-- Definitional unfolding of `WaveFront.sphericalVirtualSecondFundForm`. -/
theorem sphericalVirtualSecondFundForm_def (r n : ℝ² → ℝ³) (p : ℝ²) :
    sphericalVirtualSecondFundForm r n p =
      flatVirtualSecondFundForm r n (sphericalIncidentDir r p) p -
        ‖r p‖⁻¹ • sphericalVirtualFirstFundForm r p := rfl
@[simp, grind =] theorem sphericalVirtualSecondFundForm_apply
    (r n : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    sphericalVirtualSecondFundForm r n p i j =
      flatVirtualSecondFundForm r n (sphericalIncidentDir r p) p i j -
        ‖r p‖⁻¹ * sphericalVirtualFirstFundForm r p i j := rfl

/-- Symmetry of `WaveFront.sphericalVirtualSecondFundForm` at any $C^2$ surface point. -/
theorem sphericalVirtualSecondFundForm_isSymm {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : ContDiffAt ℝ 2 r p) (n : ℝ² → ℝ³) : (sphericalVirtualSecondFundForm r n p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sphericalVirtualSecondFundForm_apply,
    (flatVirtualSecondFundForm_isSymm hr n (sphericalIncidentDir r p)).apply i j,
    (sphericalVirtualFirstFundForm_isSymm r p).apply i j]

/-- Bilinear Weingarten pairing identity $-\langle \partial_i \mathbf{r}(p),
\partial_j \mathbf{b}(p) \rangle = -2 \langle \mathbf{a}(p), \mathbf{n}(p) \rangle B_{ij}(p) -
\|\mathbf{r}(p)\|^{-1} g_{ij}^*(p)$ at an oriented regular frontal point away from the origin. -/
theorem IsRegularFrontalAt.neg_inner_paramTangent_sphericalReflectedDir
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0) (i j : Fin 2) :
    -inner ℝ (paramTangent r p i) (paramTangent (sphericalReflectedDir r n) p j) =
      sphericalVirtualSecondFundForm r n p i j := by
  have hr : DifferentiableAt ℝ r p := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hn : DifferentiableAt ℝ n p := h.contDiffAt_normal.differentiableAt one_ne_zero
  rw [sphericalVirtualSecondFundForm_apply, flatVirtualSecondFundForm_apply,
    sphericalVirtualFirstFundForm_apply, firstFundForm_apply,
    h.orientedSecondFundForm_apply_eq_neg_inner i j,
    paramTangent_sphericalReflectedDir hr hrp hn j,
    paramTangent_sphericalIncidentDir hr hrp j, tangentialProj_def,
    inner_sub_right, inner_sub_right, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h.inner_paramTangent_normal i]
  ring
private lemma paramTangent_sphericalReflectedFront {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hrp : r p ≠ 0) (hn : DifferentiableAt ℝ n p)
    (L : ℝ) (i : Fin 2) :
    paramTangent (sphericalReflectedFront r n L) p i =
      paramTangent r p i -
        inner ℝ (paramTangent r p i) (sphericalIncidentDir r p) • sphericalReflectedDir r n p +
        sphericalPathAfterReflection r L p • paramTangent (sphericalReflectedDir r n) p i := by
  have hd : HasFDerivAt (sphericalReflectedFront r n L)
      (fderiv ℝ r p +
        (sphericalPathAfterReflection r L p • fderiv ℝ (sphericalReflectedDir r n) p +
          (fderiv ℝ (sphericalPathAfterReflection r L) p).smulRight
            (sphericalReflectedDir r n p))) p :=
    hr.hasFDerivAt.add
      ((differentiableAt_sphericalPathAfterReflection hr hrp L).hasFDerivAt.smul
        (differentiableAt_sphericalReflectedDir hr hrp hn).hasFDerivAt)
  rw [paramTangent_def, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_sphericalPathAfterReflection hr hrp, ← paramTangent_def]
  module
/-- At the initial reflection parameter $L = \|\mathbf{r}(p)\|$ where $\lambda(p) = 0$, the first
fundamental form of `sphericalReflectedFront` agrees with `sphericalVirtualFirstFundForm r p`. -/
theorem IsRegularFrontalAt.firstFundForm_sphericalReflectedFront_initial
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0) :
    firstFundForm (sphericalReflectedFront r n ‖r p‖) p = sphericalVirtualFirstFundForm r p := by
  have hr : DifferentiableAt ℝ r p := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hn : DifferentiableAt ℝ n p := h.contDiffAt_normal.differentiableAt one_ne_zero
  have hb_norm : inner ℝ (sphericalReflectedDir r n p) (sphericalReflectedDir r n p) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_sphericalReflectedDir hrp h.norm_normal, one_pow]
  have hrb : ∀ k : Fin 2, inner ℝ (paramTangent r p k) (sphericalReflectedDir r n p) =
      inner ℝ (paramTangent r p k) (sphericalIncidentDir r p) :=
    fun k ↦ inner_paramTangent_sphericalReflectedDir (h.inner_paramTangent_normal k)
  have hrb' : ∀ k : Fin 2, inner ℝ (sphericalReflectedDir r n p) (paramTangent r p k) =
      inner ℝ (paramTangent r p k) (sphericalIncidentDir r p) :=
    fun k ↦ by rw [real_inner_comm]; exact hrb k
  have hpt : ∀ k : Fin 2, paramTangent (sphericalReflectedFront r n ‖r p‖) p k =
      paramTangent r p k -
        inner ℝ (paramTangent r p k) (sphericalIncidentDir r p) • sphericalReflectedDir r n p :=
    fun k ↦ by
      rw [paramTangent_sphericalReflectedFront hr hrp hn ‖r p‖ k,
        sphericalPathAfterReflection_self, zero_smul, add_zero]
  ext i j
  rw [firstFundForm_apply, sphericalVirtualFirstFundForm_apply, firstFundForm_apply, hpt i, hpt j,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hb_norm, hrb i, hrb' j]
  ring

/-- At the initial reflection parameter $L = \|\mathbf{r}(p)\|$ where $\lambda(p) = 0$ and `n` is
$C^2$ at `p`, the oriented second fundamental form of `sphericalReflectedFront` agrees with
`sphericalVirtualSecondFundForm r n p`. -/
theorem IsRegularFrontalAt.orientedSecondFundForm_sphericalReflectedFront_initial
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (hn2 : ContDiffAt ℝ 2 n p) :
    orientedSecondFundForm (sphericalReflectedFront r n ‖r p‖) (sphericalReflectedDir r n) p =
      sphericalVirtualSecondFundForm r n p := by
  have hr : DifferentiableAt ℝ r p := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hn : DifferentiableAt ℝ n p := h.contDiffAt_normal.differentiableAt one_ne_zero
  have hρ_cd : ContDiffAt ℝ 2 (sphericalReflectedFront r n ‖r p‖) p :=
    h.contDiffAt_surface.add
      ((contDiffAt_sphericalPathAfterReflection h.contDiffAt_surface hrp ‖r p‖).smul
        (contDiffAt_sphericalReflectedDir h.contDiffAt_surface hrp hn2))
  have hb_diff : DifferentiableAt ℝ (sphericalReflectedDir r n) p :=
    differentiableAt_sphericalReflectedDir hr hrp hn
  have hr_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ r q :=
    (h.contDiffAt_surface.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hn_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ n q :=
    (h.contDiffAt_normal.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero
  have hr_ne : ∀ᶠ q in 𝓝 p, r q ≠ 0 := hr.continuousAt.eventually_ne hrp
  have hnorm_nhds : ∀ᶠ q in 𝓝 p, ∀ᶠ z in 𝓝 q, ‖n z‖ = 1 :=
    (h.eventually_ortho.mono fun _ hq ↦ hq.1).eventually_nhds
  have horth_ρ : ∀ᶠ q in 𝓝 p,
      inner ℝ (partialU (sphericalReflectedFront r n ‖r p‖) q) (sphericalReflectedDir r n q) = 0 ∧
        inner ℝ (partialV (sphericalReflectedFront r n ‖r p‖) q)
          (sphericalReflectedDir r n q) = 0 := by
    filter_upwards [hr_ev, hr_ne, hn_ev, hnorm_nhds, h.eventually_ortho] with q hrq hrz hnq hnz hqo
    refine ⟨?_, ?_⟩
    · rw [partialU_def]
      exact inner_fderiv_sphericalReflectedFront_dir_of_ortho hrq hrz hnq hnz hqo.2 ‖r p‖ _
    · rw [partialV_def]
      exact inner_fderiv_sphericalReflectedFront_dir_of_ortho hrq hrz hnq hnz hqo.2 ‖r p‖ _
  ext i j
  have hdb_orth :
      inner ℝ (sphericalReflectedDir r n p) (paramTangent (sphericalReflectedDir r n) p j) = 0 := by
    rw [real_inner_comm, paramTangent_def]
    exact inner_fderiv_sphericalReflectedDir_self hr_ne (h.eventually_ortho.mono fun _ hq ↦ hq.1) _
  rw [orientedSecondFundForm_eq_neg_inner_paramTangent hρ_cd hb_diff horth_ρ,
    paramTangent_sphericalReflectedFront hr hrp hn ‖r p‖ i, sphericalPathAfterReflection_self,
    zero_smul, add_zero, inner_sub_left, real_inner_smul_left, hdb_orth, mul_zero, sub_zero,
    IsRegularFrontalAt.neg_inner_paramTangent_sphericalReflectedDir h hrp i j]

/-- Virtual Weingarten matrix $W^*(p) = (g^*(p))^{-1} B^*(p)$ of a reflected spherical incident
wave front emitted from the origin. -/
def sphericalVirtualWeingarten (r n : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  (sphericalVirtualFirstFundForm r p)⁻¹ * sphericalVirtualSecondFundForm r n p
/-- Definitional unfolding of `WaveFront.sphericalVirtualWeingarten`. -/
theorem sphericalVirtualWeingarten_def (r n : ℝ² → ℝ³) (p : ℝ²) :
    sphericalVirtualWeingarten r n p =
      (sphericalVirtualFirstFundForm r p)⁻¹ * sphericalVirtualSecondFundForm r n p := rfl

/-- Shifted Weingarten matrix identity $W^*(p) = A^*(p) - \|\mathbf{r}(p)\|^{-1} I_2$ expressing
`sphericalVirtualWeingarten` as a scalar shift of `flatVirtualWeingarten` along the radial incident
direction `sphericalIncidentDir r p`. -/
theorem IsRegularFrontalAt.sphericalVirtualWeingarten_eq_sub
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) :
    sphericalVirtualWeingarten r n p =
      flatVirtualWeingarten r n (sphericalIncidentDir r p) p -
        ‖r p‖⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hG_unit : IsUnit (sphericalVirtualFirstFundForm r p).det :=
    (IsRegularFrontalAt.sphericalVirtualFirstFundForm_posDef h hrp han).det_pos.ne'.isUnit
  rw [sphericalVirtualWeingarten_def, sphericalVirtualSecondFundForm_def, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.nonsing_inv_mul _ hG_unit, sphericalVirtualFirstFundForm_def,
    ← flatVirtualWeingarten_def]

/-- Shifted characteristic quadratic polynomial
$(k + \|\mathbf{r}(p)\|^{-1})^2 + 2 \cos\theta \, (2 H + k_n(a_t) \tan^2\theta)
(k + \|\mathbf{r}(p)\|^{-1}) + 4 K$ governing the virtual principal curvatures $k$ of a spherical
incident wave front from the origin reflected by `(r, n)` at `p`. -/
def sphericalCausticQuadratic (r n : ℝ² → ℝ³) (p : ℝ²) (k : ℝ) : ℝ :=
  let a := sphericalIncidentDir r p
  let θ := incidenceAngle (n p) a
  (k + ‖r p‖⁻¹) ^ 2 +
    2 * Real.cos θ * (2 * orientedMeanCurvature r n p +
      ambientNormalCurvature r n p (tangentialProj (n p) a) * Real.tan θ ^ 2) *
      (k + ‖r p‖⁻¹) +
    4 * orientedGaussCurvature r n p
/-- Definitional unfolding of `WaveFront.sphericalCausticQuadratic`. -/
theorem sphericalCausticQuadratic_def (r n : ℝ² → ℝ³) (p : ℝ²) (k : ℝ) :
    sphericalCausticQuadratic r n p k =
      let a := sphericalIncidentDir r p
      let θ := incidenceAngle (n p) a
      (k + ‖r p‖⁻¹) ^ 2 +
        2 * Real.cos θ * (2 * orientedMeanCurvature r n p +
          ambientNormalCurvature r n p (tangentialProj (n p) a) * Real.tan θ ^ 2) *
          (k + ‖r p‖⁻¹) +
        4 * orientedGaussCurvature r n p := rfl

/-- Reduction of `sphericalCausticQuadratic` at `k` to `flatCausticQuadratic` along
`sphericalIncidentDir r p` evaluated at the shifted spectral parameter `k + ‖r p‖⁻¹`. -/
theorem sphericalCausticQuadratic_eq_flatCausticQuadratic
    (r n : ℝ² → ℝ³) (p : ℝ²) (k : ℝ) :
    sphericalCausticQuadratic r n p k =
      flatCausticQuadratic r n (sphericalIncidentDir r p) p (k + ‖r p‖⁻¹) := by
  rw [sphericalCausticQuadratic_def, flatCausticQuadratic_def]

/-- Characteristic determinant identity $\det(W^*(p) - k I_2) =
\det(A^*(p) - (k + \|\mathbf{r}(p)\|^{-1}) I_2) = \mathrm{sphericalCausticQuadratic}\;r\;n\;p\;k$
at an oriented regular frontal point away from the origin under non-grazing incidence. -/
theorem IsRegularFrontalAt.det_sphericalVirtualWeingarten_sub_smul
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) (k : ℝ) :
    ((sphericalVirtualWeingarten r n p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (flatVirtualWeingarten r n (sphericalIncidentDir r p) p -
        (k + ‖r p‖⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) ∧
    ((sphericalVirtualWeingarten r n p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      sphericalCausticQuadratic r n p k) := by
  have hmat : sphericalVirtualWeingarten r n p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      flatVirtualWeingarten r n (sphericalIncidentDir r p) p -
        (k + ‖r p‖⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [IsRegularFrontalAt.sphericalVirtualWeingarten_eq_sub h hrp han, sub_sub, ← add_smul,
      add_comm]
  refine ⟨congrArg Matrix.det hmat, ?_⟩
  rw [congrArg Matrix.det hmat,
    IsRegularFrontalAt.det_flatVirtualWeingarten_sub_smul h (norm_sphericalIncidentDir hrp) han
      (k + ‖r p‖⁻¹),
    ← sphericalCausticQuadratic_eq_flatCausticQuadratic]

/-- Eikonal generalized-pencil and shifted-Weingarten characterization of `frontalFocalSet` for
`sphericalReflectedFront r n L` at an oriented regular frontal point away from the origin under
non-grazing incidence. -/
theorem frontalFocalSet_sphericalReflectedFront_pencil {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) (L : ℝ) :
    (frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
      {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧
        (sphericalVirtualSecondFundForm r n p - k • sphericalVirtualFirstFundForm r p).det = 0 ∧
        ξ = r p + k⁻¹ • sphericalReflectedDir r n p}) ∧
    (frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
      {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧
        (sphericalVirtualWeingarten r n p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
        ξ = r p + k⁻¹ • sphericalReflectedDir r n p}) := by
  have hr : DifferentiableAt ℝ r p := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hn : DifferentiableAt ℝ n p := h.contDiffAt_normal.differentiableAt one_ne_zero
  have heik := frontalFocalSet_eikonal_offset hr
    (differentiableAt_sphericalReflectedDir hr hrp hn)
    (differentiableAt_sphericalPathAfterReflection hr hrp L)
    (norm_sphericalReflectedDir hrp h.norm_normal)
    (inner_fderiv_sphericalReflectedDir_self (hr.continuousAt.eventually_ne hrp)
      (h.eventually_ortho.mono fun _ hq ↦ hq.1))
    (eikonal_sphericalPathAfterReflection hr hrp h.eventually_ortho.self_of_nhds.2 L)
  have hG_eq : (Matrix.of fun i j ↦
      inner ℝ (paramTangent r p i) (paramTangent r p j) -
        inner ℝ (paramTangent r p i) (sphericalReflectedDir r n p) *
          inner ℝ (paramTangent r p j) (sphericalReflectedDir r n p)) =
      sphericalVirtualFirstFundForm r p := by
    ext i j
    rw [Matrix.of_apply, sphericalVirtualFirstFundForm_apply, firstFundForm_apply,
      inner_paramTangent_sphericalReflectedDir (h.inner_paramTangent_normal i),
      inner_paramTangent_sphericalReflectedDir (h.inner_paramTangent_normal j)]
  have hB_eq : (Matrix.of fun i j ↦
      -inner ℝ (paramTangent r p i) (paramTangent (sphericalReflectedDir r n) p j)) =
      sphericalVirtualSecondFundForm r n p := by
    ext i j
    rw [Matrix.of_apply, IsRegularFrontalAt.neg_inner_paramTangent_sphericalReflectedDir h hrp i j]
  dsimp only at heik
  rw [← sphericalReflectedFront_def, hG_eq, hB_eq, ← sphericalVirtualWeingarten_def] at heik
  exact heik.2.2 (IsRegularFrontalAt.sphericalVirtualFirstFundForm_posDef h hrp han)

/-- Spherical focal reduction: at an oriented regular frontal point away from the origin under
non-grazing incidence, the pointwise focal set of `sphericalReflectedFront r n L` is determined by
the nonzero roots of `sphericalCausticQuadratic r n p` and is independent of `L` (agreeing with
$L = \|\mathbf{r}(p)\|$ where $\lambda(p) = 0$). -/
theorem frontalFocalSet_sphericalReflectedFront {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) (L : ℝ) :
    (frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
      {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧ sphericalCausticQuadratic r n p k = 0 ∧
        ξ = r p + k⁻¹ • sphericalReflectedDir r n p}) ∧
    (frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
      frontalFocalSet (sphericalReflectedFront r n ‖r p‖) (sphericalReflectedDir r n) p) := by
  have hquad : ∀ L' : ℝ,
      frontalFocalSet (sphericalReflectedFront r n L') (sphericalReflectedDir r n) p =
        {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧ sphericalCausticQuadratic r n p k = 0 ∧
          ξ = r p + k⁻¹ • sphericalReflectedDir r n p} := fun L' ↦ by
    rw [(frontalFocalSet_sphericalReflectedFront_pencil h hrp han L').2]
    ext ξ
    simp only [Set.mem_ofPred_eq,
      (IsRegularFrontalAt.det_sphericalVirtualWeingarten_sub_smul h hrp han _).2]
  exact ⟨hquad L, (hquad L).trans (hquad ‖r p‖).symm⟩

/-- Root-factorization caustic formula: if
`sphericalCausticQuadratic r n p k = (k - k₁) * (k - k₂)`, then
`frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p` consists precisely
of the points `r p + kᵢ⁻¹ • sphericalReflectedDir r n p` corresponding to nonzero roots `kᵢ ≠ 0`. -/
theorem IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) {k₁ k₂ : ℝ}
    (hfac : ∀ k : ℝ, sphericalCausticQuadratic r n p k = (k - k₁) * (k - k₂)) (L : ℝ) :
    frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
      {ξ : ℝ³ | (k₁ ≠ 0 ∧ ξ = r p + k₁⁻¹ • sphericalReflectedDir r n p) ∨
        (k₂ ≠ 0 ∧ ξ = r p + k₂⁻¹ • sphericalReflectedDir r n p)} := by
  rw [(frontalFocalSet_sphericalReflectedFront h hrp han L).1]
  ext ξ; simp only [Set.mem_ofPred_eq, hfac, mul_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨k, hk, h0, hξ⟩ ↦ h0.elim (fun h1 ↦ Or.inl ⟨h1 ▸ hk, h1 ▸ hξ⟩)
      (fun h2 ↦ Or.inr ⟨h2 ▸ hk, h2 ▸ hξ⟩),
    fun h0 ↦ h0.elim (fun ⟨hk₁, hξ⟩ ↦ ⟨k₁, hk₁, Or.inl rfl, hξ⟩)
      (fun ⟨hk₂, hξ⟩ ↦ ⟨k₂, hk₂, Or.inr rfl, hξ⟩)⟩

/-- Specialization of `frontalFocalSet_sphericalReflectedFront_of_factor` when both roots `k₁, k₂`
of `sphericalCausticQuadratic` are nonzero, yielding the two reflected caustic sheets
`r p + k₁⁻¹ • b(p)` and `r p + k₂⁻¹ • b(p)`. -/
theorem IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor_ne_zero
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) {k₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hfac : ∀ k : ℝ, sphericalCausticQuadratic r n p k = (k - k₁) * (k - k₂)) (L : ℝ) :
    frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
      {r p + k₁⁻¹ • sphericalReflectedDir r n p, r p + k₂⁻¹ • sphericalReflectedDir r n p} := by
  rw [IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor h hrp han hfac L]
  ext ξ; simp [hk₁, hk₂]

/-- Specialization of `frontalFocalSet_sphericalReflectedFront_of_factor` when `k₁ = 0` and
`k₂ ≠ 0`, leaving the single finite reflected caustic point `r p + k₂⁻¹ • b(p)`. -/
theorem IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_zero_left
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) {k₁ k₂ : ℝ}
    (hk₁ : k₁ = 0) (hk₂ : k₂ ≠ 0)
    (hfac : ∀ k : ℝ, sphericalCausticQuadratic r n p k = (k - k₁) * (k - k₂)) (L : ℝ) :
    frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
      {r p + k₂⁻¹ • sphericalReflectedDir r n p} := by
  rw [IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor h hrp han hfac L]
  ext ξ; simp [hk₁, hk₂]

/-- Existence and explicit parameterization of the caustics of a reflected spherical incident wave
front emitted from the origin: at an oriented regular frontal point away from the origin under
non-grazing incidence, `sphericalCausticQuadratic r n p` splits over `ℝ` into two real roots
`k₁, k₂`, and for every path parameter `L` the focal set of `sphericalReflectedFront r n L` at `p`
consists of the points `r p + kᵢ⁻¹ • sphericalReflectedDir r n p` for those roots satisfying
`kᵢ ≠ 0`. -/
theorem exists_sphericalReflectedCaustics {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) ≠ 0) :
    ∃ k₁ k₂ : ℝ,
      (∀ k : ℝ, sphericalCausticQuadratic r n p k = (k - k₁) * (k - k₂)) ∧
      (∀ L : ℝ, frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
        {ξ : ℝ³ | (k₁ ≠ 0 ∧ ξ = r p + k₁⁻¹ • sphericalReflectedDir r n p) ∨
          (k₂ ≠ 0 ∧ ξ = r p + k₂⁻¹ • sphericalReflectedDir r n p)}) ∧
      (k₁ ≠ 0 → ∀ L : ℝ, r p + k₁⁻¹ • sphericalReflectedDir r n p ∈
        frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p) ∧
      (k₂ ≠ 0 → ∀ L : ℝ, r p + k₂⁻¹ • sphericalReflectedDir r n p ∈
        frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p) := by
  obtain ⟨k₁, k₂, hfac_det⟩ := exists_real_eigenvalues_inv_mul
    (IsRegularFrontalAt.sphericalVirtualFirstFundForm_posDef h hrp han)
    (sphericalVirtualSecondFundForm_isSymm h.contDiffAt_surface n)
  have hfac : ∀ k : ℝ, sphericalCausticQuadratic r n p k = (k - k₁) * (k - k₂) := fun k ↦ by
    rw [← (IsRegularFrontalAt.det_sphericalVirtualWeingarten_sub_smul h hrp han k).2,
      sphericalVirtualWeingarten_def, hfac_det k]
  have hfocal := fun L ↦
    IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor h hrp han hfac L
  exact ⟨k₁, k₂, hfac, hfocal,
    fun hk₁ L ↦ by rw [hfocal L]; exact Or.inl ⟨hk₁, rfl⟩,
    fun hk₂ L ↦ by rw [hfocal L]; exact Or.inr ⟨hk₂, rfl⟩⟩

/-- Specialization of `exists_sphericalReflectedCaustics` under strict illuminating incidence
`inner ℝ (sphericalIncidentDir r p) (n p) < 0`. -/
theorem exists_sphericalReflectedCaustics_of_neg_inner {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hrp : r p ≠ 0)
    (han : inner ℝ (sphericalIncidentDir r p) (n p) < 0) :
    ∃ k₁ k₂ : ℝ,
      (∀ k : ℝ, sphericalCausticQuadratic r n p k = (k - k₁) * (k - k₂)) ∧
      (∀ L : ℝ, frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
        {ξ : ℝ³ | (k₁ ≠ 0 ∧ ξ = r p + k₁⁻¹ • sphericalReflectedDir r n p) ∨
          (k₂ ≠ 0 ∧ ξ = r p + k₂⁻¹ • sphericalReflectedDir r n p)}) ∧
      (k₁ ≠ 0 → ∀ L : ℝ, r p + k₁⁻¹ • sphericalReflectedDir r n p ∈
        frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p) ∧
      (k₂ ≠ 0 → ∀ L : ℝ, r p + k₂⁻¹ • sphericalReflectedDir r n p ∈
        frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p) :=
  exists_sphericalReflectedCaustics h hrp han.ne

end SphericalVirtualFormsAndCaustics

/-! ### 3. Centered unit sphere caustic benchmark and intended-domain witness -/
section CenteredUnitSphereCaustic

/-- Extrinsic invariants of an inward-oriented regular parameterization `(r, n)` of the centered
unit sphere (`‖r q‖ = 1` and `n q = -r q` near `p`) illuminated from the origin:
`‖r p‖ = 1`, `sphericalIncidentDir r p = r p`, `incidenceAngle (n p) (sphericalIncidentDir r p) =
Real.pi`, `orientedMeanCurvature r n p = 1`, and `orientedGaussCurvature r n p = 1`. -/
theorem sphericalCenteredUnitSphere_invariants {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hsph : ∀ᶠ q in 𝓝 p, ‖r q‖ = 1 ∧ n q = -r q) :
    ‖r p‖ = 1 ∧ sphericalIncidentDir r p = r p ∧
      incidenceAngle (n p) (sphericalIncidentDir r p) = Real.pi ∧
      orientedMeanCurvature r n p = 1 ∧ orientedGaussCurvature r n p = 1 := by
  obtain ⟨hr1, hnp⟩ := hsph.self_of_nhds
  have ha : sphericalIncidentDir r p = r p := by
    rw [sphericalIncidentDir_apply, hr1, inv_one, one_smul]
  have han : inner ℝ (sphericalIncidentDir r p) (n p) = -1 := by
    rw [ha, hnp, inner_neg_right, real_inner_self_eq_norm_sq, hr1, one_pow]
  have hθ : incidenceAngle (n p) (sphericalIncidentDir r p) = Real.pi := by
    rw [incidenceAngle_def, han, Real.arccos_neg_one]
  have hr_diff : DifferentiableAt ℝ r p := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hneq : n =ᶠ[𝓝 p] (-r) := hsph.mono fun _ hq ↦ hq.2
  have hdn : ∀ j : Fin 2, paramTangent n p j = -paramTangent r p j := fun j ↦ by
    rw [paramTangent_def, hneq.fderiv_eq, hr_diff.hasFDerivAt.neg.fderiv, neg_apply,
      ← paramTangent_def]
  have hB : orientedSecondFundForm r n p = firstFundForm r p := by
    ext i j
    rw [h.orientedSecondFundForm_apply_eq_neg_inner i j, hdn j, inner_neg_right, neg_neg,
      firstFundForm_apply]
  have hS : orientedShapeMatrix r n p = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [orientedShapeMatrix_def, hB,
      Matrix.nonsing_inv_mul _ h.firstFundForm_posDef.det_pos.ne'.isUnit]
  have hH : orientedMeanCurvature r n p = 1 := by
    rw [orientedMeanCurvature_def, hS, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hK : orientedGaussCurvature r n p = 1 := by
    rw [orientedGaussCurvature_def, hS, Matrix.det_one]
  exact ⟨hr1, ha, hθ, hH, hK⟩

/-- Characteristic quadratic of an inward-oriented regular parameterization of the centered unit
sphere illuminated from the origin:
`sphericalCausticQuadratic r n p k = (k + 1) ^ 2 - 4 * (k + 1) + 4 = (k - 1) ^ 2`. -/
theorem sphericalCenteredUnitSphere_quadratic {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hsph : ∀ᶠ q in 𝓝 p, ‖r q‖ = 1 ∧ n q = -r q) (k : ℝ) :
    sphericalCausticQuadratic r n p k = (k + 1) ^ 2 - 4 * (k + 1) + 4 ∧
      sphericalCausticQuadratic r n p k = (k - 1) ^ 2 := by
  obtain ⟨hr1, _, hθ, hH, hK⟩ := sphericalCenteredUnitSphere_invariants h hsph
  have hq1 : sphericalCausticQuadratic r n p k = (k + 1) ^ 2 - 4 * (k + 1) + 4 := by
    rw [sphericalCausticQuadratic_def]; dsimp only
    rw [hr1, inv_one, hθ, Real.cos_pi, Real.tan_pi, hH, hK]; ring
  exact ⟨hq1, by rw [hq1]; ring⟩

/-- Focal set collapse to the origin for an inward-oriented regular parameterization `(r, n)` of
the centered unit sphere illuminated from the origin: `sphericalReflectedDir r n p = n p`, the
double caustic point `r p + 1⁻¹ • sphericalReflectedDir r n p` equals `0`, and `frontalFocalSet`
equals `{(0 : ℝ³)}` for every optical path parameter `L`. -/
theorem sphericalCenteredUnitSphere_focalSet {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hsph : ∀ᶠ q in 𝓝 p, ‖r q‖ = 1 ∧ n q = -r q) :
    sphericalReflectedDir r n p = n p ∧
      r p + (1 : ℝ)⁻¹ • sphericalReflectedDir r n p = 0 ∧
      ∀ L : ℝ, frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) p =
        {(0 : ℝ³)} := by
  obtain ⟨hr1, ha, _, _, _⟩ := sphericalCenteredUnitSphere_invariants h hsph
  have hnp : n p = -r p := hsph.self_of_nhds.2
  have han : inner ℝ (sphericalIncidentDir r p) (n p) = -1 := by
    rw [ha, hnp, inner_neg_right, real_inner_self_eq_norm_sq, hr1, one_pow]
  have hrp : r p ≠ 0 := norm_ne_zero_iff.mp (by rw [hr1]; exact one_ne_zero)
  have hdir : sphericalReflectedDir r n p = n p := by
    rw [sphericalReflectedDir_apply, reflectedRayVec_def, han, ha,
      show r p = -n p by rw [hnp, neg_neg]]; module
  have hpt : r p + (1 : ℝ)⁻¹ • sphericalReflectedDir r n p = 0 := by
    rw [hdir, inv_one, one_smul, hnp, add_neg_cancel]
  have hfac : ∀ k : ℝ, sphericalCausticQuadratic r n p k = (k - 1) * (k - 1) := fun k ↦ by
    rw [(sphericalCenteredUnitSphere_quadratic h hsph k).2, sq]
  refine ⟨hdir, hpt, fun L ↦ ?_⟩
  rw [IsRegularFrontalAt.frontalFocalSet_sphericalReflectedFront_of_factor_ne_zero h hrp
    (by rw [han]; exact neg_ne_zero.mpr one_ne_zero) one_ne_zero one_ne_zero hfac L,
    Set.pair_eq_singleton, hpt]
private def sphericalCenteredHemisphere (q : ℝ²) : ℝ³ :=
  toLp 2 ![Real.cos (q 0) * Real.cos (q 1), Real.cos (q 0) * Real.sin (q 1), Real.sin (q 0)]
private lemma contDiff_sphericalCenteredHemisphere :
    ContDiff ℝ ∞ sphericalCenteredHemisphere := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [show sphericalCenteredHemisphere = fun q : ℝ² ↦
      (Real.cos (P0 q) * Real.cos (P1 q)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (Real.cos (P0 q) * Real.sin (P1 q)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        Real.sin (P0 q) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
    funext q; ext k; fin_cases k <;> simp [sphericalCenteredHemisphere, P0, P1]]
  exact ((((Real.contDiff_cos.comp P0.contDiff).mul
      (Real.contDiff_cos.comp P1.contDiff)).smul contDiff_const).add
    (((Real.contDiff_cos.comp P0.contDiff).mul
      (Real.contDiff_sin.comp P1.contDiff)).smul contDiff_const)).add
    ((Real.contDiff_sin.comp P0.contDiff).smul contDiff_const)
private lemma norm_sphericalCenteredHemisphere (q : ℝ²) :
    ‖sphericalCenteredHemisphere q‖ = 1 := by
  have hsq : ‖sphericalCenteredHemisphere q‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, sphericalCenteredHemisphere, Real.norm_eq_abs, sq_abs,
      ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp
    calc (Real.cos (q 0) * Real.cos (q 1)) ^ 2 + (Real.cos (q 0) * Real.sin (q 1)) ^ 2 +
            Real.sin (q 0) ^ 2
        = Real.cos (q 0) ^ 2 * (Real.cos (q 1) ^ 2 + Real.sin (q 1) ^ 2) +
            Real.sin (q 0) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
private lemma partialU_sphericalCenteredHemisphere (q : ℝ²) :
    partialU sphericalCenteredHemisphere q =
      toLp 2 ![-Real.sin (q 0) * Real.cos (q 1), -Real.sin (q 0) * Real.sin (q 1),
        Real.cos (q 0)] := by
  rw [partialU_eq_deriv (contDiff_sphericalCenteredHemisphere.differentiable (by simp) q)]
  have hd : HasDerivAt (fun u : ℝ ↦ sphericalCenteredHemisphere (toLp 2 ![u, q 1]))
      (((-Real.sin (q 0)) * Real.cos (q 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        ((-Real.sin (q 0)) * Real.sin (q 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        Real.cos (q 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (q 0) := by
    rw [show (fun u : ℝ ↦ sphericalCenteredHemisphere (toLp 2 ![u, q 1])) = fun u ↦
        (Real.cos u * Real.cos (q 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (Real.cos u * Real.sin (q 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          Real.sin u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext u; ext k; fin_cases k <;> simp [sphericalCenteredHemisphere]]
    exact ((((Real.hasDerivAt_cos (q 0)).mul_const _).smul_const _).add
      (((Real.hasDerivAt_cos (q 0)).mul_const _).smul_const _)).add
      ((Real.hasDerivAt_sin (q 0)).smul_const _)
  rw [hd.deriv]; ext k; fin_cases k <;> simp
private lemma partialV_sphericalCenteredHemisphere (q : ℝ²) :
    partialV sphericalCenteredHemisphere q =
      toLp 2 ![-Real.cos (q 0) * Real.sin (q 1), Real.cos (q 0) * Real.cos (q 1), 0] := by
  rw [partialV_eq_deriv (contDiff_sphericalCenteredHemisphere.differentiable (by simp) q)]
  have hd : HasDerivAt (fun v : ℝ ↦ sphericalCenteredHemisphere (toLp 2 ![q 0, v]))
      (((Real.cos (q 0) * (-Real.sin (q 1))) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (Real.cos (q 0) * Real.cos (q 1)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) + 0)
      (q 1) := by
    rw [show (fun v : ℝ ↦ sphericalCenteredHemisphere (toLp 2 ![q 0, v])) = fun v ↦
        (Real.cos (q 0) * Real.cos v) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (Real.cos (q 0) * Real.sin v) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          Real.sin (q 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext v; ext k; fin_cases k <;> simp [sphericalCenteredHemisphere]]
    exact ((((Real.hasDerivAt_cos (q 1)).const_mul _).smul_const _).add
      (((Real.hasDerivAt_sin (q 1)).const_mul _).smul_const _)).add (hasDerivAt_const _ _)
  rw [hd.deriv]; ext k; fin_cases k <;> simp [neg_mul]

/-- Concrete intended-domain non-vacuity witness on the open upper hemisphere
$(u, v) \mapsto (\cos u \cos v, \cos u \sin v, \sin u)$ with inward normal $-r$ at any parameter
point `q` with `q 0 ∈ Set.Ioo 0 (Real.pi / 2)`: `(r, -r)` is an oriented regular frontal at `q`,
its reflected characteristic quadratic is `(k - 1) ^ 2`, and the reflected spherical focal set
collapses to `{(0 : ℝ³)}` for every path parameter `L`. -/
theorem sphericalFocalSet_centeredHemisphere_witness {q : ℝ²}
    (hq : q 0 ∈ Set.Ioo 0 (Real.pi / 2)) (L : ℝ) :
    let r : ℝ² → ℝ³ := fun z ↦
      toLp 2 ![Real.cos (z 0) * Real.cos (z 1), Real.cos (z 0) * Real.sin (z 1), Real.sin (z 0)]
    let n : ℝ² → ℝ³ := fun z ↦ -r z
    IsRegularFrontalAt r n q ∧
      (∀ k : ℝ, sphericalCausticQuadratic r n q k = (k - 1) ^ 2) ∧
      frontalFocalSet (sphericalReflectedFront r n L) (sphericalReflectedDir r n) q =
        {(0 : ℝ³)} := by
  intro r n
  have hr_eq : r = sphericalCenteredHemisphere := rfl
  have hinj : Injective (fderiv ℝ sphericalCenteredHemisphere q) := by
    have hc : Real.cos (q 0) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1, Real.pi_pos], hq.2⟩).ne'
    rw [injective_iff_map_eq_zero]; intro v hv
    change fderiv ℝ sphericalCenteredHemisphere q v = 0 at hv
    rw [fderiv_eq_partialU_add_partialV, partialU_sphericalCenteredHemisphere,
      partialV_sphericalCenteredHemisphere] at hv
    have hv0 := congrArg (fun z : ℝ³ ↦ z 0) hv
    have hv1 := congrArg (fun z : ℝ³ ↦ z 1) hv
    have hv2 := congrArg (fun z : ℝ³ ↦ z 2) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1 hv2
    dsimp at hv0 hv1 hv2
    have hv_u : v 0 = 0 :=
      (mul_eq_zero.mp (by linarith : v 0 * Real.cos (q 0) = 0)).resolve_right hc
    have hv_v_cos : v 1 * Real.cos (q 0) = 0 := by
      rw [hv_u, zero_mul, zero_add] at hv0 hv1
      have hcomb : v 1 * Real.cos (q 0) * (Real.sin (q 1) ^ 2 + Real.cos (q 1) ^ 2) = 0 := by
        linear_combination (-Real.sin (q 1)) * hv0 + Real.cos (q 1) * hv1
      rwa [Real.sin_sq_add_cos_sq, mul_one] at hcomb
    ext i; fin_cases i <;> [exact hv_u; exact (mul_eq_zero.mp hv_v_cos).resolve_right hc]
  have hreg : IsRegularFrontalAt r n q := by
    rw [isRegularFrontalAt_def, hr_eq]
    refine ⟨contDiff_sphericalCenteredHemisphere.contDiffAt.of_le (by simp),
      contDiff_sphericalCenteredHemisphere.contDiffAt.neg.of_le (by simp), hinj,
      Eventually.of_forall fun z ↦ ⟨?_, ?_, ?_⟩⟩
    · dsimp only [n]; rw [hr_eq, norm_neg, norm_sphericalCenteredHemisphere]
    · dsimp only [n]
      rw [hr_eq, partialU_sphericalCenteredHemisphere, inner_neg_right,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        sphericalCenteredHemisphere, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp
      have htrig := Real.cos_sq_add_sin_sq (z 1)
      linear_combination Real.sin (z 0) * Real.cos (z 0) * htrig
    · dsimp only [n]
      rw [hr_eq, partialV_sphericalCenteredHemisphere, inner_neg_right,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        sphericalCenteredHemisphere, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp
      ring
  have hsph : ∀ᶠ z in 𝓝 q, ‖r z‖ = 1 ∧ n z = -r z :=
    Eventually.of_forall fun z ↦ ⟨by rw [hr_eq, norm_sphericalCenteredHemisphere], rfl⟩
  exact ⟨hreg, fun k ↦ (sphericalCenteredUnitSphere_quadratic hreg hsph k).2,
    (sphericalCenteredUnitSphere_focalSet hreg hsph).2.2 L⟩

end CenteredUnitSphereCaustic
end
end Papers.arxiv_2501_15015

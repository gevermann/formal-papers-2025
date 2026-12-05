module

public import PaperLib.Geometry.WaveFront.FocalSurface

/-!
# Caustics of Reflected Flat Wave Fronts (`arXiv:2501.15015v1`, Section 1)

Extrinsic differential geometry and caustic (focal surface) parameterization for a flat incident
wave front reflected by an oriented regular mirror surface in Euclidean $3$-space, following
Section 1 of Alexander Yampolsky and Oleksandr Fursenko, *Caustics of wave fronts reflected by a
surface* (`arXiv:2501.15015v1`).

## Main declarations

* **Reflected rays and flat reflected wave fronts**:
  `Papers.arxiv_2501_15015.reflectedRayVec`, `Papers.arxiv_2501_15015.norm_reflectedRayVec`,
  `Papers.arxiv_2501_15015.inner_reflectedRayVec_normal`,
  `Papers.arxiv_2501_15015.tangentialProj_reflectedRayVec`,
  `Papers.arxiv_2501_15015.reflectedRayVec_idem`, `Papers.arxiv_2501_15015.flatReflectedDir`,
  `Papers.arxiv_2501_15015.paramTangent_flatReflectedDir`,
  `Papers.arxiv_2501_15015.inner_fderiv_flatReflectedDir_self`,
  `Papers.arxiv_2501_15015.inner_paramTangent_flatReflectedDir`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.inner_paramTangent_deriv_flatReflectedDir`,
  `Papers.arxiv_2501_15015.flatPathAfterReflection`,
  `Papers.arxiv_2501_15015.fderiv_flatPathAfterReflection`,
  `Papers.arxiv_2501_15015.flatReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.inner_fderiv_flatReflectedFront_dir`,
  `Papers.arxiv_2501_15015.IsFrontalOn.flatReflectedFront`.
* **Virtual fundamental forms and focal reduction**:
  `Papers.arxiv_2501_15015.virtualFirstFundForm`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.virtualFirstFundForm_det`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.virtualFirstFundForm_posDef`,
  `Papers.arxiv_2501_15015.flatVirtualSecondFundForm`,
  `Papers.arxiv_2501_15015.flatVirtualWeingarten`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.firstFundForm_flatReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.neg_inner_paramTangent_flatReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.orientedSecondFundForm_flatReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.firstFundForm_flatReflectedFront_initial`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.orientedSecondFundForm_flatReflectedFront_initial`,
  `Papers.arxiv_2501_15015.tripleProduct3_fderiv_flatReflectedFront`,
  `Papers.arxiv_2501_15015.frontalFocalSet_flatReflectedFront`.
* **Incidence angle, characteristic quadratic, and reflected caustics**:
  `Papers.arxiv_2501_15015.incidenceAngle`, `Papers.arxiv_2501_15015.cos_incidenceAngle`,
  `Papers.arxiv_2501_15015.sin_sq_incidenceAngle`, `Papers.arxiv_2501_15015.tan_sq_incidenceAngle`,
  `Papers.arxiv_2501_15015.flatCausticQuadratic`,
  `Papers.arxiv_2501_15015.flatCausticQuadratic_eq_ambientSecondFundForm`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.det_flatVirtualWeingarten_sub_smul`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor_ne_zero`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_zero_left`,
  `Papers.arxiv_2501_15015.exists_flatReflectedCaustics`,
  `Papers.arxiv_2501_15015.exists_flatReflectedCaustics_of_gaussCurvature_ne_zero`.

## Source correspondence

Section 1 of `CanacausticofSurface.tex` (`arXiv:2501.15015v1`,
lines 43--166):
* Equations (1.1)--(1.3) and (1.5)--(1.6): `Papers.arxiv_2501_15015.reflectedRayVec`,
  `Papers.arxiv_2501_15015.flatReflectedDir`, `Papers.arxiv_2501_15015.flatPathAfterReflection`,
  `Papers.arxiv_2501_15015.flatReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.inner_fderiv_flatReflectedFront_dir`,
  and `Papers.arxiv_2501_15015.IsFrontalOn.flatReflectedFront`.
* Equation (1.4), Equation (1.7), and Lemma 1.1: `Papers.arxiv_2501_15015.virtualFirstFundForm`,
  `Papers.arxiv_2501_15015.flatVirtualSecondFundForm`,
  `Papers.arxiv_2501_15015.flatVirtualWeingarten`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.firstFundForm_flatReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.neg_inner_paramTangent_flatReflectedFront`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.orientedSecondFundForm_flatReflectedFront`,
  `Papers.arxiv_2501_15015.tripleProduct3_fderiv_flatReflectedFront`, and
  `Papers.arxiv_2501_15015.frontalFocalSet_flatReflectedFront`.
* Equation (1.8) and Theorem 1.1: `Papers.arxiv_2501_15015.incidenceAngle`,
  `Papers.arxiv_2501_15015.flatCausticQuadratic`,
  `Papers.arxiv_2501_15015.flatCausticQuadratic_eq_ambientSecondFundForm`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.det_flatVirtualWeingarten_sub_smul`,
  `Papers.arxiv_2501_15015.IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor`,
  `Papers.arxiv_2501_15015.exists_flatReflectedCaustics`, and
  `Papers.arxiv_2501_15015.exists_flatReflectedCaustics_of_gaussCurvature_ne_zero`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix ParametricSurface Set Topology WaveFront WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_15015

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Reflected ray vectors and flat incident reflected wave fronts -/

section ReflectedRayAndFront

/-- Householder reflection $\mathbf{a} - 2 \langle \mathbf{a}, \mathbf{n} \rangle \mathbf{n}$ of an
incident direction vector `a : ℝ³` across the tangent plane orthogonal to `n : ℝ³`. -/
def reflectedRayVec (n a : ℝ³) : ℝ³ := a - (2 * inner ℝ a n) • n

/-- Definitional unfolding of `WaveFront.reflectedRayVec`. -/
theorem reflectedRayVec_def (n a : ℝ³) : reflectedRayVec n a = a - (2 * inner ℝ a n) • n := rfl

/-- Reflection across a unit normal `n` preserves Euclidean norm. -/
theorem norm_reflectedRayVec {n : ℝ³} (hn : ‖n‖ = 1) (a : ℝ³) : ‖reflectedRayVec n a‖ = ‖a‖ := by
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hsq : ‖reflectedRayVec n a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a, reflectedRayVec_def,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm n a, hnn]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Normal component reversal $\langle \mathbf{b}, \mathbf{n} \rangle = -\langle \mathbf{a},
\mathbf{n} \rangle$ for `reflectedRayVec` with respect to a unit normal `n`. -/
theorem inner_reflectedRayVec_normal {n : ℝ³} (hn : ‖n‖ = 1) (a : ℝ³) :
    inner ℝ (reflectedRayVec n a) n = -inner ℝ a n := by
  rw [reflectedRayVec_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

/-- Reflection across a unit normal `n` preserves the tangential projection onto `nᗮ`. -/
theorem tangentialProj_reflectedRayVec {n : ℝ³} (hn : ‖n‖ = 1) (a : ℝ³) :
    tangentialProj n (reflectedRayVec n a) = tangentialProj n a := by
  rw [tangentialProj_def, tangentialProj_def, inner_reflectedRayVec_normal hn, reflectedRayVec_def]
  module

/-- Reflection across a unit normal `n` is an involution. -/
theorem reflectedRayVec_idem {n : ℝ³} (hn : ‖n‖ = 1) (a : ℝ³) :
    reflectedRayVec n (reflectedRayVec n a) = a := by
  rw [reflectedRayVec_def, inner_reflectedRayVec_normal hn, reflectedRayVec_def]; module

/-- Reflected ray direction field $\mathbf{b}(q) = \mathbf{a} - 2 \langle \mathbf{a}, \mathbf{n}(q)
\rangle \mathbf{n}(q)$ for a flat incident front with direction `a` and mirror normal field `n`. -/
def flatReflectedDir (n : ℝ² → ℝ³) (a : ℝ³) (q : ℝ²) : ℝ³ := reflectedRayVec (n q) a

/-- Definitional unfolding of `WaveFront.flatReflectedDir`. -/
theorem flatReflectedDir_def (n : ℝ² → ℝ³) (a : ℝ³) :
    flatReflectedDir n a = fun q ↦ reflectedRayVec (n q) a := rfl

/-- Pointwise evaluation of `WaveFront.flatReflectedDir`. -/
@[simp, grind =] theorem flatReflectedDir_apply (n : ℝ² → ℝ³) (a : ℝ³) (q : ℝ²) :
    flatReflectedDir n a q = reflectedRayVec (n q) a := rfl

/-- At any point where `‖n p‖ = 1`, `flatReflectedDir n a p` has norm `‖a‖`. -/
theorem norm_flatReflectedDir {n : ℝ² → ℝ³} {p : ℝ²} (hn : ‖n p‖ = 1) (a : ℝ³) :
    ‖flatReflectedDir n a p‖ = ‖a‖ := norm_reflectedRayVec hn a

private lemma hasFDerivAt_flatReflectedDir {n : ℝ² → ℝ³} {p : ℝ²}
    (hn : DifferentiableAt ℝ n p) (a : ℝ³) :
    HasFDerivAt (flatReflectedDir n a)
      (0 - ((2 * inner ℝ a (n p)) • fderiv ℝ n p +
        ((2 : ℝ) • (innerSL ℝ a).comp (fderiv ℝ n p)).smulRight (n p))) p := by
  have hsc : HasFDerivAt (fun q ↦ 2 * inner ℝ a (n q))
      ((2 : ℝ) • (innerSL ℝ a).comp (fderiv ℝ n p)) p := by
    rw [show (fun q ↦ 2 * inner ℝ a (n q)) = fun q ↦ 2 * innerSL ℝ a (n q) from
      funext fun _ ↦ by rw [innerSL_apply_apply]]
    exact ((innerSL ℝ a).hasFDerivAt.comp p hn.hasFDerivAt).const_mul 2
  exact (hasFDerivAt_const a p).sub (hsc.smul hn.hasFDerivAt)

private lemma differentiableAt_flatReflectedDir {n : ℝ² → ℝ³} {p : ℝ²}
    (hn : DifferentiableAt ℝ n p) (a : ℝ³) :
    DifferentiableAt ℝ (flatReflectedDir n a) p :=
  (hasFDerivAt_flatReflectedDir hn a).differentiableAt

private lemma contDiffAt_flatReflectedDir {n : ℝ² → ℝ³} {p : ℝ²} {m : WithTop ℕ∞}
    (hn : ContDiffAt ℝ m n p) (a : ℝ³) :
    ContDiffAt ℝ m (flatReflectedDir n a) p := by
  rw [show flatReflectedDir n a = fun q ↦ a - (2 * innerSL ℝ a (n q)) • n q from funext fun q ↦ by
    rw [flatReflectedDir_apply, reflectedRayVec_def, innerSL_apply_apply]]
  exact contDiffAt_const.sub
    ((contDiffAt_const.mul ((innerSL ℝ a).contDiff.contDiffAt.comp p hn)).smul hn)

/-- Coordinate tangent formula $\partial_i \mathbf{b}(p) = -2 \langle \mathbf{a}, \partial_i
\mathbf{n}(p) \rangle \mathbf{n}(p) - 2 \langle \mathbf{a}, \mathbf{n}(p) \rangle \partial_i
\mathbf{n}(p)$ for `flatReflectedDir`. -/
theorem paramTangent_flatReflectedDir {n : ℝ² → ℝ³} {p : ℝ²}
    (hn : DifferentiableAt ℝ n p) (a : ℝ³) (i : Fin 2) :
    paramTangent (flatReflectedDir n a) p i =
      (-2 * inner ℝ a (paramTangent n p i)) • n p -
        (2 * inner ℝ a (n p)) • paramTangent n p i := by
  rw [paramTangent_def, (hasFDerivAt_flatReflectedDir hn a).fderiv]
  simp only [sub_apply, zero_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← paramTangent_def]
  module

/-- When `n` has unit length near `p`, the Fréchet derivative of `flatReflectedDir n a` at `p` is
orthogonal to `flatReflectedDir n a p`. -/
theorem inner_fderiv_flatReflectedDir_self {n : ℝ² → ℝ³} {p : ℝ²}
    (hnorm : ∀ᶠ q in 𝓝 p, ‖n q‖ = 1) (a : ℝ³) (v : ℝ²) :
    inner ℝ (fderiv ℝ (flatReflectedDir n a) p v) (flatReflectedDir n a p) = 0 := by
  by_cases hb : DifferentiableAt ℝ (flatReflectedDir n a) p
  · have hev : (fun q ↦ inner ℝ (flatReflectedDir n a q) (flatReflectedDir n a q)) =ᶠ[𝓝 p]
        fun _ ↦ ‖a‖ ^ 2 := hnorm.mono fun q hq ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq, norm_flatReflectedDir hq]
    have h0 : fderiv ℝ (fun q ↦ inner ℝ (flatReflectedDir n a q) (flatReflectedDir n a q)) p v =
        0 := by rw [hev.fderiv_eq]; simp
    rw [(hb.hasFDerivAt.inner ℝ hb.hasFDerivAt).fderiv] at h0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at h0
    rw [real_inner_comm _ (flatReflectedDir n a p)] at h0
    linarith
  · rw [fderiv_zero_of_not_differentiableAt hb]; simp

/-- Along any tangent vector orthogonal to `n p`, the inner product with `flatReflectedDir n a p`
agrees with the inner product with `a`. -/
theorem inner_paramTangent_flatReflectedDir {r n : ℝ² → ℝ³} {p : ℝ²} {i : Fin 2}
    (horth : inner ℝ (paramTangent r p i) (n p) = 0) (a : ℝ³) :
    inner ℝ (paramTangent r p i) (flatReflectedDir n a p) = inner ℝ (paramTangent r p i) a := by
  rw [flatReflectedDir_apply, reflectedRayVec_def, inner_sub_right, real_inner_smul_right, horth]
  ring

/-- At an oriented regular frontal point, $-\langle \partial_i \mathbf{r}(p), \partial_j
\mathbf{b}(p) \rangle = -2 \langle \mathbf{a}, \mathbf{n}(p) \rangle B_{ij}(p)$. -/
theorem IsRegularFrontalAt.inner_paramTangent_deriv_flatReflectedDir
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (a : ℝ³) (i j : Fin 2) :
    -inner ℝ (paramTangent r p i) (paramTangent (flatReflectedDir n a) p j) =
      -2 * inner ℝ a (n p) * orientedSecondFundForm r n p i j := by
  rw [paramTangent_flatReflectedDir (h.contDiffAt_normal.differentiableAt one_ne_zero),
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, h.inner_paramTangent_normal i,
    h.orientedSecondFundForm_apply_eq_neg_inner]
  ring

/-- Signed optical path length $\lambda(q) = L - \langle \mathbf{r}(q), \mathbf{a} \rangle$ after
reflection of a flat incident front of total path parameter `L` in direction `a`. -/
def flatPathAfterReflection (r : ℝ² → ℝ³) (a : ℝ³) (L : ℝ) (q : ℝ²) : ℝ := L - inner ℝ (r q) a

/-- Definitional unfolding of `WaveFront.flatPathAfterReflection`. -/
theorem flatPathAfterReflection_def (r : ℝ² → ℝ³) (a : ℝ³) (L : ℝ) :
    flatPathAfterReflection r a L = fun q ↦ L - inner ℝ (r q) a := rfl

/-- Pointwise evaluation of `WaveFront.flatPathAfterReflection`. -/
@[simp, grind =] theorem flatPathAfterReflection_apply (r : ℝ² → ℝ³) (a : ℝ³) (L : ℝ) (q : ℝ²) :
    flatPathAfterReflection r a L q = L - inner ℝ (r q) a := rfl

private lemma hasFDerivAt_flatPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (a : ℝ³) (L : ℝ) :
    HasFDerivAt (flatPathAfterReflection r a L) (0 - (innerSL ℝ a).comp (fderiv ℝ r p)) p := by
  rw [show flatPathAfterReflection r a L = fun q ↦ L - innerSL ℝ a (r q) from funext fun q ↦ by
    rw [flatPathAfterReflection_apply, innerSL_apply_apply, real_inner_comm]]
  exact (hasFDerivAt_const L p).sub ((innerSL ℝ a).hasFDerivAt.comp p hr.hasFDerivAt)

private lemma differentiableAt_flatPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (a : ℝ³) (L : ℝ) :
    DifferentiableAt ℝ (flatPathAfterReflection r a L) p :=
  (hasFDerivAt_flatPathAfterReflection hr a L).differentiableAt

private lemma contDiffAt_flatPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²} {m : WithTop ℕ∞}
    (hr : ContDiffAt ℝ m r p) (a : ℝ³) (L : ℝ) :
    ContDiffAt ℝ m (flatPathAfterReflection r a L) p := by
  rw [show flatPathAfterReflection r a L = fun q ↦ L - innerSL ℝ a (r q) from funext fun q ↦ by
    rw [flatPathAfterReflection_apply, innerSL_apply_apply, real_inner_comm]]
  exact contDiffAt_const.sub ((innerSL ℝ a).contDiff.contDiffAt.comp p hr)

/-- Fréchet derivative $d\lambda_p(v) = -\langle d\mathbf{r}_p(v), \mathbf{a} \rangle$ of
`flatPathAfterReflection`. -/
theorem fderiv_flatPathAfterReflection {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (a : ℝ³) (L : ℝ) (v : ℝ²) :
    fderiv ℝ (flatPathAfterReflection r a L) p v = -inner ℝ (fderiv ℝ r p v) a := by
  rw [(hasFDerivAt_flatPathAfterReflection hr a L).fderiv]
  simp [real_inner_comm]

/-- Parametric equation $\boldsymbol\rho(q) = \mathbf{r}(q) + \lambda(q) \mathbf{b}(q)$ of the wave
front reflected from `(r, n)` for a flat incident front with direction `a` and total path `L`. -/
def flatReflectedFront (r n : ℝ² → ℝ³) (a : ℝ³) (L : ℝ) (q : ℝ²) : ℝ³ :=
  r q + flatPathAfterReflection r a L q • flatReflectedDir n a q

/-- Definitional unfolding of `WaveFront.flatReflectedFront`. -/
theorem flatReflectedFront_def (r n : ℝ² → ℝ³) (a : ℝ³) (L : ℝ) :
    flatReflectedFront r n a L =
      fun q ↦ r q + flatPathAfterReflection r a L q • flatReflectedDir n a q := rfl

/-- Pointwise evaluation of `WaveFront.flatReflectedFront`. -/
@[simp, grind =] theorem flatReflectedFront_apply
    (r n : ℝ² → ℝ³) (a : ℝ³) (L : ℝ) (q : ℝ²) :
    flatReflectedFront r n a L q =
      r q + flatPathAfterReflection r a L q • flatReflectedDir n a q := rfl

private lemma eikonal_flatPathAfterReflection {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p)
    (horth : inner ℝ (partialU r p) (n p) = 0 ∧ inner ℝ (partialV r p) (n p) = 0)
    (a : ℝ³) (L : ℝ) (v : ℝ²) :
    fderiv ℝ (flatPathAfterReflection r a L) p v =
      -inner ℝ (fderiv ℝ r p v) (flatReflectedDir n a p) := by
  rw [fderiv_flatPathAfterReflection hr, fderiv_eq_partialU_add_partialV, inner_add_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, partialU_eq_paramTangent, partialV_eq_paramTangent,
    inner_paramTangent_flatReflectedDir (by rw [← partialU_eq_paramTangent]; exact horth.1),
    inner_paramTangent_flatReflectedDir (by rw [← partialV_eq_paramTangent]; exact horth.2)]

private lemma inner_fderiv_flatReflectedFront_dir_of_ortho {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hn : DifferentiableAt ℝ n p)
    (hnorm : ∀ᶠ q in 𝓝 p, ‖n q‖ = 1)
    (horth : inner ℝ (partialU r p) (n p) = 0 ∧ inner ℝ (partialV r p) (n p) = 0)
    {a : ℝ³} (ha : ‖a‖ = 1) (L : ℝ) (v : ℝ²) :
    inner ℝ (fderiv ℝ (flatReflectedFront r n a L) p v) (flatReflectedDir n a p) = 0 := by
  rw [flatReflectedFront_def]
  exact inner_fderiv_eikonal_offset hr (differentiableAt_flatReflectedDir hn a)
    (differentiableAt_flatPathAfterReflection hr a L)
    (by rw [norm_flatReflectedDir hnorm.self_of_nhds, ha])
    (inner_fderiv_flatReflectedDir_self hnorm a)
    (eikonal_flatPathAfterReflection hr horth a L) v

/-- At an oriented regular frontal point with unit incident vector `a`, the reflected ray field
`flatReflectedDir n a` is orthogonal to every tangent vector of `flatReflectedFront r n a L`. -/
theorem IsRegularFrontalAt.inner_fderiv_flatReflectedFront_dir
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1)
    (L : ℝ) (v : ℝ²) :
    inner ℝ (fderiv ℝ (flatReflectedFront r n a L) p v) (flatReflectedDir n a p) = 0 :=
  inner_fderiv_flatReflectedFront_dir_of_ortho
    (h.contDiffAt_surface.differentiableAt (by norm_num))
    (h.contDiffAt_normal.differentiableAt one_ne_zero)
    (h.eventually_ortho.mono fun _ hq ↦ hq.1)
    h.eventually_ortho.self_of_nhds.2 ha L v

/-- If `(r, n)` is a smooth frontal on `U` and `‖a‖ = 1`, then the reflected pair
`(flatReflectedFront r n a L, flatReflectedDir n a)` is a smooth frontal on `U` for every `L`. -/
theorem IsFrontalOn.flatReflectedFront {r n : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn r n U) {a : ℝ³} (ha : ‖a‖ = 1) (L : ℝ) :
    IsFrontalOn (Papers.arxiv_2501_15015.flatReflectedFront r n a L) (flatReflectedDir n a) U := by
  have hb_cd : ContDiffOn ℝ ∞ (flatReflectedDir n a) U := by
    rw [show flatReflectedDir n a = fun q ↦ a - (2 * innerSL ℝ a (n q)) • n q from funext fun q ↦ by
      rw [flatReflectedDir_apply, reflectedRayVec_def, innerSL_apply_apply]]
    exact contDiffOn_const.sub
      ((contDiffOn_const.mul ((innerSL ℝ a).contDiff.comp_contDiffOn hf.contDiffOn_normal)).smul
        hf.contDiffOn_normal)
  have hlam_cd : ContDiffOn ℝ ∞ (flatPathAfterReflection r a L) U := by
    rw [show flatPathAfterReflection r a L = fun q ↦ L - innerSL ℝ a (r q) from funext fun q ↦ by
      rw [flatPathAfterReflection_apply, innerSL_apply_apply, real_inner_comm]]
    exact contDiffOn_const.sub ((innerSL ℝ a).contDiff.comp_contDiffOn hf.contDiffOn_front)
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
  refine ⟨by rw [norm_flatReflectedDir (hf.norm_normal_eq_one hq), ha], ?_, ?_⟩
  · rw [partialU_def]
    exact inner_fderiv_flatReflectedFront_dir_of_ortho hrq hnq hnorm horth ha L _
  · rw [partialV_def]
    exact inner_fderiv_flatReflectedFront_dir_of_ortho hrq hnq hnorm horth ha L _

end ReflectedRayAndFront

/-! ### 2. Virtual fundamental forms, $\lambda$-dependent forms, and focal reduction -/

section VirtualFormsAndFocalReduction

/-- Virtual first fundamental form matrix
$g_{ij}^*(p) = g_{ij}(p) - \langle \partial_i \mathbf{r}(p), \mathbf{a} \rangle
\langle \partial_j \mathbf{r}(p), \mathbf{a} \rangle$ induced by an incident direction vector
`a : ℝ³`. -/
def virtualFirstFundForm (r : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    firstFundForm r p i j - inner ℝ (paramTangent r p i) a * inner ℝ (paramTangent r p j) a

/-- Definitional unfolding of `WaveFront.virtualFirstFundForm`. -/
theorem virtualFirstFundForm_def (r : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) :
    virtualFirstFundForm r a p =
      Matrix.of fun i j ↦
        firstFundForm r p i j -
          inner ℝ (paramTangent r p i) a * inner ℝ (paramTangent r p j) a := rfl

/-- Entrywise evaluation of `WaveFront.virtualFirstFundForm`. -/
@[simp, grind =] theorem virtualFirstFundForm_apply
    (r : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) (i j : Fin 2) :
    virtualFirstFundForm r a p i j =
      firstFundForm r p i j -
        inner ℝ (paramTangent r p i) a * inner ℝ (paramTangent r p j) a := rfl

/-- Symmetry of `WaveFront.virtualFirstFundForm`. -/
theorem virtualFirstFundForm_isSymm (r : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) :
    (virtualFirstFundForm r a p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, virtualFirstFundForm_apply,
    (firstFundForm_isSymm r p).apply i j, mul_comm]

private lemma virtualFirstFundForm_eq_gram {a : ℝ³} (ha : ‖a‖ = 1) (r : ℝ² → ℝ³) (p : ℝ²) :
    virtualFirstFundForm r a p =
      Matrix.gram ℝ (fun i : Fin 2 ↦ tangentialProj a (paramTangent r p i)) := by
  ext i j
  have h0j : inner ℝ a (tangentialProj a (paramTangent r p j)) = 0 := by
    rw [real_inner_comm]
    exact inner_tangentialProj_normal ha (paramTangent r p j)
  rw [virtualFirstFundForm_apply, firstFundForm_apply, Matrix.gram_apply,
    tangentialProj_def a (paramTangent r p i), inner_sub_left, real_inner_smul_left, h0j,
    mul_zero, sub_zero, tangentialProj_def a (paramTangent r p j), inner_sub_right,
    real_inner_smul_right]
  ring

/-- Principal-frame congruence helper simultaneously diagonalizing `firstFundForm` and
`orientedSecondFundForm` and expressing `virtualFirstFundForm` in the principal orthonormal tangent
basis `(e₁, e₂)`. -/
private lemma principalFrame_congruence {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p)
    {a : ℝ³} (ha : ‖a‖ = 1) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (k₁ k₂ a₁ a₂ : ℝ),
      let a₃ := inner ℝ a (n p)
      Pᵀ * firstFundForm r p * P = 1 ∧
      Pᵀ * orientedSecondFundForm r n p * P = Matrix.diagonal ![k₁, k₂] ∧
      Pᵀ * virtualFirstFundForm r a p * P =
        Matrix.of ![![1 - a₁ ^ 2, -a₁ * a₂], ![-a₁ * a₂, 1 - a₂ ^ 2]] ∧
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1 ∧
      k₁ + k₂ = 2 * orientedMeanCurvature r n p ∧
      k₁ * k₂ = orientedGaussCurvature r n p ∧
      ambientSecondFundForm r n p (tangentialProj (n p) a) = a₁ ^ 2 * k₁ + a₂ ^ 2 * k₂ := by
  obtain ⟨e₁, e₂, u₁, u₂, k₁, k₂, he₁, he₂, he₁₂, he₁n, he₂n, hfu₁, hfu₂, hSu₁, hSu₂,
    hH, hK, hw⟩ := h.exists_orthonormal_principalFrame
  let u : Fin 2 → ℝ² := ![u₁, u₂]
  let e : Fin 2 → ℝ³ := ![e₁, e₂]
  let κ : Fin 2 → ℝ := ![k₁, k₂]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i α ↦ (u α) i
  let a₁ : ℝ := inner ℝ a e₁
  let a₂ : ℝ := inner ℝ a e₂
  have hfu : ∀ α : Fin 2, fderiv ℝ r p (u α) = e α := fun α ↦ by
    fin_cases α <;> [exact hfu₁; exact hfu₂]
  have hee : ∀ α β : Fin 2, inner ℝ (e α) (e β) = if α = β then 1 else 0 := fun α β ↦ by
    fin_cases α <;> fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, e, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    · exact he₁₂
    · rw [real_inner_comm]; exact he₁₂
    · rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have hquad : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2),
      (Pᵀ * M * P) α β = ofLp (u α) ⬝ᵥ (M *ᵥ ofLp (u β)) := fun M α β ↦ by
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    ring
  have hPI : Pᵀ * firstFundForm r p * P = 1 := by
    ext α β
    rw [hquad, ← inner_fderiv_eq_dotProduct_firstFundForm_mulVec, hfu α, hfu β, hee α β,
      Matrix.one_apply]
  have hSu_mat : ∀ β : Fin 2,
      orientedShapeMatrix r n p *ᵥ ofLp (u β) = κ β • ofLp (u β) := fun β ↦ by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hSβ : TauCeti.shapeOperator r p (n p) (u β) = κ β • u β := by
      fin_cases β <;> [exact hSu₁; exact hSu₂]
    ext i
    have hv := congrFun (LinearMap.toMatrix_mulVec_repr b b
      (TauCeti.shapeOperator r p (n p)) (u β)) i
    rw [show b.repr (u β) = ofLp (u β) by
      ext j; simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr],
      ← h.orientedShapeMatrix_eq_toMatrix_shapeOperator, hSβ] at hv
    simpa [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using hv
  have hPB : Pᵀ * orientedSecondFundForm r n p * P = Matrix.diagonal ![k₁, k₂] := by
    have hdet := (isUnit_firstFundForm_det_iff r p).mpr h.normalCross_ne_zero
    have hIS : firstFundForm r p * orientedShapeMatrix r n p = orientedSecondFundForm r n p := by
      rw [orientedShapeMatrix_def, Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
    ext α β
    rw [← hIS, hquad, ← Matrix.mulVec_mulVec, hSu_mat β, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, ← inner_fderiv_eq_dotProduct_firstFundForm_mulVec, hfu α, hfu β, hee α β]
    fin_cases α <;> fin_cases β <;> simp [κ]
  have hproj_u : ∀ α : Fin 2,
      ∑ i : Fin 2, (u α) i * inner ℝ (paramTangent r p i) a = ![a₁, a₂] α := fun α ↦ by
    have hsum : ∑ i : Fin 2, (u α) i * inner ℝ (paramTangent r p i) a =
        inner ℝ (fderiv ℝ r p (u α)) a := by
      rw [fderiv_eq_sum_paramTangent]
      simp [Fin.sum_univ_two, inner_add_left, real_inner_smul_left]
    rw [hsum, hfu α, real_inner_comm]
    fin_cases α <;> rfl
  have hPG : Pᵀ * virtualFirstFundForm r a p * P =
      Matrix.of ![![1 - a₁ ^ 2, -a₁ * a₂], ![-a₁ * a₂, 1 - a₂ ^ 2]] := by
    ext α β
    rw [hquad]
    have hsplit : ofLp (u α) ⬝ᵥ (virtualFirstFundForm r a p *ᵥ ofLp (u β)) =
        (Pᵀ * firstFundForm r p * P) α β -
          (∑ i : Fin 2, (u α) i * inner ℝ (paramTangent r p i) a) *
            (∑ j : Fin 2, (u β) j * inner ℝ (paramTangent r p j) a) := by
      rw [hquad]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, virtualFirstFundForm_apply]
      ring
    rw [hsplit, hPI, hproj_u α, hproj_u β]
    fin_cases α <;> fin_cases β <;> simp <;> ring
  have hw_orth : inner ℝ (tangentialProj (n p) a) (n p) = 0 :=
    inner_tangentialProj_normal h.norm_normal a
  obtain ⟨hw_decomp, hw_II⟩ := hw (tangentialProj (n p) a) hw_orth
  have hwe₁ : inner ℝ (tangentialProj (n p) a) e₁ = a₁ := by
    rw [tangentialProj_def, inner_sub_left, real_inner_smul_left, real_inner_comm e₁ (n p), he₁n]
    ring
  have hwe₂ : inner ℝ (tangentialProj (n p) a) e₂ = a₂ := by
    rw [tangentialProj_def, inner_sub_left, real_inner_smul_left, real_inner_comm e₂ (n p), he₂n]
    ring
  have hsq_sum : a₁ ^ 2 + a₂ ^ 2 + inner ℝ a (n p) ^ 2 = 1 := by
    have hnorm_w : ‖tangentialProj (n p) a‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hw_decomp, hwe₁, hwe₂]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq e₁, he₁,
        real_inner_self_eq_norm_sq e₂, he₂, he₁₂, real_inner_comm e₁ e₂, he₁₂]
      ring
    have hnorm_proj := norm_tangentialProj_sq h.norm_normal a
    rw [ha, one_pow, hnorm_w] at hnorm_proj
    linarith
  refine ⟨P, k₁, k₂, a₁, a₂, hPI, hPB, hPG, hsq_sum, hH, hK, ?_⟩
  rwa [hwe₁, hwe₂] at hw_II

/-- Determinant identity $\det g^*(p) = \det g(p) \cdot \langle \mathbf{a}, \mathbf{n}(p)
\rangle^2$ for `virtualFirstFundForm` at an oriented regular frontal point with `‖a‖ = 1`. -/
theorem IsRegularFrontalAt.virtualFirstFundForm_det
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1) :
    (virtualFirstFundForm r a p).det = (firstFundForm r p).det * inner ℝ a (n p) ^ 2 := by
  obtain ⟨P, _, _, a₁, a₂, hPI, _, hPG, hsq, _, _, _⟩ := principalFrame_congruence h ha
  have hdetI : (firstFundForm r p).det * P.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hPI
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    linarith
  have hdetG : (virtualFirstFundForm r a p).det * P.det ^ 2 = inner ℝ a (n p) ^ 2 := by
    have hd := congrArg Matrix.det hPG
    have hrhs : (Matrix.of ![![1 - a₁ ^ 2, -a₁ * a₂], ![-a₁ * a₂, 1 - a₂ ^ 2]]).det =
        inner ℝ a (n p) ^ 2 := by
      rw [Matrix.det_fin_two]
      dsimp
      linear_combination -hsq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hrhs] at hd
    linarith
  linear_combination (firstFundForm r p).det * hdetG - (virtualFirstFundForm r a p).det * hdetI

/-- Under non-grazing incidence `inner ℝ a (n p) ≠ 0` with `‖a‖ = 1`, `virtualFirstFundForm r a p`
is positive definite at any oriented regular frontal point. -/
theorem IsRegularFrontalAt.virtualFirstFundForm_posDef
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1)
    (han : inner ℝ a (n p) ≠ 0) :
    (virtualFirstFundForm r a p).PosDef := by
  have hpsd : (virtualFirstFundForm r a p).PosSemidef := by
    rw [virtualFirstFundForm_eq_gram ha]
    exact Matrix.posSemidef_gram ℝ _
  rw [hpsd.posDef_iff_det_ne_zero, IsRegularFrontalAt.virtualFirstFundForm_det h ha]
  exact mul_ne_zero h.firstFundForm_posDef.det_pos.ne' (pow_ne_zero 2 han)

/-- Virtual second fundamental form matrix
$B_{ij}^*(p) = -2 \langle \mathbf{a}, \mathbf{n}(p) \rangle B_{ij}(p)$ for a flat incident front. -/
def flatVirtualSecondFundForm (r n : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-2 * inner ℝ a (n p)) • orientedSecondFundForm r n p

/-- Definitional unfolding of `WaveFront.flatVirtualSecondFundForm`. -/
theorem flatVirtualSecondFundForm_def (r n : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) :
    flatVirtualSecondFundForm r n a p = (-2 * inner ℝ a (n p)) • orientedSecondFundForm r n p := rfl

/-- Entrywise evaluation of `WaveFront.flatVirtualSecondFundForm`. -/
@[simp, grind =] theorem flatVirtualSecondFundForm_apply
    (r n : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) (i j : Fin 2) :
    flatVirtualSecondFundForm r n a p i j =
      -2 * inner ℝ a (n p) * orientedSecondFundForm r n p i j := rfl

/-- Symmetry of `WaveFront.flatVirtualSecondFundForm` at any $C^2$ surface point. -/
theorem flatVirtualSecondFundForm_isSymm {r : ℝ² → ℝ³} {p : ℝ²}
    (hr : ContDiffAt ℝ 2 r p) (n : ℝ² → ℝ³) (a : ℝ³) :
    (flatVirtualSecondFundForm r n a p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, flatVirtualSecondFundForm_apply,
    (orientedSecondFundForm_isSymm hr n).apply i j]

/-- Virtual Weingarten matrix $A^*(p) = (g^*(p))^{-1} B^*(p)$ of a reflected flat front. -/
def flatVirtualWeingarten (r n : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  (virtualFirstFundForm r a p)⁻¹ * flatVirtualSecondFundForm r n a p

/-- Definitional unfolding of `WaveFront.flatVirtualWeingarten`. -/
theorem flatVirtualWeingarten_def (r n : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) :
    flatVirtualWeingarten r n a p =
      (virtualFirstFundForm r a p)⁻¹ * flatVirtualSecondFundForm r n a p := rfl

private lemma paramTangent_flatReflectedFront {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hn : DifferentiableAt ℝ n p)
    (a : ℝ³) (L : ℝ) (i : Fin 2) :
    paramTangent (flatReflectedFront r n a L) p i =
      paramTangent r p i - inner ℝ (paramTangent r p i) a • flatReflectedDir n a p +
        flatPathAfterReflection r a L p • paramTangent (flatReflectedDir n a) p i := by
  have hd : HasFDerivAt (flatReflectedFront r n a L)
      (fderiv ℝ r p + (flatPathAfterReflection r a L p • fderiv ℝ (flatReflectedDir n a) p +
        (fderiv ℝ (flatPathAfterReflection r a L) p).smulRight (flatReflectedDir n a p))) p :=
    hr.hasFDerivAt.add
      ((differentiableAt_flatPathAfterReflection hr a L).hasFDerivAt.smul
        (differentiableAt_flatReflectedDir hn a).hasFDerivAt)
  rw [paramTangent_def, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_flatPathAfterReflection hr, ← paramTangent_def]
  module

/-- Exact $\lambda$-dependent bilinear expansion of the first fundamental form of
`flatReflectedFront r n a L` at an oriented regular frontal point with `‖a‖ = 1`. -/
theorem IsRegularFrontalAt.firstFundForm_flatReflectedFront
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1)
    (L : ℝ) (i j : Fin 2) :
    firstFundForm (flatReflectedFront r n a L) p i j =
      firstFundForm r p i j +
        4 * flatPathAfterReflection r a L p * inner ℝ a (n p) *
          orientedSecondFundForm r n p i j +
        flatPathAfterReflection r a L p ^ 2 *
          firstFundForm (flatReflectedDir n a) p i j -
        inner ℝ (paramTangent r p i) a * inner ℝ (paramTangent r p j) a := by
  have hr := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hn := h.contDiffAt_normal.differentiableAt one_ne_zero
  have hb_norm : inner ℝ (flatReflectedDir n a p) (flatReflectedDir n a p) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_flatReflectedDir h.norm_normal, ha, one_pow]
  have hdb_orth : ∀ k : Fin 2,
      inner ℝ (paramTangent (flatReflectedDir n a) p k) (flatReflectedDir n a p) = 0 := fun k ↦ by
    rw [paramTangent_def]
    exact inner_fderiv_flatReflectedDir_self (h.eventually_ortho.mono fun _ hq ↦ hq.1) a _
  have hdb_orth' : ∀ k : Fin 2,
      inner ℝ (flatReflectedDir n a p) (paramTangent (flatReflectedDir n a) p k) = 0 := fun k ↦ by
    rw [real_inner_comm]
    exact hdb_orth k
  have hrb : ∀ k : Fin 2,
      inner ℝ (paramTangent r p k) (flatReflectedDir n a p) = inner ℝ (paramTangent r p k) a :=
    fun k ↦ inner_paramTangent_flatReflectedDir (h.inner_paramTangent_normal k) a
  have hrb' : ∀ k : Fin 2,
      inner ℝ (flatReflectedDir n a p) (paramTangent r p k) = inner ℝ (paramTangent r p k) a :=
    fun k ↦ by rw [real_inner_comm]; exact hrb k
  have hrdb_ij : inner ℝ (paramTangent r p i) (paramTangent (flatReflectedDir n a) p j) =
      2 * inner ℝ a (n p) * orientedSecondFundForm r n p i j := by
    have hij := IsRegularFrontalAt.inner_paramTangent_deriv_flatReflectedDir h a i j
    linarith
  have hrdb_ji : inner ℝ (paramTangent (flatReflectedDir n a) p i) (paramTangent r p j) =
      2 * inner ℝ a (n p) * orientedSecondFundForm r n p i j := by
    rw [real_inner_comm]
    have hji := IsRegularFrontalAt.inner_paramTangent_deriv_flatReflectedDir h a j i
    rw [(orientedSecondFundForm_isSymm h.contDiffAt_surface n).apply i j] at hji
    linarith
  rw [firstFundForm_apply, paramTangent_flatReflectedFront hr hn a L i,
    paramTangent_flatReflectedFront hr hn a L j]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hb_norm, hdb_orth i, hdb_orth' j,
    hrb i, hrb' j, hrdb_ij, hrdb_ji, firstFundForm_apply]
  ring

/-- Exact $\lambda$-dependent Weingarten pairing
$-\langle \partial_i \boldsymbol\rho(p), \partial_j \mathbf{b}(p) \rangle =
-2 \langle \mathbf{a}, \mathbf{n}(p) \rangle B_{ij}(p) - \lambda(p) b_{ij}^*(p)$ for
`flatReflectedFront`. -/
theorem IsRegularFrontalAt.neg_inner_paramTangent_flatReflectedFront
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (a : ℝ³)
    (L : ℝ) (i j : Fin 2) :
    -inner ℝ (paramTangent (flatReflectedFront r n a L) p i)
        (paramTangent (flatReflectedDir n a) p j) =
      -2 * inner ℝ a (n p) * orientedSecondFundForm r n p i j -
        flatPathAfterReflection r a L p * firstFundForm (flatReflectedDir n a) p i j := by
  have hr := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hn := h.contDiffAt_normal.differentiableAt one_ne_zero
  have hdb_orth : inner ℝ (flatReflectedDir n a p) (paramTangent (flatReflectedDir n a) p j) =
      0 := by
    rw [real_inner_comm, paramTangent_def]
    exact inner_fderiv_flatReflectedDir_self (h.eventually_ortho.mono fun _ hq ↦ hq.1) a _
  have hrdb := IsRegularFrontalAt.inner_paramTangent_deriv_flatReflectedDir h a i j
  rw [paramTangent_flatReflectedFront hr hn a L i, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hdb_orth, firstFundForm_apply]
  linarith

/-- When `n` is $C^2$ at `p`, `orientedSecondFundForm` of the reflected front `(ρ, b)` equals
`-2 * inner ℝ a (n p) * orientedSecondFundForm r n p i j -
flatPathAfterReflection r a L p * firstFundForm (flatReflectedDir n a) p i j`. -/
theorem IsRegularFrontalAt.orientedSecondFundForm_flatReflectedFront
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hn2 : ContDiffAt ℝ 2 n p)
    {a : ℝ³} (ha : ‖a‖ = 1) (L : ℝ) (i j : Fin 2) :
    orientedSecondFundForm (flatReflectedFront r n a L) (flatReflectedDir n a) p i j =
      -2 * inner ℝ a (n p) * orientedSecondFundForm r n p i j -
        flatPathAfterReflection r a L p * firstFundForm (flatReflectedDir n a) p i j := by
  have hρ_cd : ContDiffAt ℝ 2 (flatReflectedFront r n a L) p :=
    h.contDiffAt_surface.add
      ((contDiffAt_flatPathAfterReflection h.contDiffAt_surface a L).smul
        (contDiffAt_flatReflectedDir hn2 a))
  have hb_diff : DifferentiableAt ℝ (flatReflectedDir n a) p :=
    differentiableAt_flatReflectedDir (h.contDiffAt_normal.differentiableAt one_ne_zero) a
  have hr_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ r q :=
    (h.contDiffAt_surface.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hn_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ n q :=
    (h.contDiffAt_normal.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero
  have hnorm_nhds : ∀ᶠ q in 𝓝 p, ∀ᶠ z in 𝓝 q, ‖n z‖ = 1 :=
    (h.eventually_ortho.mono fun _ hq ↦ hq.1).eventually_nhds
  have horth_ρ : ∀ᶠ q in 𝓝 p,
      inner ℝ (partialU (flatReflectedFront r n a L) q) (flatReflectedDir n a q) = 0 ∧
        inner ℝ (partialV (flatReflectedFront r n a L) q) (flatReflectedDir n a q) = 0 := by
    filter_upwards [hr_ev, hn_ev, hnorm_nhds, h.eventually_ortho] with q hrq hnq hnz hqo
    refine ⟨?_, ?_⟩
    · rw [partialU_def]
      exact inner_fderiv_flatReflectedFront_dir_of_ortho hrq hnq hnz hqo.2 ha L _
    · rw [partialV_def]
      exact inner_fderiv_flatReflectedFront_dir_of_ortho hrq hnq hnz hqo.2 ha L _
  rw [orientedSecondFundForm_eq_neg_inner_paramTangent hρ_cd hb_diff horth_ρ,
    IsRegularFrontalAt.neg_inner_paramTangent_flatReflectedFront h a L i j]

/-- At the initial reflection parameter $L = \langle \mathbf{r}(p), \mathbf{a} \rangle$ where
$\lambda(p) = 0$, the first fundamental form of `flatReflectedFront` agrees with
`virtualFirstFundForm r a p`. -/
theorem IsRegularFrontalAt.firstFundForm_flatReflectedFront_initial
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1) :
    firstFundForm (flatReflectedFront r n a (inner ℝ (r p) a)) p = virtualFirstFundForm r a p := by
  ext i j
  rw [IsRegularFrontalAt.firstFundForm_flatReflectedFront h ha, virtualFirstFundForm_apply,
    flatPathAfterReflection_apply, sub_self]
  ring

/-- At the initial reflection parameter $L = \langle \mathbf{r}(p), \mathbf{a} \rangle$ where
$\lambda(p) = 0$ and `n` is $C^2$ at `p`, the oriented second fundamental form of
`flatReflectedFront` agrees with `flatVirtualSecondFundForm r n a p`. -/
theorem IsRegularFrontalAt.orientedSecondFundForm_flatReflectedFront_initial
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) (hn2 : ContDiffAt ℝ 2 n p)
    {a : ℝ³} (ha : ‖a‖ = 1) :
    orientedSecondFundForm (flatReflectedFront r n a (inner ℝ (r p) a)) (flatReflectedDir n a) p =
      flatVirtualSecondFundForm r n a p := by
  ext i j
  rw [IsRegularFrontalAt.orientedSecondFundForm_flatReflectedFront h hn2 ha,
    flatVirtualSecondFundForm_apply, flatPathAfterReflection_apply, sub_self]
  ring

/-- Striction / principal-direction triple-product invariance
$\langle \partial_X \boldsymbol\rho \times \partial_X \mathbf{b}, \mathbf{b} \rangle =
\langle \partial_X \mathbf{r} \times \partial_X \mathbf{b}, \mathbf{b} \rangle$, independent of the
path parameter `L`. -/
theorem tripleProduct3_fderiv_flatReflectedFront {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : DifferentiableAt ℝ r p) (hn : DifferentiableAt ℝ n p) (a : ℝ³) (L : ℝ) (X : ℝ²) :
    tripleProduct3 (fderiv ℝ (flatReflectedFront r n a L) p X)
        (fderiv ℝ (flatReflectedDir n a) p X) (flatReflectedDir n a p) =
      tripleProduct3 (fderiv ℝ r p X) (fderiv ℝ (flatReflectedDir n a) p X)
        (flatReflectedDir n a p) := by
  rw [flatReflectedFront_def]
  exact tripleProduct3_fderiv_offset hr (differentiableAt_flatReflectedDir hn a)
    (differentiableAt_flatPathAfterReflection hr a L) X

/-- Focal reduction for a reflected flat incident front: at an oriented regular frontal point with
`‖a‖ = 1` and `inner ℝ a (n p) ≠ 0`, the pointwise focal set of `flatReflectedFront r n a L` is
independent of `L` (agreeing with $L = \langle \mathbf{r}(p), \mathbf{a} \rangle$, i.e.
$\lambda(p) = 0$) and is determined by the generalized eigenvalue pencil
`(flatVirtualSecondFundForm r n a p - k • virtualFirstFundForm r a p).det = 0`, equivalently by the
eigenvalues of `flatVirtualWeingarten r n a p`. -/
theorem frontalFocalSet_flatReflectedFront {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1) (han : inner ℝ a (n p) ≠ 0) (L : ℝ) :
    (frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
      {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧
        (flatVirtualSecondFundForm r n a p - k • virtualFirstFundForm r a p).det = 0 ∧
        ξ = r p + k⁻¹ • flatReflectedDir n a p}) ∧
    (frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
      {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧
        (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
        ξ = r p + k⁻¹ • flatReflectedDir n a p}) ∧
    (frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
      frontalFocalSet (flatReflectedFront r n a (inner ℝ (r p) a)) (flatReflectedDir n a) p) := by
  have heik_focal : ∀ L' : ℝ,
      (frontalFocalSet (flatReflectedFront r n a L') (flatReflectedDir n a) p =
        {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧
          (flatVirtualSecondFundForm r n a p - k • virtualFirstFundForm r a p).det = 0 ∧
          ξ = r p + k⁻¹ • flatReflectedDir n a p}) ∧
      (frontalFocalSet (flatReflectedFront r n a L') (flatReflectedDir n a) p =
        {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧
          (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
          ξ = r p + k⁻¹ • flatReflectedDir n a p}) := fun L' ↦ by
    have hr := h.contDiffAt_surface.differentiableAt (by norm_num)
    have hn := h.contDiffAt_normal.differentiableAt one_ne_zero
    have heik := frontalFocalSet_eikonal_offset hr (differentiableAt_flatReflectedDir hn a)
      (differentiableAt_flatPathAfterReflection hr a L')
      (by rw [norm_flatReflectedDir h.norm_normal, ha])
      (inner_fderiv_flatReflectedDir_self (h.eventually_ortho.mono fun _ hq ↦ hq.1) a)
      (eikonal_flatPathAfterReflection hr h.eventually_ortho.self_of_nhds.2 a L')
    have hG_eq : (Matrix.of fun i j ↦
        inner ℝ (paramTangent r p i) (paramTangent r p j) -
          inner ℝ (paramTangent r p i) (flatReflectedDir n a p) *
            inner ℝ (paramTangent r p j) (flatReflectedDir n a p)) =
        virtualFirstFundForm r a p := by
      ext i j
      rw [Matrix.of_apply, virtualFirstFundForm_apply, firstFundForm_apply,
        inner_paramTangent_flatReflectedDir (h.inner_paramTangent_normal i),
        inner_paramTangent_flatReflectedDir (h.inner_paramTangent_normal j)]
    have hB_eq : (Matrix.of fun i j ↦
        -inner ℝ (paramTangent r p i) (paramTangent (flatReflectedDir n a) p j)) =
        flatVirtualSecondFundForm r n a p := by
      ext i j
      rw [Matrix.of_apply, flatVirtualSecondFundForm_apply,
        IsRegularFrontalAt.inner_paramTangent_deriv_flatReflectedDir h]
    dsimp only at heik
    rw [← flatReflectedFront_def, hG_eq, hB_eq, ← flatVirtualWeingarten_def] at heik
    exact heik.2.2 (IsRegularFrontalAt.virtualFirstFundForm_posDef h ha han)
  exact ⟨(heik_focal L).1, (heik_focal L).2,
    (heik_focal L).1.trans (heik_focal (inner ℝ (r p) a)).1.symm⟩

end VirtualFormsAndFocalReduction

/-! ### 3. Incidence angle, characteristic quadratic, and reflected caustics -/

section CharacteristicEquationAndCaustics

/-- Angle $\theta = \arccos \langle \mathbf{a}, \mathbf{n} \rangle$ between an incident direction
`a` and a normal vector `n`. -/
def incidenceAngle (n a : ℝ³) : ℝ := Real.arccos (inner ℝ a n)

/-- Definitional unfolding of `WaveFront.incidenceAngle`. -/
theorem incidenceAngle_def (n a : ℝ³) : incidenceAngle n a = Real.arccos (inner ℝ a n) := rfl

/-- For unit vectors `n` and `a`, $\cos(\mathrm{incidenceAngle}\;n\;a) = \langle a, n \rangle$. -/
theorem cos_incidenceAngle {n a : ℝ³} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1) :
    Real.cos (incidenceAngle n a) = inner ℝ a n := by
  have habs : |inner ℝ a n| ≤ 1 := by
    calc |inner ℝ a n| ≤ ‖a‖ * ‖n‖ := abs_real_inner_le_norm a n
      _ = 1 := by rw [ha, hn, mul_one]
  rw [incidenceAngle_def]; exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

/-- For unit vectors `n` and `a`, $\sin^2(\mathrm{incidenceAngle}\;n\;a) = 1 - \langle a, n
\rangle^2$. -/
theorem sin_sq_incidenceAngle {n a : ℝ³} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1) :
    Real.sin (incidenceAngle n a) ^ 2 = 1 - inner ℝ a n ^ 2 := by
  rw [Real.sin_sq, cos_incidenceAngle hn ha]

/-- For unit vectors `n` and `a`, $\tan^2(\mathrm{incidenceAngle}\;n\;a) = (1 - \langle a, n
\rangle^2) / \langle a, n \rangle^2$. -/
theorem tan_sq_incidenceAngle {n a : ℝ³} (hn : ‖n‖ = 1) (ha : ‖a‖ = 1) :
    Real.tan (incidenceAngle n a) ^ 2 = (1 - inner ℝ a n ^ 2) / inner ℝ a n ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow, sin_sq_incidenceAngle hn ha, cos_incidenceAngle hn ha]

/-- Characteristic quadratic polynomial
$k^2 + 2 \cos\theta \, (2 H + k_n(a_t) \tan^2\theta) k + 4 K$ governing the virtual principal
curvatures $k$ of a flat wave front reflected by `(r, n)` at `p`. -/
def flatCausticQuadratic (r n : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) (k : ℝ) : ℝ :=
  let θ := incidenceAngle (n p) a
  k ^ 2 + 2 * Real.cos θ * (2 * orientedMeanCurvature r n p +
    ambientNormalCurvature r n p (tangentialProj (n p) a) * Real.tan θ ^ 2) * k +
    4 * orientedGaussCurvature r n p

/-- Definitional unfolding of `WaveFront.flatCausticQuadratic`. -/
theorem flatCausticQuadratic_def (r n : ℝ² → ℝ³) (a : ℝ³) (p : ℝ²) (k : ℝ) :
    flatCausticQuadratic r n a p k =
      let θ := incidenceAngle (n p) a
      k ^ 2 + 2 * Real.cos θ * (2 * orientedMeanCurvature r n p +
        ambientNormalCurvature r n p (tangentialProj (n p) a) * Real.tan θ ^ 2) * k +
        4 * orientedGaussCurvature r n p := rfl

/-- Inner-product / ambient second fundamental form representation of `flatCausticQuadratic` for
unit vectors `n p` and `a` with `inner ℝ a (n p) ≠ 0`. -/
theorem flatCausticQuadratic_eq_ambientSecondFundForm
    (r : ℝ² → ℝ³) {n : ℝ² → ℝ³} {a : ℝ³} {p : ℝ²}
    (hn : ‖n p‖ = 1) (ha : ‖a‖ = 1) (han : inner ℝ a (n p) ≠ 0) (k : ℝ) :
    flatCausticQuadratic r n a p k =
      k ^ 2 + 2 * inner ℝ a (n p) * (2 * orientedMeanCurvature r n p +
        ambientSecondFundForm r n p (tangentialProj (n p) a) / inner ℝ a (n p) ^ 2) * k +
        4 * orientedGaussCurvature r n p := by
  have hproj : 1 - inner ℝ a (n p) ^ 2 = ‖tangentialProj (n p) a‖ ^ 2 := by
    rw [norm_tangentialProj_sq hn a, ha, one_pow]
  rw [flatCausticQuadratic_def]; dsimp only
  rw [cos_incidenceAngle hn ha, tan_sq_incidenceAngle hn ha, hproj,
    ← ambientNormalCurvature_mul_norm_sq r n p (tangentialProj (n p) a)]
  field_simp [han]

/-- Characteristic polynomial identity $\det(A^*(p) - k I_2) = \mathrm{flatCausticQuadratic}\;r\;n
\;a\;p\;k$ at an oriented regular frontal point under non-grazing unit incidence. -/
theorem IsRegularFrontalAt.det_flatVirtualWeingarten_sub_smul
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1)
    (han : inner ℝ a (n p) ≠ 0) (k : ℝ) :
    (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      flatCausticQuadratic r n a p k := by
  obtain ⟨P, k₁, k₂, a₁, a₂, _, hPB, hPG, hsq, hH, hK, hw_II⟩ := principalFrame_congruence h ha
  set a₃ := inner ℝ a (n p)
  set G := virtualFirstFundForm r a p
  set B := flatVirtualSecondFundForm r n a p
  have hG_unit : IsUnit G.det :=
    (IsRegularFrontalAt.virtualFirstFundForm_posDef h ha han).det_pos.ne'.isUnit
  have hmul : Pᵀ * G * (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * P =
      (-2 * a₃) • Matrix.diagonal ![k₁, k₂] -
        k • Matrix.of ![![1 - a₁ ^ 2, -a₁ * a₂], ![-a₁ * a₂, 1 - a₂ ^ 2]] := by
    have hGB : G * (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        B - k • G := by
      rw [flatVirtualWeingarten_def, Matrix.mul_sub,
        Matrix.mul_nonsing_inv_cancel_left _ _ hG_unit, Matrix.mul_smul, Matrix.mul_one]
    calc
      Pᵀ * G * (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * P
          = Pᵀ * (G * (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ))) * P :=
        by simp only [Matrix.mul_assoc]
      _ = Pᵀ * B * P - k • (Pᵀ * G * P) := by
        rw [hGB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (-2 * a₃) • Matrix.diagonal ![k₁, k₂] -
          k • Matrix.of ![![1 - a₁ ^ 2, -a₁ * a₂], ![-a₁ * a₂, 1 - a₂ ^ 2]] := by
        rw [hPG, show Pᵀ * B * P = (-2 * a₃) • (Pᵀ * orientedSecondFundForm r n p * P) by
          dsimp only [B, a₃]; rw [flatVirtualSecondFundForm_def, Matrix.mul_smul, Matrix.smul_mul],
          hPB]
  have hdet_PGP : (Pᵀ * G * P).det = a₃ ^ 2 := by
    rw [hPG, Matrix.det_fin_two]
    dsimp
    linear_combination -hsq
  have hdet_lhs : (Pᵀ * G * (flatVirtualWeingarten r n a p -
      k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * P).det =
      a₃ ^ 2 * (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, ← hdet_PGP, Matrix.det_mul, Matrix.det_mul]
    ring
  have hdet_rhs : ((-2 * a₃) • Matrix.diagonal ![k₁, k₂] -
      k • Matrix.of ![![1 - a₁ ^ 2, -a₁ * a₂], ![-a₁ * a₂, 1 - a₂ ^ 2]]).det =
      a₃ ^ 2 * flatCausticQuadratic r n a p k := by
    have hrhs_expand : a₃ ^ 2 * flatCausticQuadratic r n a p k =
        a₃ ^ 2 * k ^ 2 + 2 * a₃ * (a₃ ^ 2 * (k₁ + k₂) + a₁ ^ 2 * k₁ + a₂ ^ 2 * k₂) * k +
          4 * a₃ ^ 2 * k₁ * k₂ := by
      rw [flatCausticQuadratic_eq_ambientSecondFundForm r h.norm_normal ha han k,
        show inner ℝ a (n p) = a₃ from rfl, ← hH, ← hK, hw_II]
      field_simp [han]
      ring
    rw [hrhs_expand, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
    dsimp
    linear_combination -(k ^ 2 + 2 * a₃ * (k₁ + k₂) * k) * hsq
  have heq : a₃ ^ 2 * (flatVirtualWeingarten r n a p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      a₃ ^ 2 * flatCausticQuadratic r n a p k := by
    rw [← hdet_lhs, hmul, hdet_rhs]
  exact mul_left_cancel₀ (pow_ne_zero 2 han) heq

/-- Root-factorization caustic formula: if `flatCausticQuadratic r n a p k = (k - k₁) * (k - k₂)`,
then `frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p` consists precisely of
the points `r p + kᵢ⁻¹ • flatReflectedDir n a p` corresponding to nonzero roots `kᵢ ≠ 0`. -/
theorem IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1)
    (han : inner ℝ a (n p) ≠ 0) {k₁ k₂ : ℝ}
    (hfac : ∀ k : ℝ, flatCausticQuadratic r n a p k = (k - k₁) * (k - k₂)) (L : ℝ) :
    frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
      {ξ : ℝ³ | (k₁ ≠ 0 ∧ ξ = r p + k₁⁻¹ • flatReflectedDir n a p) ∨
        (k₂ ≠ 0 ∧ ξ = r p + k₂⁻¹ • flatReflectedDir n a p)} := by
  rw [(frontalFocalSet_flatReflectedFront h ha han L).2.1]
  ext ξ
  simp only [Set.mem_ofPred_eq, IsRegularFrontalAt.det_flatVirtualWeingarten_sub_smul h ha han,
    hfac, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨k, hk, rfl | rfl, hξ⟩
    · exact Or.inl ⟨hk, hξ⟩
    · exact Or.inr ⟨hk, hξ⟩
  · rintro (⟨hk₁, hξ⟩ | ⟨hk₂, hξ⟩)
    · exact ⟨k₁, hk₁, Or.inl rfl, hξ⟩
    · exact ⟨k₂, hk₂, Or.inr rfl, hξ⟩

/-- Specialization of `frontalFocalSet_flatReflectedFront_of_factor` when both roots `k₁, k₂` of
`flatCausticQuadratic` are nonzero, yielding the two reflected caustic sheets
`r p + k₁⁻¹ • b(p)` and `r p + k₂⁻¹ • b(p)`. -/
theorem IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor_ne_zero
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1)
    (han : inner ℝ a (n p) ≠ 0) {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hfac : ∀ k : ℝ, flatCausticQuadratic r n a p k = (k - k₁) * (k - k₂)) (L : ℝ) :
    frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
      {r p + k₁⁻¹ • flatReflectedDir n a p, r p + k₂⁻¹ • flatReflectedDir n a p} := by
  rw [IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor h ha han hfac L]
  ext ξ; simp [hk₁, hk₂]

/-- Specialization of `frontalFocalSet_flatReflectedFront_of_factor` when `k₁ = 0` and `k₂ ≠ 0`
(the parabolic/cylindrical case where one caustic recedes to infinity), leaving the single finite
caustic point `r p + k₂⁻¹ • b(p)`. -/
theorem IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_zero_left
    {r n : ℝ² → ℝ³} {p : ℝ²} (h : IsRegularFrontalAt r n p) {a : ℝ³} (ha : ‖a‖ = 1)
    (han : inner ℝ a (n p) ≠ 0) {k₁ k₂ : ℝ} (hk₁ : k₁ = 0) (hk₂ : k₂ ≠ 0)
    (hfac : ∀ k : ℝ, flatCausticQuadratic r n a p k = (k - k₁) * (k - k₂)) (L : ℝ) :
    frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
      {r p + k₂⁻¹ • flatReflectedDir n a p} := by
  rw [IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor h ha han hfac L]
  ext ξ; simp [hk₁, hk₂]

/-- Existence and explicit parameterization of the two caustics of a reflected flat incident front:
at an oriented regular frontal point of nonzero Gaussian curvature under non-grazing unit
incidence, `flatCausticQuadratic r n a p` splits over `ℝ` into two nonzero roots `k₁, k₂`, and for
every path parameter `L` the focal set of `flatReflectedFront r n a L` at `p` is
`{r p + k₁⁻¹ • flatReflectedDir n a p, r p + k₂⁻¹ • flatReflectedDir n a p}`. -/
theorem exists_flatReflectedCaustics {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hK : orientedGaussCurvature r n p ≠ 0)
    {a : ℝ³} (ha : ‖a‖ = 1) (han : inner ℝ a (n p) ≠ 0) :
    ∃ k₁ k₂ : ℝ, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
      (∀ k : ℝ, flatCausticQuadratic r n a p k = (k - k₁) * (k - k₂)) ∧
      ∀ L : ℝ, frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
        {r p + k₁⁻¹ • flatReflectedDir n a p, r p + k₂⁻¹ • flatReflectedDir n a p} := by
  obtain ⟨k₁, k₂, hfac_det⟩ := exists_real_eigenvalues_inv_mul
    (IsRegularFrontalAt.virtualFirstFundForm_posDef h ha han)
    (flatVirtualSecondFundForm_isSymm h.contDiffAt_surface n a)
  have hfac : ∀ k : ℝ, flatCausticQuadratic r n a p k = (k - k₁) * (k - k₂) := fun k ↦ by
    rw [← IsRegularFrontalAt.det_flatVirtualWeingarten_sub_smul h ha han k,
      flatVirtualWeingarten_def, hfac_det k]
  have hprod : k₁ * k₂ = 4 * orientedGaussCurvature r n p := by
    have h0 := hfac 0; rw [flatCausticQuadratic_def] at h0; dsimp only at h0; linarith
  have hne : k₁ * k₂ ≠ 0 := hprod ▸ mul_ne_zero (by norm_num) hK
  have hk₁ : k₁ ≠ 0 := left_ne_zero_of_mul hne
  have hk₂ : k₂ ≠ 0 := right_ne_zero_of_mul hne
  exact ⟨k₁, k₂, hk₁, hk₂, hfac,
    fun L ↦ IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor_ne_zero h ha han
      hk₁ hk₂ hfac L⟩

/-- Specialization of `exists_flatReflectedCaustics` phrased in terms of unoriented
`ParametricSurface.gaussCurvature r p ≠ 0` and strict illuminating incidence
`inner ℝ a (n p) < 0`. -/
theorem exists_flatReflectedCaustics_of_gaussCurvature_ne_zero {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (hK : gaussCurvature r p ≠ 0)
    {a : ℝ³} (ha : ‖a‖ = 1) (han : inner ℝ a (n p) < 0) :
    ∃ k₁ k₂ : ℝ, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
      (∀ k : ℝ, flatCausticQuadratic r n a p k = (k - k₁) * (k - k₂)) ∧
      ∀ L : ℝ, frontalFocalSet (flatReflectedFront r n a L) (flatReflectedDir n a) p =
        {r p + k₁⁻¹ • flatReflectedDir n a p, r p + k₂⁻¹ • flatReflectedDir n a p} :=
  exists_flatReflectedCaustics h (by rwa [h.orientedGaussCurvature_eq_gaussCurvature]) ha han.ne

end CharacteristicEquationAndCaustics

end

end Papers.arxiv_2501_15015

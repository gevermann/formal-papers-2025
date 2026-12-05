module

public import Papers.arxiv_2501_15015.FlatFront

/-!
# Reflected Caustics of Translation Surfaces (`arXiv:2501.15015v1`, Section 1)

Explicit reflected wave front caustics (catacaustics) for translation surfaces
$\mathbf{r}(x, y) = (x, y, f(x) + h(y))$ in Euclidean $3$-space illuminated by vertical parallel
rays $\mathbf{a} = (0, 0, 1)$, together with global specializations to the hyperbolic paraboloid
$\mathbf{r}(x, y) = (x, y, \frac{1}{2} x^2 - \frac{1}{2} y^2)$ (whose reflected caustics degenerate
into two orthogonal parabolas) and the elliptic paraboloid
$\mathbf{r}(x, y) = (x, y, \frac{1}{2} x^2 + \frac{1}{2} y^2)$ (whose reflected caustics collapse
to the single optical focus $(0, 0, \frac{1}{2})$), following Section 1 of Alexander Yampolsky and
Oleksandr Fursenko, *Caustics of wave fronts reflected by a surface* (`arXiv:2501.15015v1`).

## Main declarations

* **General translation surfaces under vertical illumination**:
  `Papers.arxiv_2501_15015.translationSurf`, `Papers.arxiv_2501_15015.translationNormal`,
  `Papers.arxiv_2501_15015.translationCaustic1`, `Papers.arxiv_2501_15015.translationCaustic2`,
  `Papers.arxiv_2501_15015.translationNormal_eq_neg_unitNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_translationSurf`,
  `Papers.arxiv_2501_15015.inner_vertical_translationNormal_neg`,
  `Papers.arxiv_2501_15015.translation_flatReflectedDir_vertical`,
  `Papers.arxiv_2501_15015.translation_virtualFirstFundForm_vertical`,
  `Papers.arxiv_2501_15015.translation_flatVirtualSecondFundForm_vertical`,
  `Papers.arxiv_2501_15015.translation_flatVirtualWeingarten_vertical`,
  `Papers.arxiv_2501_15015.translation_flatCausticQuadratic_vertical`,
  `Papers.arxiv_2501_15015.frontalFocalSet_translationSurf_vertical`,
  `Papers.arxiv_2501_15015.translation_orientedGaussCurvature`.
* **Hyperbolic paraboloid reflected caustics**:
  `Papers.arxiv_2501_15015.hyperbolicParaboloidSurf`,
  `Papers.arxiv_2501_15015.hyperbolicParaboloidNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_hyperbolicParaboloid`,
  `Papers.arxiv_2501_15015.hyperbolicParaboloid_gaussCurvature_neg`,
  `Papers.arxiv_2501_15015.hyperbolicParaboloid_caustics`,
  `Papers.arxiv_2501_15015.frontalFocalSet_hyperbolicParaboloid_vertical`.
* **Elliptic paraboloid reflected caustics**:
  `Papers.arxiv_2501_15015.ellipticParaboloidSurf`,
  `Papers.arxiv_2501_15015.ellipticParaboloidNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_ellipticParaboloid`,
  `Papers.arxiv_2501_15015.ellipticParaboloid_gaussCurvature_pos`,
  `Papers.arxiv_2501_15015.ellipticParaboloid_caustics`,
  `Papers.arxiv_2501_15015.frontalFocalSet_ellipticParaboloid_vertical`.

## Source correspondence

Section 1 of `CanacausticofSurface.tex` (`arXiv:2501.15015v1`,
Example 1.5, lines 221--263):
* General translation surface $\mathbf{r} = \{x, y, f(x) + h(y)\}$ with $\mathbf{a} = \{0, 0, 1\}$
  (lines 221--249): `Papers.arxiv_2501_15015.translationSurf`,
  `Papers.arxiv_2501_15015.translationNormal`,
  `Papers.arxiv_2501_15015.translationCaustic1`, `Papers.arxiv_2501_15015.translationCaustic2`,
  `Papers.arxiv_2501_15015.translationNormal_eq_neg_unitNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_translationSurf`,
  `Papers.arxiv_2501_15015.inner_vertical_translationNormal_neg`,
  `Papers.arxiv_2501_15015.translation_flatReflectedDir_vertical`,
  `Papers.arxiv_2501_15015.translation_virtualFirstFundForm_vertical`,
  `Papers.arxiv_2501_15015.translation_flatVirtualSecondFundForm_vertical`,
  `Papers.arxiv_2501_15015.translation_flatVirtualWeingarten_vertical`,
  `Papers.arxiv_2501_15015.translation_flatCausticQuadratic_vertical`,
  `Papers.arxiv_2501_15015.frontalFocalSet_translationSurf_vertical`, and
  `Papers.arxiv_2501_15015.translation_orientedGaussCurvature`.
* Hyperbolic paraboloid $\mathbf{r} = \{x, y, \frac{1}{2} x^2 - \frac{1}{2} y^2\}$ (lines
  250--254): `Papers.arxiv_2501_15015.hyperbolicParaboloidSurf`,
  `Papers.arxiv_2501_15015.hyperbolicParaboloidNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_hyperbolicParaboloid`,
  `Papers.arxiv_2501_15015.hyperbolicParaboloid_gaussCurvature_neg`,
  `Papers.arxiv_2501_15015.hyperbolicParaboloid_caustics`, and
  `Papers.arxiv_2501_15015.frontalFocalSet_hyperbolicParaboloid_vertical`.
* Elliptic paraboloid $\mathbf{r} = \{x, y, \frac{1}{2} x^2 + \frac{1}{2} y^2\}$ (line 254):
  `Papers.arxiv_2501_15015.ellipticParaboloidSurf`,
  `Papers.arxiv_2501_15015.ellipticParaboloidNormal`,
  `Papers.arxiv_2501_15015.isRegularFrontalAt_ellipticParaboloid`,
  `Papers.arxiv_2501_15015.ellipticParaboloid_gaussCurvature_pos`,
  `Papers.arxiv_2501_15015.ellipticParaboloid_caustics`, and
  `Papers.arxiv_2501_15015.frontalFocalSet_ellipticParaboloid_vertical`.
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix ParametricSurface Set Topology WaveFront WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_15015

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. General translation surface under vertical parallel illumination -/

section TranslationSurface

/-- Monge parameterization $\mathbf{r}(x, y) = (x, y, f(x) + h(y))$ of the translation surface
generated by profile functions `f, h : ℝ → ℝ`. -/
def translationSurf (f h : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  toLp 2 ![q 0, q 1, f (q 0) + h (q 1)]

/-- Definitional unfolding of `WaveFront.translationSurf`. -/
theorem translationSurf_def (f h : ℝ → ℝ) :
    translationSurf f h = fun q : ℝ² ↦ toLp 2 ![q 0, q 1, f (q 0) + h (q 1)] := rfl

/-- Pointwise evaluation of `WaveFront.translationSurf`. -/
@[simp, grind =] theorem translationSurf_apply (f h : ℝ → ℝ) (q : ℝ²) :
    translationSurf f h q = toLp 2 ![q 0, q 1, f (q 0) + h (q 1)] := rfl

/-- Downward-pointing unit normal vector field
$\mathbf{n}(x, y) = (1 + f'(x)^2 + h'(y)^2)^{-1/2} (f'(x), h'(y), -1)$ of `translationSurf f h`. -/
def translationNormal (f h : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  (Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2))⁻¹ •
    toLp 2 ![deriv f (q 0), deriv h (q 1), -1]

/-- Definitional unfolding of `WaveFront.translationNormal`. -/
theorem translationNormal_def (f h : ℝ → ℝ) :
    translationNormal f h = fun q : ℝ² ↦
      (Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2))⁻¹ •
        toLp 2 ![deriv f (q 0), deriv h (q 1), -1] := rfl

/-- Pointwise evaluation of `WaveFront.translationNormal`. -/
@[simp, grind =] theorem translationNormal_apply (f h : ℝ → ℝ) (q : ℝ²) :
    translationNormal f h q =
      (Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2))⁻¹ •
        toLp 2 ![deriv f (q 0), deriv h (q 1), -1] := rfl

/-- First reflected caustic sheet
$\boldsymbol\xi_1^*(x, y) = \mathbf{r}(x, y) - (2 f''(x))^{-1} (2 f'(x), 2 h'(y),
-1 + f'(x)^2 + h'(y)^2)$ of `translationSurf f h` under vertical parallel illumination. -/
def translationCaustic1 (f h : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  translationSurf f h q -
    (2 * deriv (deriv f) (q 0))⁻¹ •
      toLp 2 ![2 * deriv f (q 0), 2 * deriv h (q 1),
        -1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2]

/-- Definitional unfolding of `WaveFront.translationCaustic1`. -/
theorem translationCaustic1_def (f h : ℝ → ℝ) :
    translationCaustic1 f h = fun q : ℝ² ↦
      translationSurf f h q -
        (2 * deriv (deriv f) (q 0))⁻¹ •
          toLp 2 ![2 * deriv f (q 0), 2 * deriv h (q 1),
            -1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2] := rfl

/-- Pointwise evaluation of `WaveFront.translationCaustic1`. -/
@[simp, grind =] theorem translationCaustic1_apply (f h : ℝ → ℝ) (q : ℝ²) :
    translationCaustic1 f h q =
      translationSurf f h q -
        (2 * deriv (deriv f) (q 0))⁻¹ •
          toLp 2 ![2 * deriv f (q 0), 2 * deriv h (q 1),
            -1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2] := rfl

/-- Second reflected caustic sheet
$\boldsymbol\xi_2^*(x, y) = \mathbf{r}(x, y) - (2 h''(y))^{-1} (2 f'(x), 2 h'(y),
-1 + f'(x)^2 + h'(y)^2)$ of `translationSurf f h` under vertical parallel illumination. -/
def translationCaustic2 (f h : ℝ → ℝ) (q : ℝ²) : ℝ³ :=
  translationSurf f h q -
    (2 * deriv (deriv h) (q 1))⁻¹ •
      toLp 2 ![2 * deriv f (q 0), 2 * deriv h (q 1),
        -1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2]

/-- Definitional unfolding of `WaveFront.translationCaustic2`. -/
theorem translationCaustic2_def (f h : ℝ → ℝ) :
    translationCaustic2 f h = fun q : ℝ² ↦
      translationSurf f h q -
        (2 * deriv (deriv h) (q 1))⁻¹ •
          toLp 2 ![2 * deriv f (q 0), 2 * deriv h (q 1),
            -1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2] := rfl

/-- Pointwise evaluation of `WaveFront.translationCaustic2`. -/
@[simp, grind =] theorem translationCaustic2_apply (f h : ℝ → ℝ) (q : ℝ²) :
    translationCaustic2 f h q =
      translationSurf f h q -
        (2 * deriv (deriv h) (q 1))⁻¹ •
          toLp 2 ![2 * deriv f (q 0), 2 * deriv h (q 1),
            -1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2] := rfl

private lemma translationSurf_eq_sum (f h : ℝ → ℝ) :
    translationSurf f h = fun q : ℝ² ↦
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (f (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 q) +
          h (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 q)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext q; ext k; fin_cases k <;> simp [translationSurf]

private lemma contDiffAt_translationSurf {f h : ℝ → ℝ} {q : ℝ²} {m : WithTop ℕ∞}
    (hf : ContDiffAt ℝ m f (q 0)) (hh : ContDiffAt ℝ m h (q 1)) :
    ContDiffAt ℝ m (translationSurf f h) q := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf0 : ContDiffAt ℝ m (fun p : ℝ² ↦ f (P0 p)) q := hf.comp q P0.contDiff.contDiffAt
  have hh1 : ContDiffAt ℝ m (fun p : ℝ² ↦ h (P1 p)) q := hh.comp q P1.contDiff.contDiffAt
  rw [translationSurf_eq_sum]
  exact (((P0.contDiff.contDiffAt.smul contDiffAt_const).add
    (P1.contDiff.contDiffAt.smul contDiffAt_const)).add ((hf0.add hh1).smul contDiffAt_const))

private lemma differentiableAt_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    DifferentiableAt ℝ (translationSurf f h) q := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf0 : DifferentiableAt ℝ (fun p : ℝ² ↦ f (P0 p)) q := hf.comp q P0.differentiableAt
  have hh1 : DifferentiableAt ℝ (fun p : ℝ² ↦ h (P1 p)) q := hh.comp q P1.differentiableAt
  rw [translationSurf_eq_sum]
  exact ((P0.differentiableAt.smul_const _).add (P1.differentiableAt.smul_const _)).add
    ((hf0.add hh1).smul_const _)

private lemma partialU_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    partialU (translationSurf f h) q = toLp 2 ![1, 0, deriv f (q 0)] := by
  rw [partialU_eq_deriv (differentiableAt_translationSurf hf hh)]
  have hd : HasDerivAt (fun u : ℝ ↦ translationSurf f h (toLp 2 ![u, q 1]))
      (((1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + 0) +
        (deriv f (q 0) + 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (q 0) := by
    rw [show (fun u : ℝ ↦ translationSurf f h (toLp 2 ![u, q 1])) = fun u ↦
        u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          q 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (f u + h (q 1)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext u; ext k; fin_cases k <;> simp [translationSurf]]
    exact (((hasDerivAt_id (q 0)).smul_const _).add (hasDerivAt_const _ _)).add
      ((hf.hasDerivAt.add (hasDerivAt_const _ _)).smul_const _)
  rw [hd.deriv]; ext k; fin_cases k <;> simp

private lemma partialV_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    partialV (translationSurf f h) q = toLp 2 ![0, 1, deriv h (q 1)] := by
  rw [partialV_eq_deriv (differentiableAt_translationSurf hf hh)]
  have hd : HasDerivAt (fun v : ℝ ↦ translationSurf f h (toLp 2 ![q 0, v]))
      ((0 + (1 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        (0 + deriv h (q 1)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (q 1) := by
    rw [show (fun v : ℝ ↦ translationSurf f h (toLp 2 ![q 0, v])) = fun v ↦
        q 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (f (q 0) + h v) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
      funext v; ext k; fin_cases k <;> simp [translationSurf]]
    exact ((hasDerivAt_const _ _).add ((hasDerivAt_id (q 1)).smul_const _)).add
      (((hasDerivAt_const _ _).add hh.hasDerivAt).smul_const _)
  rw [hd.deriv]; ext k; fin_cases k <;> simp

private lemma normalCross_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    normalCross (translationSurf f h) q = toLp 2 ![-deriv f (q 0), -deriv h (q 1), 1] := by
  rw [normalCross_def, ← partialU_eq_paramTangent, ← partialV_eq_paramTangent,
    partialU_translationSurf hf hh, partialV_translationSurf hf hh]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma norm_normalCross_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    ‖normalCross (translationSurf f h) q‖ =
      Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2) := by
  have hw : 0 ≤ 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt hw, normalCross_translationSurf hf hh, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  dsimp; ring

private lemma normalCross_translationSurf_ne_zero {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    normalCross (translationSurf f h) q ≠ 0 := by
  have hpos : 0 < Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact norm_ne_zero_iff.mp (by rw [norm_normalCross_translationSurf hf hh]; exact hpos.ne')

private lemma contDiffAt_one_deriv {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContDiffAt ℝ 2 g t₀) :
    ContDiffAt ℝ 1 (deriv g) t₀ := by
  rw [show deriv g = fun t ↦ fderiv ℝ g t 1 from rfl]
  exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma norm_vertical_unit : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
  simp

private lemma vertical_unit_eq_toLp :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = toLp 2 ![0, 0, 1] := by
  ext k; fin_cases k <;> simp

/-- At any differentiable point of the profile functions `f` and `h`, the downward-pointing normal
`translationNormal f h q` equals `-unitNormal (translationSurf f h) q`. -/
theorem translationNormal_eq_neg_unitNormal {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    translationNormal f h q = -unitNormal (translationSurf f h) q := by
  rw [unitNormal_def, norm_normalCross_translationSurf hf hh, normalCross_translationSurf hf hh,
    translationNormal_apply]
  ext k; fin_cases k <;> simp

/-- For $C^2$ profile functions `f` at `q 0` and `h` at `q 1`, the pair
`(translationSurf f h, translationNormal f h)` is an oriented regular frontal at `q`. -/
theorem isRegularFrontalAt_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1)) :
    IsRegularFrontalAt (translationSurf f h) (translationNormal f h) q := by
  have hr2 : ContDiffAt ℝ 2 (translationSurf f h) q := contDiffAt_translationSurf hf hh
  have hnc : normalCross (translationSurf f h) q ≠ 0 :=
    normalCross_translationSurf_ne_zero (hf.differentiableAt (by norm_num))
      (hh.differentiableAt (by norm_num))
  have hreg_neg := isRegularFrontalAt_neg_unitNormal hr2 hnc
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ f (p 0) :=
    P0.continuous.continuousAt.eventually
      ((hf.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))
  have hh_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ h (p 1) :=
    P1.continuous.continuousAt.eventually
      ((hh.eventually (by simp)).mono fun _ hv ↦ hv.differentiableAt (by norm_num))
  have hev_eq : (fun p ↦ -unitNormal (translationSurf f h) p) =ᶠ[𝓝 q] translationNormal f h :=
    (hf_ev.and hh_ev).mono fun p ⟨hfp, hhp⟩ ↦ (translationNormal_eq_neg_unitNormal hfp hhp).symm
  refine ⟨hr2, hreg_neg.contDiffAt_normal.congr_of_eventuallyEq hev_eq.symm,
    hreg_neg.injective_fderiv, ?_⟩
  filter_upwards [hreg_neg.eventually_ortho, hev_eq] with p hp hpeq
  rwa [← hpeq]

/-- Vertical parallel rays `e₂ = (0, 0, 1)` satisfy strict illuminating incidence
$\langle \mathbf{a}, \mathbf{n}(q) \rangle < 0$ everywhere against `translationNormal f h`. -/
theorem inner_vertical_translationNormal_neg (f h : ℝ → ℝ) (q : ℝ²) :
    inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (translationNormal f h q) < 0 := by
  have hpos : 0 < Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hinn : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (translationNormal f h q) =
      -(Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2))⁻¹ := by
    simp [EuclideanSpace.inner_single_left]
  rw [hinn, neg_lt_zero]
  exact inv_pos.mpr hpos

/-- Explicit reflected ray direction
$\mathbf{b}(x, y) = (1 + f'(x)^2 + h'(y)^2)^{-1} (2 f'(x), 2 h'(y), -1 + f'(x)^2 + h'(y)^2)$ for
vertical parallel illumination `e₂ = (0, 0, 1)` of `translationNormal f h`. -/
theorem translation_flatReflectedDir_vertical (f h : ℝ → ℝ) (q : ℝ²) :
    flatReflectedDir (translationNormal f h) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q =
      (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2)⁻¹ •
        toLp 2 ![2 * deriv f (q 0), 2 * deriv h (q 1),
          -1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2] := by
  set W : ℝ := 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2
  have hW_pos : 0 < W := by positivity
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hsq : (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ = W⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hW_pos.le]
  have hinn : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (translationNormal f h q) =
      -(Real.sqrt W)⁻¹ := by
    simp [W, EuclideanSpace.inner_single_left]
  rw [flatReflectedDir_apply, reflectedRayVec_def, hinn, vertical_unit_eq_toLp,
    translationNormal_apply, smul_smul]
  have hcoeff : 2 * -(Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ = -2 * W⁻¹ := by
    calc 2 * -(Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹
        = -2 * ((Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹) := by ring
      _ = -2 * W⁻¹ := by rw [hsq]
  rw [show 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2 = W from rfl, hcoeff]
  ext k; fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  · ring
  · ring
  · dsimp only [W]; field_simp [hW_ne]; ring

/-- Under vertical parallel illumination `e₂ = (0, 0, 1)`, the virtual first fundamental form of a
differentiable translation surface is the $2 \times 2$ identity matrix `1`. -/
theorem translation_virtualFirstFundForm_vertical {f h : ℝ → ℝ} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (q 0)) (hh : DifferentiableAt ℝ h (q 1)) :
    virtualFirstFundForm (translationSurf f h) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q =
      1 := by
  have h0 : paramTangent (translationSurf f h) q 0 = toLp 2 ![1, 0, deriv f (q 0)] := by
    rw [← partialU_eq_paramTangent, partialU_translationSurf hf hh]
  have h1 : paramTangent (translationSurf f h) q 1 = toLp 2 ![0, 1, deriv h (q 1)] := by
    rw [← partialV_eq_paramTangent, partialV_translationSurf hf hh]
  ext i j
  rw [virtualFirstFundForm_apply, firstFundForm_apply, vertical_unit_eq_toLp, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h0, h1, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      zero_ne_one, one_ne_zero] <;> ring

private lemma paramSecondDeriv_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1)) :
    paramSecondDeriv (translationSurf f h) q 0 0 =
        deriv (deriv f) (q 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
      paramSecondDeriv (translationSurf f h) q 1 0 = 0 ∧
      paramSecondDeriv (translationSurf f h) q 0 1 = 0 ∧
      paramSecondDeriv (translationSurf f h) q 1 1 =
        deriv (deriv h) (q 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : ℝ³ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hf_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ f (p 0) :=
    P0.continuous.continuousAt.eventually
      ((hf.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))
  have hh_ev : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ h (p 1) :=
    P1.continuous.continuousAt.eventually
      ((hh.eventually (by simp)).mono fun _ hv ↦ hv.differentiableAt (by norm_num))
  have hev0 : (fun p ↦ paramTangent (translationSurf f h) p 0) =ᶠ[𝓝 q]
      fun p ↦ e0 + deriv f (P0 p) • e2 :=
    (hf_ev.and hh_ev).mono fun p ⟨hfp, hhp⟩ ↦ by
      dsimp only
      rw [← partialU_eq_paramTangent, partialU_translationSurf hfp hhp]
      ext k; fin_cases k <;> simp [P0, e0, e2]
  have hev1 : (fun p ↦ paramTangent (translationSurf f h) p 1) =ᶠ[𝓝 q]
      fun p ↦ e1 + deriv h (P1 p) • e2 :=
    (hf_ev.and hh_ev).mono fun p ⟨hfp, hhp⟩ ↦ by
      dsimp only
      rw [← partialV_eq_paramTangent, partialV_translationSurf hfp hhp]
      ext k; fin_cases k <;> simp [P1, e1, e2]
  have hdf : HasFDerivAt (fun p : ℝ² ↦ e0 + deriv f (P0 p) • e2)
      ((0 : ℝ² →L[ℝ] ℝ³) + (deriv (deriv f) (q 0) • P0).smulRight e2) q := by
    have hd1 : HasFDerivAt (deriv f ∘ P0) (deriv (deriv f) (P0 q) • P0) q :=
      (((contDiffAt_one_deriv hf).differentiableAt one_ne_zero).hasDerivAt).comp_hasFDerivAt q
        P0.hasFDerivAt
    exact (hasFDerivAt_const e0 q).fun_add (hd1.smul_const e2)
  have hdh : HasFDerivAt (fun p : ℝ² ↦ e1 + deriv h (P1 p) • e2)
      ((0 : ℝ² →L[ℝ] ℝ³) + (deriv (deriv h) (q 1) • P1).smulRight e2) q := by
    have hd1 : HasFDerivAt (deriv h ∘ P1) (deriv (deriv h) (P1 q) • P1) q :=
      (((contDiffAt_one_deriv hh).differentiableAt one_ne_zero).hasDerivAt).comp_hasFDerivAt q
        P1.hasFDerivAt
    exact (hasFDerivAt_const e1 q).fun_add (hd1.smul_const e2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [paramSecondDeriv_def, hev0.fderiv_eq, hdf.fderiv]; simp [P0, e2]
  · rw [paramSecondDeriv_def, hev0.fderiv_eq, hdf.fderiv]; simp [P0, e2]
  · rw [paramSecondDeriv_def, hev1.fderiv_eq, hdh.fderiv]; simp [P1, e2]
  · rw [paramSecondDeriv_def, hev1.fderiv_eq, hdh.fderiv]; simp [P1, e2]

private lemma orientedSecondFundForm_translationSurf {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1)) :
    orientedSecondFundForm (translationSurf f h) (translationNormal f h) q =
      (Real.sqrt (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2))⁻¹ •
        Matrix.diagonal ![-deriv (deriv f) (q 0), -deriv (deriv h) (q 1)] := by
  obtain ⟨h00, h10, h01, h11⟩ := paramSecondDeriv_translationSurf hf hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, orientedSecondFundForm_apply, h00, h10, h01, h11,
      real_inner_smul_left, inner_zero_left, EuclideanSpace.inner_single_left, map_one,
      translationNormal_apply, PiLp.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] <;> ring

/-- Under vertical parallel illumination `e₂ = (0, 0, 1)`, the virtual second fundamental form of a
$C^2$ translation surface is
$\frac{2}{1 + f'(x)^2 + h'(y)^2} \mathrm{diag}(-f''(x), -h''(y))$. -/
theorem translation_flatVirtualSecondFundForm_vertical {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1)) :
    flatVirtualSecondFundForm (translationSurf f h) (translationNormal f h)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q =
      (2 / (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2)) •
        Matrix.diagonal ![-deriv (deriv f) (q 0), -deriv (deriv h) (q 1)] := by
  set W : ℝ := 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2
  have hW_nonneg : 0 ≤ W := by positivity
  have hsq : (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ = W⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hW_nonneg]
  have hinn : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (translationNormal f h q) =
      -(Real.sqrt W)⁻¹ := by
    simp [W, EuclideanSpace.inner_single_left]
  rw [flatVirtualSecondFundForm_def, hinn, orientedSecondFundForm_translationSurf hf hh,
    show 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2 = W from rfl, smul_smul]
  congr 1
  calc -2 * -(Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹
      = 2 * ((Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹) := by ring
    _ = 2 / W := by rw [hsq, div_eq_mul_inv]

/-- Under vertical parallel illumination `e₂ = (0, 0, 1)`, the virtual Weingarten matrix of a
$C^2$ translation surface is
$\frac{2}{1 + f'(x)^2 + h'(y)^2} \mathrm{diag}(-f''(x), -h''(y))$. -/
theorem translation_flatVirtualWeingarten_vertical {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1)) :
    flatVirtualWeingarten (translationSurf f h) (translationNormal f h)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q =
      (2 / (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2)) •
        Matrix.diagonal ![-deriv (deriv f) (q 0), -deriv (deriv h) (q 1)] := by
  rw [flatVirtualWeingarten_def,
    translation_virtualFirstFundForm_vertical (hf.differentiableAt (by norm_num))
      (hh.differentiableAt (by norm_num)),
    inv_one, Matrix.one_mul,
    translation_flatVirtualSecondFundForm_vertical hf hh]

/-- Under vertical parallel illumination `e₂ = (0, 0, 1)`, the characteristic quadratic
`flatCausticQuadratic` of a $C^2$ translation surface factors into
$(k + \frac{2 f''(x)}{1 + f'(x)^2 + h'(y)^2})(k + \frac{2 h''(y)}{1 + f'(x)^2 + h'(y)^2})$. -/
theorem translation_flatCausticQuadratic_vertical {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1)) (k : ℝ) :
    flatCausticQuadratic (translationSurf f h) (translationNormal f h)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q k =
      (k - (-2 * deriv (deriv f) (q 0) / (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2))) *
        (k - (-2 * deriv (deriv h) (q 1) / (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2))) := by
  have hreg := isRegularFrontalAt_translationSurf hf hh
  rw [← IsRegularFrontalAt.det_flatVirtualWeingarten_sub_smul hreg norm_vertical_unit
    (inner_vertical_translationNormal_neg f h q).ne k,
    translation_flatVirtualWeingarten_vertical hf hh, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- Explicit reflected focal set `{translationCaustic1 f h q, translationCaustic2 f h q}` of a
$C^2$ translation surface illuminated by vertical parallel rays `e₂ = (0, 0, 1)` at any point where
`deriv (deriv f) (q 0) ≠ 0` and `deriv (deriv h) (q 1) ≠ 0`, independent of the total path
parameter `L`. -/
theorem frontalFocalSet_translationSurf_vertical {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1))
    (hf'' : deriv (deriv f) (q 0) ≠ 0) (hh'' : deriv (deriv h) (q 1) ≠ 0) (L : ℝ) :
    frontalFocalSet
      (flatReflectedFront (translationSurf f h) (translationNormal f h)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) L)
      (flatReflectedDir (translationNormal f h) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) q =
      {translationCaustic1 f h q, translationCaustic2 f h q} := by
  let a : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set W : ℝ := 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2
  have hW_ne : W ≠ 0 := (by positivity : 0 < W).ne'
  have hreg := isRegularFrontalAt_translationSurf hf hh
  have hk1 : -2 * deriv (deriv f) (q 0) / W ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hf'') hW_ne
  have hk2 : -2 * deriv (deriv h) (q 1) / W ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hh'') hW_ne
  have hfac : ∀ k : ℝ,
      flatCausticQuadratic (translationSurf f h) (translationNormal f h) a q k =
        (k - (-2 * deriv (deriv f) (q 0) / W)) * (k - (-2 * deriv (deriv h) (q 1) / W)) :=
    translation_flatCausticQuadratic_vertical hf hh
  rw [IsRegularFrontalAt.frontalFocalSet_flatReflectedFront_of_factor_ne_zero hreg
    norm_vertical_unit (inner_vertical_translationNormal_neg f h q).ne hk1 hk2 hfac L,
    translation_flatReflectedDir_vertical,
    show 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2 = W from rfl]
  have hc1 : (-2 * deriv (deriv f) (q 0) / W)⁻¹ * W⁻¹ = -(2 * deriv (deriv f) (q 0))⁻¹ := by
    field_simp [hW_ne, hf'']
  have hc2 : (-2 * deriv (deriv h) (q 1) / W)⁻¹ * W⁻¹ = -(2 * deriv (deriv h) (q 1))⁻¹ := by
    field_simp [hW_ne, hh'']
  rw [smul_smul, smul_smul, hc1, hc2, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    ← translationCaustic1_apply, ← translationCaustic2_apply]

/-- Oriented Gaussian curvature
$K(x, y) = \frac{f''(x) h''(y)}{(1 + f'(x)^2 + h'(y)^2)^2}$ of a $C^2$ translation surface. -/
theorem translation_orientedGaussCurvature {f h : ℝ → ℝ} {q : ℝ²}
    (hf : ContDiffAt ℝ 2 f (q 0)) (hh : ContDiffAt ℝ 2 h (q 1)) :
    orientedGaussCurvature (translationSurf f h) (translationNormal f h) q =
      deriv (deriv f) (q 0) * deriv (deriv h) (q 1) /
        (1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2) ^ 2 := by
  set W : ℝ := 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2
  have hW_pos : 0 < W := by positivity
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hsq : (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ = W⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hW_pos.le]
  have hreg := isRegularFrontalAt_translationSurf hf hh
  have hdetI : (firstFundForm (translationSurf f h) q).det = W := by
    rw [firstFundForm_det_eq_norm_sq_normalCross,
      norm_normalCross_translationSurf (hf.differentiableAt (by norm_num))
        (hh.differentiableAt (by norm_num)),
      Real.sq_sqrt hW_pos.le]
  have hdetB : (orientedSecondFundForm (translationSurf f h) (translationNormal f h) q).det =
      deriv (deriv f) (q 0) * deriv (deriv h) (q 1) * W⁻¹ := by
    rw [orientedSecondFundForm_translationSurf hf hh,
      show 1 + deriv f (q 0) ^ 2 + deriv h (q 1) ^ 2 = W from rfl, Matrix.det_fin_two]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    calc (Real.sqrt W)⁻¹ * -deriv (deriv f) (q 0) * ((Real.sqrt W)⁻¹ * -deriv (deriv h) (q 1)) -
          (Real.sqrt W)⁻¹ * 0 * ((Real.sqrt W)⁻¹ * 0)
        = deriv (deriv f) (q 0) * deriv (deriv h) (q 1) *
            ((Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹) := by ring
      _ = deriv (deriv f) (q 0) * deriv (deriv h) (q 1) * W⁻¹ := by rw [hsq]
  rw [hreg.orientedGaussCurvature_eq_det_div, hdetB, hdetI]
  field_simp [hW_ne]

end TranslationSurface

/-! ### Private quadratic profile derivative helpers -/

section QuadraticProfileHelpers

private lemma contDiffAt_half_sq (t : ℝ) : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2) t :=
  ((contDiff_id.pow 2).div_const 2).contDiffAt

private lemma contDiffAt_neg_half_sq (t : ℝ) : ContDiffAt ℝ 2 (fun y : ℝ ↦ -(y ^ 2 / 2)) t :=
  (((contDiff_id.pow 2).div_const 2).neg).contDiffAt

private lemma deriv_half_sq : deriv (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ x := by
  funext x
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * x ^ (2 - 1) * 1) / 2) x :=
    ((hasDerivAt_id x).pow 2).div_const 2
  rw [hd.deriv]; ring

private lemma deriv_deriv_half_sq (t : ℝ) : deriv (deriv (fun x : ℝ ↦ x ^ 2 / 2)) t = 1 := by
  rw [deriv_half_sq, deriv_id'']

private lemma deriv_neg_half_sq : deriv (fun y : ℝ ↦ -(y ^ 2 / 2)) = fun y ↦ -y := by
  funext y
  have hd : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-((2 * y ^ (2 - 1) * 1) / 2)) y :=
    (((hasDerivAt_id y).pow 2).div_const 2).neg
  rw [hd.deriv]; ring

private lemma deriv_deriv_neg_half_sq (t : ℝ) :
    deriv (deriv (fun y : ℝ ↦ -(y ^ 2 / 2))) t = -1 := by
  rw [deriv_neg_half_sq, deriv.fun_neg, deriv_id'']

end QuadraticProfileHelpers

/-! ### 2. Hyperbolic paraboloid under vertical parallel illumination -/

section HyperbolicParaboloid

/-- Monge parameterization $\mathbf{r}(x, y) = (x, y, \frac{1}{2} x^2 - \frac{1}{2} y^2)$ of the
hyperbolic paraboloid in $\mathbb{R}^3$. -/
def hyperbolicParaboloidSurf (q : ℝ²) : ℝ³ :=
  translationSurf (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) q

/-- Definitional unfolding of `WaveFront.hyperbolicParaboloidSurf`. -/
theorem hyperbolicParaboloidSurf_def :
    hyperbolicParaboloidSurf = translationSurf (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) := rfl

/-- Pointwise evaluation of `WaveFront.hyperbolicParaboloidSurf`. -/
@[simp, grind =] theorem hyperbolicParaboloidSurf_apply (q : ℝ²) :
    hyperbolicParaboloidSurf q =
      translationSurf (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) q := rfl

/-- Downward-pointing unit normal vector field of `hyperbolicParaboloidSurf`. -/
def hyperbolicParaboloidNormal (q : ℝ²) : ℝ³ :=
  translationNormal (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) q

/-- Definitional unfolding of `WaveFront.hyperbolicParaboloidNormal`. -/
theorem hyperbolicParaboloidNormal_def :
    hyperbolicParaboloidNormal =
      translationNormal (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) := rfl

/-- Pointwise evaluation of `WaveFront.hyperbolicParaboloidNormal`. -/
@[simp, grind =] theorem hyperbolicParaboloidNormal_apply (q : ℝ²) :
    hyperbolicParaboloidNormal q =
      translationNormal (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) q := rfl

/-- At every parameter point `q ∈ ℝ²`, `(hyperbolicParaboloidSurf, hyperbolicParaboloidNormal)` is
an oriented regular frontal. -/
theorem isRegularFrontalAt_hyperbolicParaboloid (q : ℝ²) :
    IsRegularFrontalAt hyperbolicParaboloidSurf hyperbolicParaboloidNormal q :=
  isRegularFrontalAt_translationSurf (contDiffAt_half_sq (q 0)) (contDiffAt_neg_half_sq (q 1))

/-- Global negative Gaussian curvature
$K(x, y) = -(1 + x^2 + y^2)^{-2} < 0$ of the hyperbolic paraboloid across all of $\mathbb{R}^2$. -/
theorem hyperbolicParaboloid_gaussCurvature_neg (q : ℝ²) :
    orientedGaussCurvature hyperbolicParaboloidSurf hyperbolicParaboloidNormal q < 0 := by
  rw [hyperbolicParaboloidSurf_def, hyperbolicParaboloidNormal_def,
    translation_orientedGaussCurvature (contDiffAt_half_sq (q 0)) (contDiffAt_neg_half_sq (q 1)),
    deriv_deriv_half_sq, deriv_deriv_neg_half_sq]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- Explicit simplification of the two reflected caustic sheets of the hyperbolic paraboloid under
vertical parallel illumination into the two orthogonal parabolas
$(0, 2 y, \frac{1}{2} - y^2)$ and $(2 x, 0, x^2 - \frac{1}{2})$. -/
theorem hyperbolicParaboloid_caustics (q : ℝ²) :
    translationCaustic1 (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) q =
        toLp 2 ![0, 2 * q 1, 1 / 2 - q 1 ^ 2] ∧
      translationCaustic2 (fun x ↦ x ^ 2 / 2) (fun y ↦ -(y ^ 2 / 2)) q =
        toLp 2 ![2 * q 0, 0, q 0 ^ 2 - 1 / 2] := by
  refine ⟨?_, ?_⟩
  · rw [translationCaustic1_apply, translationSurf_apply, deriv_deriv_half_sq, deriv_half_sq,
      deriv_neg_half_sq]
    ext k; fin_cases k <;> simp <;> ring
  · rw [translationCaustic2_apply, translationSurf_apply, deriv_deriv_neg_half_sq, deriv_half_sq,
      deriv_neg_half_sq]
    ext k; fin_cases k <;> simp <;> ring

/-- Pointwise reflected focal set
$\{(0, 2 y, \frac{1}{2} - y^2), (2 x, 0, x^2 - \frac{1}{2})\}$ of the hyperbolic paraboloid
illuminated by vertical parallel rays `e₂ = (0, 0, 1)` for every path parameter `L`. -/
theorem frontalFocalSet_hyperbolicParaboloid_vertical (q : ℝ²) (L : ℝ) :
    frontalFocalSet
      (flatReflectedFront hyperbolicParaboloidSurf hyperbolicParaboloidNormal
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) L)
      (flatReflectedDir hyperbolicParaboloidNormal (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      q =
      {toLp 2 ![0, 2 * q 1, 1 / 2 - q 1 ^ 2], toLp 2 ![2 * q 0, 0, q 0 ^ 2 - 1 / 2]} := by
  have h1 : deriv (deriv (fun x : ℝ ↦ x ^ 2 / 2)) (q 0) ≠ 0 := by
    rw [deriv_deriv_half_sq]; norm_num
  have h2 : deriv (deriv (fun y : ℝ ↦ -(y ^ 2 / 2))) (q 1) ≠ 0 := by
    rw [deriv_deriv_neg_half_sq]; norm_num
  rw [hyperbolicParaboloidSurf_def, hyperbolicParaboloidNormal_def,
    frontalFocalSet_translationSurf_vertical (contDiffAt_half_sq (q 0))
      (contDiffAt_neg_half_sq (q 1)) h1 h2 L,
    (hyperbolicParaboloid_caustics q).1, (hyperbolicParaboloid_caustics q).2]

end HyperbolicParaboloid

/-! ### 3. Elliptic paraboloid under vertical parallel illumination -/

section EllipticParaboloid

/-- Monge parameterization $\mathbf{r}(x, y) = (x, y, \frac{1}{2} x^2 + \frac{1}{2} y^2)$ of the
elliptic paraboloid in $\mathbb{R}^3$. -/
def ellipticParaboloidSurf (q : ℝ²) : ℝ³ :=
  translationSurf (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q

/-- Definitional unfolding of `WaveFront.ellipticParaboloidSurf`. -/
theorem ellipticParaboloidSurf_def :
    ellipticParaboloidSurf = translationSurf (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) := rfl

/-- Pointwise evaluation of `WaveFront.ellipticParaboloidSurf`. -/
@[simp, grind =] theorem ellipticParaboloidSurf_apply (q : ℝ²) :
    ellipticParaboloidSurf q =
      translationSurf (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q := rfl

/-- Downward-pointing unit normal vector field of `ellipticParaboloidSurf`. -/
def ellipticParaboloidNormal (q : ℝ²) : ℝ³ :=
  translationNormal (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q

/-- Definitional unfolding of `WaveFront.ellipticParaboloidNormal`. -/
theorem ellipticParaboloidNormal_def :
    ellipticParaboloidNormal = translationNormal (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) := rfl

/-- Pointwise evaluation of `WaveFront.ellipticParaboloidNormal`. -/
@[simp, grind =] theorem ellipticParaboloidNormal_apply (q : ℝ²) :
    ellipticParaboloidNormal q =
      translationNormal (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q := rfl

/-- At every parameter point `q ∈ ℝ²`, `(ellipticParaboloidSurf, ellipticParaboloidNormal)` is an
oriented regular frontal. -/
theorem isRegularFrontalAt_ellipticParaboloid (q : ℝ²) :
    IsRegularFrontalAt ellipticParaboloidSurf ellipticParaboloidNormal q :=
  isRegularFrontalAt_translationSurf (contDiffAt_half_sq (q 0)) (contDiffAt_half_sq (q 1))

/-- Global positive Gaussian curvature
$K(x, y) = (1 + x^2 + y^2)^{-2} > 0$ of the elliptic paraboloid across all of $\mathbb{R}^2$. -/
theorem ellipticParaboloid_gaussCurvature_pos (q : ℝ²) :
    0 < orientedGaussCurvature ellipticParaboloidSurf ellipticParaboloidNormal q := by
  rw [ellipticParaboloidSurf_def, ellipticParaboloidNormal_def,
    translation_orientedGaussCurvature (contDiffAt_half_sq (q 0)) (contDiffAt_half_sq (q 1)),
    deriv_deriv_half_sq, deriv_deriv_half_sq]
  positivity

/-- Both reflected caustic sheets of the elliptic paraboloid under vertical parallel illumination
collapse identically to the classical optical focus $(0, 0, \frac{1}{2})$. -/
theorem ellipticParaboloid_caustics (q : ℝ²) :
    translationCaustic1 (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q = toLp 2 ![0, 0, 1 / 2] ∧
      translationCaustic2 (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q = toLp 2 ![0, 0, 1 / 2] := by
  have h1 : translationCaustic1 (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q =
      toLp 2 ![0, 0, 1 / 2] := by
    rw [translationCaustic1_apply, translationSurf_apply, deriv_deriv_half_sq, deriv_half_sq]
    ext k; fin_cases k <;> simp; ring
  have h2 : translationCaustic2 (fun x ↦ x ^ 2 / 2) (fun y ↦ y ^ 2 / 2) q =
      toLp 2 ![0, 0, 1 / 2] := by
    rw [translationCaustic2_apply, translationSurf_apply, deriv_deriv_half_sq, deriv_half_sq]
    ext k; fin_cases k <;> simp; ring
  exact ⟨h1, h2⟩

/-- Pointwise reflected focal set $\{(0, 0, \frac{1}{2})\}$ of the elliptic paraboloid illuminated
by vertical parallel rays `e₂ = (0, 0, 1)` for every path parameter `L`. -/
theorem frontalFocalSet_ellipticParaboloid_vertical (q : ℝ²) (L : ℝ) :
    frontalFocalSet
      (flatReflectedFront ellipticParaboloidSurf ellipticParaboloidNormal
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) L)
      (flatReflectedDir ellipticParaboloidNormal (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) q =
      {toLp 2 ![0, 0, 1 / 2]} := by
  have h1 : deriv (deriv (fun x : ℝ ↦ x ^ 2 / 2)) (q 0) ≠ 0 := by
    rw [deriv_deriv_half_sq]; norm_num
  have h2 : deriv (deriv (fun y : ℝ ↦ y ^ 2 / 2)) (q 1) ≠ 0 := by
    rw [deriv_deriv_half_sq]; norm_num
  rw [ellipticParaboloidSurf_def, ellipticParaboloidNormal_def,
    frontalFocalSet_translationSurf_vertical (contDiffAt_half_sq (q 0))
      (contDiffAt_half_sq (q 1)) h1 h2 L,
    (ellipticParaboloid_caustics q).1, (ellipticParaboloid_caustics q).2, Set.pair_eq_singleton]

end EllipticParaboloid

end

end Papers.arxiv_2501_15015

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaël Da Costa, Bálint Mucsányi, Philipp
   Hennig, "Geometric Gaussian Approximations of Probability Distributions", arXiv:2507.00616v1,
   https://arxiv.org/abs/2507.00616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_00616.Defs
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
public import TauCeti.Probability.Cdf.Density
public import TauCeti.Probability.Quantile

/-!
# Constructive Rosenblatt Transformation and 1D / Multidimensional Mapping Lemmas

This module formalizes the constructive Rosenblatt transformation from Section 4 ("Universality of
Reparametrised Gaussian Approximations", `main.tex:140-186`) of Nathaël Da Costa, Bálint Mucsányi,
and Philipp Hennig, *Geometric Gaussian Approximations of Probability Distributions*
(`arXiv:2507.00616v1`), under standard Lean axioms:

* **Part A (Unconditional 1D CDF / Quantile Diffeomorphism)**: For any probability measure $\mu$ on
  $\mathbb{R}$ with a $C^n$ strictly positive density $f$, `cdf μ` is a $C^{n+1}$ diffeomorphism
  $\mathbb{R} \to (0, 1)$ with inverse `μ.quantile` pushing $\mu$ forward to the uniform measure on
  $(0, 1)$. Consequently, any two probability measures on $\mathbb{R}$ (or $\mathbb{R}^1$) with
  $C^n$ strictly positive densities are intertwined by a $C^{n+1}$ diffeomorphism
  (`exists_contDiffDiffeomorph_map_eq_one`, `exists_diffeomorph_map_eq_one`).
* **Part B (General $d$-Dimensional Rosenblatt Transformation)**: For any $d$-dimensional density
  $f$ satisfying `IsRosenblattRegular n f`, we define `marginalDensity`, `rosenblattCoord`,
  `rosenblattMap` into `unitCube d`, and its triangular inverse `rosenblattInv`. We prove that
  `rosenblattMap` is a $C^n$ diffeomorphism onto $(0, 1)^d$ pushing $f\,dx$ forward to
  `uniformUnitCube d` via the telescoping integral identity (`rosenblatt_pushforward_Iic_eq_prod`,
  `rosenblatt_map_eq_uniformCube`). Composing $(\boldsymbol{\varphi}^2)^{-1} \circ
  \boldsymbol{\varphi}^1$ yields a global diffeomorphism intertwining any two Rosenblatt-regular
  distributions (`rosenblattBetweenContDiffDiffeomorph`, `rosenblattBetweenDiffeomorph`). Finally,
  we verify `IsRosenblattRegular` for all product densities, all 1D densities, and the standard
  multivariate Gaussian density (`isRosenblattRegular_stdGaussianPDF`).
-/

public section

namespace Papers.arxiv_2507_00616

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

/-! ### Part A: Unconditional 1D CDF / Quantile Diffeomorphism -/

section OneDim

private theorem oneDim_hasDerivAt_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {n : ℕ∞} (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (x : ℝ) :
    HasDerivAt (cdf μ) (f x) x :=
  hasDerivAt_cdf_of_eq_withDensity hμ hf.continuous.aemeasurable
    (Filter.Eventually.of_forall fun t ↦ (hf_pos t).le) hf.continuous.continuousAt

/-- If $\mu$ is a probability measure on $\mathbb{R}$ with a continuous strictly positive density
$f$, then $\mathrm{cdf}\,\mu$ is strictly increasing. -/
theorem strictMono_cdf_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    StrictMono (cdf μ) :=
  strictMono_cdf_of_eq_withDensity hμ hf.continuous.aemeasurable hf_pos

/-- Every value of $\mathrm{cdf}\,\mu$ lies strictly in $(0, 1)$ when $\mu$ has a continuous
strictly positive density. -/
theorem cdf_mem_Ioo_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (x : ℝ) :
    cdf μ x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmono := strictMono_cdf_of_density hf hf_pos hμ
  exact ⟨lt_of_le_of_lt (cdf_nonneg μ (x - 1)) (hmono (by linarith)),
    lt_of_lt_of_le (hmono (by linarith)) (cdf_le_one μ (x + 1))⟩

/-- If $\mu$ has a $C^n$ strictly positive density on $\mathbb{R}$, then $\mathrm{cdf}\,\mu$ is
$C^{n+1}$. -/
theorem contDiff_cdf_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ContDiff ℝ ((n + 1 : ℕ∞) : ℕ∞ω) (cdf μ) := by
  have hderiv : ∀ x, HasDerivAt (cdf μ) (f x) x := oneDim_hasDerivAt_cdf hf hf_pos hμ
  have hcast : ((n + 1 : ℕ∞) : ℕ∞ω) = (n : ℕ∞ω) + 1 := by norm_cast
  rw [hcast, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hderiv x).differentiableAt, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
  rwa [show deriv (cdf μ) = f from funext fun x ↦ (hderiv x).deriv]

/-- `μ.quantile` is a left inverse to `cdf μ` on all of $\mathbb{R}$. -/
theorem quantile_cdf_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (x : ℝ) :
    μ.quantile (cdf μ x) = x :=
  Measure.quantile_cdf μ ((strictMono_cdf_of_density hf hf_pos hμ).strictMonoOn _)
    (cdf_mem_Ioo_of_density hf hf_pos hμ x)

/-- `μ.quantile` is a right inverse to `cdf μ` on $(0, 1)$. -/
theorem cdf_quantile_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf μ (μ.quantile u) = u :=
  Measure.cdf_quantile μ (contDiff_cdf_of_density hf hf_pos hμ).continuous hu.1 hu.2

/-- If $\mu$ has a $C^n$ strictly positive density on $\mathbb{R}$, then `μ.quantile` is $C^{n+1}$
on $(0, 1)$. -/
theorem contDiffOn_quantile_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {n : ℕ∞} (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω) μ.quantile (Set.Ioo (0 : ℝ) 1) := by
  intro u hu
  have hcdf_cd := contDiff_cdf_of_density hf hf_pos hμ
  have hmono := strictMono_cdf_of_density hf hf_pos hμ
  set x := μ.quantile u
  have hfx_pos : 0 < f x := hf_pos x
  have hcdf_x : cdf μ x = u := cdf_quantile_of_density hf hf_pos hμ hu
  let e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.equivOfInverse
      ((f x) • ContinuousLinearMap.id ℝ ℝ) ((f x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun t ↦ by simp [inv_mul_cancel_left₀ hfx_pos.ne'])
      (fun t ↦ by simp [mul_inv_cancel_left₀ hfx_pos.ne'])
  have hf' : HasFDerivAt (cdf μ) (e : ℝ →L[ℝ] ℝ) x := by
    convert (oneDim_hasDerivAt_cdf hf hf_pos hμ x).hasFDerivAt using 1
    ext; simp [e, smul_eq_mul]
  have hn : ((n + 1 : ℕ∞) : ℕ∞ω) ≠ 0 := by
    have h1 : (n + 1 : ℕ∞) ≠ 0 := by simp
    exact_mod_cast h1
  have hcd_at := hcdf_cd.contDiffAt (x := x)
  have hloc := hcd_at.to_localInverse hf' hn
  have hright : ∀ᶠ v in 𝓝 (cdf μ x), cdf μ (hcd_at.localInverse hf' hn v) = v :=
    (hcd_at.hasStrictFDerivAt hf' hn).eventually_right_inverse
  rw [hcdf_x] at hloc hright
  have heq : μ.quantile =ᶠ[𝓝 u] hcd_at.localInverse hf' hn := by
    filter_upwards [isOpen_Ioo.mem_nhds hu, hright] with v hv hv_inv
    exact hmono.injective (by rw [cdf_quantile_of_density hf hf_pos hμ hv, hv_inv])
  exact (hloc.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Pushing a 1D probability measure with continuous strictly positive density forward by its CDF
yields the uniform measure on $(0, 1)$. -/
theorem map_cdf_eq_volume_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ (n : ℕ∞ω) f) (hf_pos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    μ.map (cdf μ) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hcdf_meas : Measurable (cdf μ) :=
    (contDiff_cdf_of_density hf hf_pos hμ).continuous.measurable
  calc
    μ.map (cdf μ)
        = ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile).map (cdf μ) := by
          rw [Measure.map_quantile_volume_Ioo μ]
    _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (cdf μ ∘ μ.quantile) := by
          rw [Measure.map_map hcdf_meas (Measure.measurable_quantile μ)]
    _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map id := by
          refine Measure.map_congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact cdf_quantile_of_density hf hf_pos hμ hu
    _ = volume.restrict (Set.Ioo (0 : ℝ) 1) := Measure.map_id

/-- **Unconditional 1D mapping lemma on $\mathbb{R}$ (`main.tex:144-171, 181`)**: Any two
probability measures on $\mathbb{R}$ with $C^n$ strictly positive densities are intertwined by a
$C^{n+1}$ diffeomorphism $\varphi\colon \mathbb{R} \to \mathbb{R}$. -/
theorem exists_contDiffDiffeomorph_map_eq_one_real {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {f₁ f₂ : ℝ → ℝ} {n : ℕ∞}
    (hf₁ : ContDiff ℝ (n : ℕ∞ω) f₁) (hf₁_pos : ∀ x, 0 < f₁ x)
    (hμ₁ : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₂ : ContDiff ℝ (n : ℕ∞ω) f₂) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hμ₂ : μ₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) :
    ∃ φ : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ((n + 1 : ℕ∞) : ℕ∞ω), μ₁.map φ = μ₂ := by
  let φ : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ((n + 1 : ℕ∞) : ℕ∞ω) :=
    { toFun := fun x ↦ μ₂.quantile (cdf μ₁ x)
      invFun := fun y ↦ μ₁.quantile (cdf μ₂ y)
      left_inv := fun x ↦ by
        dsimp only
        rw [cdf_quantile_of_density hf₂ hf₂_pos hμ₂ (cdf_mem_Ioo_of_density hf₁ hf₁_pos hμ₁ x),
          quantile_cdf_of_density hf₁ hf₁_pos hμ₁ x]
      right_inv := fun y ↦ by
        dsimp only
        rw [cdf_quantile_of_density hf₁ hf₁_pos hμ₁ (cdf_mem_Ioo_of_density hf₂ hf₂_pos hμ₂ y),
          quantile_cdf_of_density hf₂ hf₂_pos hμ₂ y]
      contMDiff_toFun := by
        rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
        exact fun x ↦ ((contDiffOn_quantile_of_density hf₂ hf₂_pos hμ₂).contDiffAt
          (isOpen_Ioo.mem_nhds (cdf_mem_Ioo_of_density hf₁ hf₁_pos hμ₁ x))).comp x
          (contDiff_cdf_of_density hf₁ hf₁_pos hμ₁).contDiffAt
      contMDiff_invFun := by
        rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
        exact fun y ↦ ((contDiffOn_quantile_of_density hf₁ hf₁_pos hμ₁).contDiffAt
          (isOpen_Ioo.mem_nhds (cdf_mem_Ioo_of_density hf₂ hf₂_pos hμ₂ y))).comp y
          (contDiff_cdf_of_density hf₂ hf₂_pos hμ₂).contDiffAt }
  refine ⟨φ, ?_⟩
  have hcdf₁_meas : Measurable (cdf μ₁) :=
    (contDiff_cdf_of_density hf₁ hf₁_pos hμ₁).continuous.measurable
  change μ₁.map (μ₂.quantile ∘ cdf μ₁) = μ₂
  rw [← Measure.map_map (Measure.measurable_quantile μ₂) hcdf₁_meas,
    map_cdf_eq_volume_Ioo hf₁ hf₁_pos hμ₁, Measure.map_quantile_volume_Ioo μ₂]

private def euclideanOneEquivReal : EuclideanSpaceD 1 ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := (EuclideanSpace.proj (0 : Fin 1)).continuous
  continuous_invFun :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)

private theorem volume_preserving_euclideanOneEquivReal :
    MeasurePreserving euclideanOneEquivReal volume volume :=
  TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) (0 : Fin 1)

private theorem withDensity_map_euclideanOneEquivReal {p : Measure (EuclideanSpaceD 1)}
    {f : EuclideanSpaceD 1 → ℝ}
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    p.map euclideanOneEquivReal =
      volume.withDensity (fun t ↦ ENNReal.ofReal (f (euclideanOneEquivReal.symm t))) := by
  let e : EuclideanSpaceD 1 ≃ᵐ ℝ := euclideanOneEquivReal.toHomeomorph.toMeasurableEquiv
  ext s hs; change (p.map e) s = _
  rw [Measure.map_apply e.measurable hs, hp, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,
    ← (volume_preserving_euclideanOneEquivReal.symm e).setLIntegral_comp_preimage_emb
      e.symm.measurableEmbedding, show e.symm ⁻¹' (e ⁻¹' s) = s by ext t; simp]; rfl

/-- **Unconditional 1D mapping lemma on $\mathbb{R}^1$ (`main.tex:144-171, 181`)**: Any two
probability measures on $\mathbb{R}^1$ with $C^n$ strictly positive densities are intertwined by a
$C^{n+1}$ diffeomorphism $\varphi\colon \mathbb{R}^1 \to \mathbb{R}^1$. -/
theorem exists_contDiffDiffeomorph_map_eq_one {p₁ p₂ : Measure (EuclideanSpaceD 1)}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] {f₁ f₂ : EuclideanSpaceD 1 → ℝ} {n : ℕ∞}
    (hf₁ : ContDiff ℝ (n : ℕ∞ω) f₁) (hf₁_pos : ∀ x, 0 < f₁ x)
    (hp₁ : p₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₂ : ContDiff ℝ (n : ℕ∞ω) f₂) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hp₂ : p₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) :
    ∃ φ : Diffeomorph (EuclideanModel 1) (EuclideanModel 1)
        (EuclideanSpaceD 1) (EuclideanSpaceD 1) ((n + 1 : ℕ∞) : ℕ∞ω),
      p₁.map φ = p₂ := by
  let e := euclideanOneEquivReal
  have : IsProbabilityMeasure (p₁.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (p₂.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  rcases exists_contDiffDiffeomorph_map_eq_one_real
      (hf₁.comp (e.symm.contDiff.of_le le_top)) (fun _ ↦ hf₁_pos _)
      (withDensity_map_euclideanOneEquivReal hp₁)
      (hf₂.comp (e.symm.contDiff.of_le le_top)) (fun _ ↦ hf₂_pos _)
      (withDensity_map_euclideanOneEquivReal hp₂) with ⟨ψ, hψ⟩
  let eD : Diffeomorph (EuclideanModel 1) 𝓘(ℝ, ℝ) (EuclideanSpaceD 1) ℝ ((n + 1 : ℕ∞) : ℕ∞ω) :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := contMDiff_iff_contDiff.mpr (e.contDiff.of_le le_top)
      contMDiff_invFun := contMDiff_iff_contDiff.mpr (e.symm.contDiff.of_le le_top) }
  refine ⟨(eD.trans ψ).trans eD.symm, ?_⟩
  have hmap : p₁.map ((eD.trans ψ).trans eD.symm) = ((p₁.map e).map ψ).map e.symm := by
    rw [Measure.map_map e.symm.continuous.measurable ψ.continuous.measurable,
      Measure.map_map (e.symm.continuous.measurable.comp ψ.continuous.measurable)
        e.continuous.measurable]; rfl
  rw [hmap, hψ, Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show (e.symm : ℝ → EuclideanSpaceD 1) ∘ e = id from funext e.symm_apply_apply, Measure.map_id]

/-- **Unconditional 1D smooth mapping lemma (`main.tex:144-171`)**: Any two probability measures on
$\mathbb{R}^1$ with $C^\infty$ strictly positive densities are intertwined by a smooth
diffeomorphism `EuclideanDiffeomorph 1`. -/
theorem exists_diffeomorph_map_eq_one {p₁ p₂ : Measure (EuclideanSpaceD 1)}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] {f₁ f₂ : EuclideanSpaceD 1 → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₁_pos : ∀ x, 0 < f₁ x)
    (hp₁ : p₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₂ : ContDiff ℝ ∞ f₂) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hp₂ : p₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) :
    ∃ φ : EuclideanDiffeomorph 1, p₁.map φ = p₂ := by
  rcases exists_contDiffDiffeomorph_map_eq_one (n := (⊤ : ℕ∞)) hf₁ hf₁_pos hp₁ hf₂ hf₂_pos hp₂
    with ⟨φ, hφ⟩
  exact ⟨{ toEquiv := φ.toEquiv
           contMDiff_toFun := by simpa using φ.contMDiff_toFun
           contMDiff_invFun := by simpa using φ.contMDiff_invFun }, hφ⟩

end OneDim

/-! ### Part B: General $d$-Dimensional Rosenblatt Transformation -/

section MultiDim

private def finLtEquiv {d k : ℕ} (hk : k ≤ d) : Fin k ≃ {j : Fin d // j.1 < k} :=
  ⟨fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2⟩, fun j ↦ ⟨j.1.1, j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def finGeEquiv {d k : ℕ} (hk : k ≤ d) : Fin (d - k) ≃ {j : Fin d // ¬ j.1 < k} :=
  ⟨fun j ↦ ⟨⟨k + j.1, by omega⟩, by simp⟩, fun j ↦ ⟨j.1.1 - k, by omega⟩,
    fun j ↦ by ext; simp, fun j ↦ by ext; dsimp; have := Nat.le_of_not_lt j.2; omega⟩

/-- Volume-preserving measurable equivalence splitting `Fin d → ℝ` into its first $k$ coordinates
and its remaining $d - k$ coordinates. -/
def splitMeasurableEquiv {d : ℕ} (k : ℕ) (hk : k ≤ d) :
    (Fin k → ℝ) × (Fin (d - k) → ℝ) ≃ᵐ (Fin d → ℝ) :=
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finLtEquiv hk))
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finGeEquiv hk))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun j : Fin d ↦ j.1 < k)).symm

/-- Coordinate evaluation of `splitMeasurableEquiv k hk (x, y)` at index `j : Fin d`. -/
theorem splitMeasurableEquiv_apply {d : ℕ} (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ)
    (y : Fin (d - k) → ℝ) (j : Fin d) :
    splitMeasurableEquiv k hk (x, y) j =
      if hj : j.1 < k then x ⟨j.1, hj⟩ else y ⟨j.1 - k, by omega⟩ := by
  change (Equiv.piEquivPiSubtypeProd (fun j : Fin d ↦ j.1 < k) (fun _ ↦ ℝ)).symm
    (Equiv.piCongrLeft (fun _ ↦ ℝ) (finLtEquiv hk) x,
     Equiv.piCongrLeft (fun _ ↦ ℝ) (finGeEquiv hk) y) j = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with hj <;> simp [Equiv.piCongrLeft, finLtEquiv, finGeEquiv]

/-- Coordinate evaluation of `splitMeasurableEquiv k hk (x, y)` for `j.1 < k`. -/
theorem splitMeasurableEquiv_apply_lt {d : ℕ} (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ)
    (y : Fin (d - k) → ℝ) (j : Fin d) (hj : j.1 < k) :
    splitMeasurableEquiv k hk (x, y) j = x ⟨j.1, hj⟩ := by
  simp [splitMeasurableEquiv_apply, hj]

/-- Coordinate evaluation of `splitMeasurableEquiv k hk (x, y)` for `k ≤ j.1`. -/
theorem splitMeasurableEquiv_apply_ge {d : ℕ} (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ)
    (y : Fin (d - k) → ℝ) (j : Fin d) (hj : k ≤ j.1) :
    splitMeasurableEquiv k hk (x, y) j = y ⟨j.1 - k, by omega⟩ := by
  simp [splitMeasurableEquiv_apply, Nat.not_lt.mpr hj]

/-- At `k = d`, `splitMeasurableEquiv d le_rfl (x, y)` equals `x`. -/
@[simp]
theorem splitMeasurableEquiv_self {d : ℕ} (x : Fin d → ℝ) (y : Fin (d - d) → ℝ) :
    splitMeasurableEquiv d le_rfl (x, y) = x := by
  ext j; rw [splitMeasurableEquiv_apply_lt d le_rfl x y j j.2]

private theorem continuous_splitMeasurableEquiv_snd {d : ℕ} (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ) :
    Continuous (fun y : Fin (d - k) → ℝ ↦ splitMeasurableEquiv k hk (x, y)) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j.1 < k
  · rw [show (fun y ↦ splitMeasurableEquiv k hk (x, y) j) = fun _ ↦ x ⟨j.1, hj⟩ from
      funext fun y ↦ splitMeasurableEquiv_apply_lt k hk x y j hj]
    exact continuous_const
  · rw [show (fun y ↦ splitMeasurableEquiv k hk (x, y) j) = fun y ↦ y ⟨j.1 - k, by omega⟩ from
      funext fun y ↦ splitMeasurableEquiv_apply_ge k hk x y j (Nat.le_of_not_lt hj)]
    exact continuous_apply _

/-- Prefix of the first $k$ coordinates of a vector $x \in \mathbb{R}^d$. -/
def prefixVec {d : ℕ} (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ) : Fin k → ℝ :=
  fun j ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Evaluation lemma for `prefixVec`. -/
@[simp]
theorem prefixVec_apply {d : ℕ} (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ) (j : Fin k) :
    prefixVec k hk x j = x ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by rfl

/-- Prefix of the coordinates strictly preceding index $i \in \mathrm{Fin}\,d$. -/
def prefixOf {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : Fin i.1 → ℝ :=
  prefixVec i.1 i.2.le x

/-- Evaluation lemma for `prefixOf`. -/
@[simp]
theorem prefixOf_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (j : Fin i.1) :
    prefixOf x i j = x ⟨j.1, lt_trans j.2 i.2⟩ := by rfl

/-- Prefix of length $i + 1$ obtained by appending $t \in \mathbb{R}$ to `prefixOf x i`. -/
def prefixUpdate {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (t : ℝ) : Fin (i.1 + 1) → ℝ :=
  Fin.snoc (prefixOf x i) t

/-- Unfolding lemma for `prefixUpdate`. -/
theorem prefixUpdate_def {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    prefixUpdate x i t = Fin.snoc (prefixOf x i) t := by rfl

private theorem contDiff_prefixVec {d : ℕ} (k : ℕ) (hk : k ≤ d) :
    ContDiff ℝ ∞ (prefixVec (d := d) k hk) := by
  rw [contDiff_pi]; exact fun j ↦ contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) ⟨j.1, lt_of_lt_of_le j.2 hk⟩

private theorem volume_fin_zero_univ {m : ℕ} (hm : m = 0) :
    (volume (Set.univ : Set (Fin m → ℝ))) = 1 := by
  subst hm; change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1; simp

private theorem volume_preserving_toLp (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

private theorem measurableSet_iic_pi {d : ℕ} (a : Fin d → ℝ) :
    MeasurableSet {y : EuclideanSpaceD d | ∀ i, y i ≤ a i} := by
  rw [show {y : EuclideanSpaceD d | ∀ i, y i ≤ a i} =
      ⋂ i : Fin d, (fun y : EuclideanSpaceD d ↦ y i) ⁻¹' Set.Iic (a i) by ext y; simp]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Iic.preimage (EuclideanSpace.proj i).continuous.measurable

/-- The $k$-dimensional prefix marginal density
$f_{1,\dots,k}(x_1, \dots, x_k) = \int_{\mathbb{R}^{d-k}} f(x_1, \dots, x_k, y)\,dy$
(`main.tex:152`). -/
def marginalDensity {d : ℕ} (f : EuclideanSpaceD d → ℝ) (k : ℕ) (hk : k ≤ d)
    (x : Fin k → ℝ) : ℝ :=
  ∫ y : Fin (d - k) → ℝ, f (WithLp.toLp 2 (splitMeasurableEquiv k hk (x, y)))

/-- Unfolding lemma for `marginalDensity`. -/
theorem marginalDensity_def {d : ℕ} (f : EuclideanSpaceD d → ℝ) (k : ℕ) (hk : k ≤ d)
    (x : Fin k → ℝ) :
    marginalDensity f k hk x =
      ∫ y : Fin (d - k) → ℝ, f (WithLp.toLp 2 (splitMeasurableEquiv k hk (x, y))) := by rfl

/-- At $k = d$, `marginalDensity f d le_rfl x` equals $f(\mathrm{toLp}\,2\,x)$. -/
@[simp]
theorem marginalDensity_self {d : ℕ} (f : EuclideanSpaceD d → ℝ) (x : Fin d → ℝ) :
    marginalDensity f d le_rfl x = f (WithLp.toLp 2 x) := by
  rw [marginalDensity_def]
  simp [splitMeasurableEquiv_self, Measure.real, volume_fin_zero_univ (Nat.sub_self d)]

/-- At $k = 0$, `marginalDensity f 0 (Nat.zero_le d) x` equals $\int_{\mathbb{R}^d} f$. -/
theorem marginalDensity_zero {d : ℕ} (f : EuclideanSpaceD d → ℝ) (x : Fin 0 → ℝ) :
    marginalDensity f 0 (Nat.zero_le d) x = ∫ z : EuclideanSpaceD d, f z := by
  rw [marginalDensity_def]
  have h1 : (fun y : Fin (d - 0) → ℝ ↦
      f (WithLp.toLp 2 (splitMeasurableEquiv 0 (Nat.zero_le d) (x, y)))) =
      fun y : Fin (d - 0) → ℝ ↦
        f (WithLp.toLp 2 (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ)
          (finCongr (Nat.sub_zero d)) y)) := by
    funext y; congr 1; ext j
    change splitMeasurableEquiv 0 (Nat.zero_le d) (x, y) j =
      MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (finCongr (Nat.sub_zero d)) y j
    rw [splitMeasurableEquiv_apply_ge 0 (Nat.zero_le d) x y j (Nat.zero_le _)]
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, finCongr]
  rw [h1]
  have hmp1 := volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) (finCongr (Nat.sub_zero d))
  exact ((volume_preserving_toLp d).comp hmp1).integral_comp' (g := f)

/-- Numerator of the $i$-th conditional CDF (`main.tex:152`). -/
def condCdfNum {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  ∫ t in Set.Iic (x i), marginalDensity f (i.1 + 1) i.2 (prefixUpdate x i t)

/-- Unfolding lemma for `condCdfNum`. -/
theorem condCdfNum_def {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    condCdfNum f i x =
      ∫ t in Set.Iic (x i), marginalDensity f (i.1 + 1) i.2 (prefixUpdate x i t) := by rfl

/-- The $i$-th conditional density $t \mapsto f_{1,\dots,i+1}(u, t) / f_{1,\dots,i}(u)$. -/
def condDensity {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (u : Fin i.1 → ℝ) (t : ℝ) : ℝ :=
  marginalDensity f (i.1 + 1) i.2 (Fin.snoc u t) / marginalDensity f i.1 i.2.le u

/-- Unfolding lemma for `condDensity`. -/
theorem condDensity_def {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (u : Fin i.1 → ℝ) (t : ℝ) :
    condDensity f i u t =
      marginalDensity f (i.1 + 1) i.2 (Fin.snoc u t) / marginalDensity f i.1 i.2.le u := by rfl

/-- The $i$-th conditional probability measure on $\mathbb{R}$ given prefix $u \in \mathbb{R}^i$. -/
def condMeasure {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (u : Fin i.1 → ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (condDensity f i u t))

/-- Unfolding lemma for `condMeasure`. -/
theorem condMeasure_def {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (u : Fin i.1 → ℝ) :
    condMeasure f i u = volume.withDensity (fun t ↦ ENNReal.ofReal (condDensity f i u t)) := by rfl

/-- The $i$-th coordinate of the Rosenblatt transformation (`main.tex:152-154`). -/
def rosenblattCoord {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  condCdfNum f i x / marginalDensity f i.1 i.2.le (prefixOf x i)

/-- Unfolding lemma for `rosenblattCoord`. -/
theorem rosenblattCoord_def {d : ℕ} (f : EuclideanSpaceD d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    rosenblattCoord f i x = condCdfNum f i x / marginalDensity f i.1 i.2.le (prefixOf x i) := by
  rfl

/-- The $d$-dimensional Rosenblatt transformation $\boldsymbol{\varphi}\colon \mathbb{R}^d \to
(0, 1)^d$ (`main.tex:150-154`). -/
def rosenblattMap {d : ℕ} (f : EuclideanSpaceD d → ℝ) (x : EuclideanSpaceD d) : EuclideanSpaceD d :=
  WithLp.toLp 2 (fun i ↦ rosenblattCoord f i x.ofLp)

/-- Coordinate evaluation of `rosenblattMap`. -/
@[simp]
theorem rosenblattMap_apply {d : ℕ} (f : EuclideanSpaceD d → ℝ) (x : EuclideanSpaceD d)
    (i : Fin d) :
    rosenblattMap f x i = rosenblattCoord f i x.ofLp := by rfl

/-- The open unit cube $(0, 1)^d \subset \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpaceD d) :=
  {u : EuclideanSpaceD d | ∀ i : Fin d, u i ∈ Set.Ioo (0 : ℝ) 1}

/-- Membership characterization for `unitCube`. -/
@[simp]
theorem mem_unitCube {d : ℕ} {u : EuclideanSpaceD d} :
    u ∈ unitCube d ↔ ∀ i : Fin d, u i ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- `unitCube d` is open in $\mathbb{R}^d$. -/
theorem isOpen_unitCube (d : ℕ) : IsOpen (unitCube d) := by
  rw [show unitCube d = ⋂ i : Fin d, (fun u : EuclideanSpaceD d ↦ u i) ⁻¹' Set.Ioo (0 : ℝ) 1 by
    ext u; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- The uniform probability measure on the open unit cube $(0, 1)^d \subset \mathbb{R}^d$. -/
def uniformUnitCube (d : ℕ) : Measure (EuclideanSpaceD d) :=
  (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)).map (WithLp.toLp 2)

/-- Unfolding lemma for `uniformUnitCube`. -/
theorem uniformUnitCube_def (d : ℕ) :
    uniformUnitCube d =
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)).map (WithLp.toLp 2) := by rfl

/-- Regularity conditions ensuring that the $d$-dimensional Rosenblatt transformation of a
strictly positive $C^n$ probability density $f$ on $\mathbb{R}^d$ (`main.tex:150-154`) is
well-defined and $C^n$: $f$ is $C^n$, strictly positive, integrates to $1$, every suffix slice
defining a prefix marginal is integrable, and the prefix marginals and `condCdfNum` are $C^n$. -/
structure IsRosenblattRegular {d : ℕ} (n : ℕ∞ω) (f : EuclideanSpaceD d → ℝ) : Prop where
  /-- $f$ is $C^n$ on $\mathbb{R}^d$. -/
  contDiff : ContDiff ℝ n f
  /-- $f$ is strictly positive everywhere. -/
  pos : ∀ x, 0 < f x
  /-- $f$ is Lebesgue integrable on $\mathbb{R}^d$. -/
  integrable : Integrable f volume
  /-- $f$ integrates to $1$ on $\mathbb{R}^d$. -/
  integral_eq_one : ∫ x, f x = 1
  /-- Every suffix slice defining a prefix marginal is Lebesgue integrable. -/
  integrable_slice : ∀ (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ),
    Integrable (fun y : Fin (d - k) → ℝ ↦
      f (WithLp.toLp 2 (splitMeasurableEquiv k hk (x, y)))) volume
  /-- Each prefix marginal density is $C^n$. -/
  contDiff_marginal : ∀ (k : ℕ) (hk : k ≤ d), ContDiff ℝ n (marginalDensity f k hk)
  /-- Each conditional CDF numerator is $C^n$. -/
  contDiff_condCdfNum : ∀ i : Fin d, ContDiff ℝ n (condCdfNum f i)

/-- Every prefix marginal of a Rosenblatt-regular density is strictly positive. -/
theorem IsRosenblattRegular.marginalDensity_pos {d : ℕ} {n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ) :
    0 < marginalDensity f k hk x := by
  rw [marginalDensity_def]
  have hcont : Continuous (fun y : Fin (d - k) → ℝ ↦
      f (WithLp.toLp 2 (splitMeasurableEquiv k hk (x, y)))) :=
    hf.contDiff.continuous.comp
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_splitMeasurableEquiv_snd k hk x))
  exact integral_pos_of_integrable_nonneg_ne_zero hcont (hf.integrable_slice k hk x)
    (fun y ↦ (hf.pos _).le) (hf.pos _).ne' (x := 0)

private def tailHeadEquiv {d k : ℕ} (hk : k + 1 ≤ d) :
    ℝ × (Fin (d - (k + 1)) → ℝ) ≃ᵐ (Fin (d - k) → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
      (finCongr (by omega : d - (k + 1) = d - k - 1)))).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d - k - 1 + 1) ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
        (finCongr (by omega : d - k - 1 + 1 = d - k))))

private theorem volume_preserving_tailHeadEquiv {d k : ℕ} (hk : k + 1 ≤ d) :
    MeasurePreserving (tailHeadEquiv hk) volume volume := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (d - k - 1) ↦ ℝ)
    (finCongr (by omega : d - (k + 1) = d - k - 1))
  have h2 := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (d - k - 1 + 1) ↦ ℝ) 0).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d - k - 1 + 1) ↦ ℝ) 0)
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : Fin (d - k) ↦ ℝ)
    (finCongr (by omega : d - k - 1 + 1 = d - k))
  exact h3.comp (h2.comp ((MeasurePreserving.id volume).prod h1))

private theorem tailHeadEquiv_apply {d k : ℕ} (hk : k + 1 ≤ d) (t : ℝ)
    (y : Fin (d - (k + 1)) → ℝ) (m : Fin (d - k)) :
    tailHeadEquiv hk (t, y) m = if hm : m.1 = 0 then t else y ⟨m.1 - 1, by omega⟩ := by
  simp only [tailHeadEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
  split_ifs with hm
  · have h0 : (finCongr (by omega : d - k - 1 + 1 = d - k)).symm m = 0 := by ext; simpa
    rw [h0]
    change Fin.insertNth (α := fun _ ↦ ℝ) 0 t
      (Equiv.piCongrLeft (fun _ ↦ ℝ) (finCongr (by omega : d - (k + 1) = d - k - 1)) y) 0 = t
    exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) 0 t _
  · have hs : (finCongr (by omega : d - k - 1 + 1 = d - k)).symm m =
        Fin.succAbove 0 ⟨m.1 - 1, by omega⟩ := by ext; simp [Fin.succAbove]; omega
    rw [hs]
    change Fin.insertNth (α := fun _ ↦ ℝ) 0 t
      (Equiv.piCongrLeft (fun _ ↦ ℝ) (finCongr (by omega : d - (k + 1) = d - k - 1)) y)
      (Fin.succAbove 0 ⟨m.1 - 1, by omega⟩) = y ⟨m.1 - 1, by omega⟩
    rw [Fin.insertNth_apply_succAbove]; rfl

private theorem splitMeasurableEquiv_snoc {d k : ℕ} (hk : k + 1 ≤ d) (u : Fin k → ℝ) (t : ℝ)
    (y : Fin (d - (k + 1)) → ℝ) :
    splitMeasurableEquiv (k + 1) hk (Fin.snoc u t, y) =
      splitMeasurableEquiv k (Nat.le_of_succ_le hk) (u, tailHeadEquiv hk (t, y)) := by
  ext j
  by_cases hj1 : j.1 < k
  · rw [splitMeasurableEquiv_apply_lt (k + 1) hk _ _ j (Nat.lt_succ_of_lt hj1),
      splitMeasurableEquiv_apply_lt k (Nat.le_of_succ_le hk) _ _ j hj1]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) t u ⟨j.1, hj1⟩
  · by_cases hj2 : j.1 = k
    · rw [splitMeasurableEquiv_apply_lt (k + 1) hk _ _ j (by omega),
        splitMeasurableEquiv_apply_ge k (Nat.le_of_succ_le hk) _ _ j (by omega),
        show (⟨j.1, by omega⟩ : Fin (k + 1)) = Fin.last k from by ext; exact hj2,
        Fin.snoc_last, tailHeadEquiv_apply]
      simp [hj2]
    · rw [splitMeasurableEquiv_apply_ge (k + 1) hk _ _ j (by omega),
        splitMeasurableEquiv_apply_ge k (Nat.le_of_succ_le hk) _ _ j (by omega),
        tailHeadEquiv_apply]
      have hne : j.1 - k ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      rfl

private theorem IsRosenblattRegular.integrable_slice_snoc {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (i : Fin d) (u : Fin i.1 → ℝ) :
    Integrable
      (fun p : ℝ × (Fin (d - (i.1 + 1)) → ℝ) ↦
        f (WithLp.toLp 2 (splitMeasurableEquiv (i.1 + 1) i.2 (Fin.snoc u p.1, p.2))))
      (volume.prod volume) := by
  have heq : (fun p : ℝ × (Fin (d - (i.1 + 1)) → ℝ) ↦
      f (WithLp.toLp 2 (splitMeasurableEquiv (i.1 + 1) i.2 (Fin.snoc u p.1, p.2)))) =
      (fun y : Fin (d - i.1) → ℝ ↦
        f (WithLp.toLp 2 (splitMeasurableEquiv i.1 i.2.le (u, y)))) ∘ tailHeadEquiv i.2 :=
    funext fun p ↦ by simp [splitMeasurableEquiv_snoc]
  rw [heq]
  exact ((volume_preserving_tailHeadEquiv i.2).integrable_comp_emb
    (tailHeadEquiv i.2).measurableEmbedding).mpr (hf.integrable_slice i.1 i.2.le u)

/-- Fubini recursion for prefix marginals: integrating `marginalDensity f (i + 1)` over the $i$-th
coordinate yields `marginalDensity f i`. -/
theorem IsRosenblattRegular.integral_marginalDensity_snoc {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (i : Fin d) (u : Fin i.1 → ℝ) :
    ∫ t : ℝ, marginalDensity f (i.1 + 1) i.2 (Fin.snoc u t) =
      marginalDensity f i.1 i.2.le u := by
  calc
    ∫ t : ℝ, marginalDensity f (i.1 + 1) i.2 (Fin.snoc u t)
        = ∫ p : ℝ × (Fin (d - (i.1 + 1)) → ℝ),
            f (WithLp.toLp 2 (splitMeasurableEquiv (i.1 + 1) i.2 (Fin.snoc u p.1, p.2))) :=
          (integral_prod _ (hf.integrable_slice_snoc i u)).symm
    _ = ∫ p : ℝ × (Fin (d - (i.1 + 1)) → ℝ),
          f (WithLp.toLp 2 (splitMeasurableEquiv i.1 i.2.le (u, tailHeadEquiv i.2 p))) := by
        congr 1; funext p; rw [splitMeasurableEquiv_snoc]
    _ = marginalDensity f i.1 i.2.le u :=
        (volume_preserving_tailHeadEquiv i.2).integral_comp'
          (g := fun y ↦ f (WithLp.toLp 2 (splitMeasurableEquiv i.1 i.2.le (u, y))))

/-- Integrability of `t ↦ marginalDensity f (i + 1) (Fin.snoc u t)`. -/
theorem IsRosenblattRegular.integrable_marginalDensity_snoc {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (i : Fin d) (u : Fin i.1 → ℝ) :
    Integrable (fun t : ℝ ↦ marginalDensity f (i.1 + 1) i.2 (Fin.snoc u t)) volume :=
  (hf.integrable_slice_snoc i u).integral_prod_left

private theorem IsRosenblattRegular.continuous_condDensity {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (i : Fin d) (u : Fin i.1 → ℝ) :
    ContDiff ℝ (0 : ℕ∞ω) (condDensity f i u) := by
  have hsnoc : Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) u t) :=
    continuous_pi fun j ↦ Fin.lastCases
      (by rw [show (fun t ↦ Fin.snoc (α := fun _ ↦ ℝ) u t (Fin.last i.1)) = id from
            funext fun t ↦ Fin.snoc_last (α := fun _ ↦ ℝ) t u]; exact continuous_id)
      (fun k ↦ by rw [show (fun t ↦ Fin.snoc (α := fun _ ↦ ℝ) u t (Fin.castSucc k)) = fun _ ↦ u k
            from funext fun t ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) t u k]; exact continuous_const) j
  exact contDiff_zero.mpr (((hf.contDiff_marginal (i.1 + 1) i.2).continuous.comp hsnoc).div_const _)

/-- The conditional density is strictly positive everywhere. -/
theorem IsRosenblattRegular.condDensity_pos {d : ℕ} {n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) (i : Fin d) (u : Fin i.1 → ℝ) (t : ℝ) :
    0 < condDensity f i u t :=
  div_pos (hf.marginalDensity_pos (i.1 + 1) i.2 _) (hf.marginalDensity_pos i.1 i.2.le u)

/-- The conditional measure `condMeasure f i u` is a probability measure on $\mathbb{R}$. -/
theorem IsRosenblattRegular.isProbabilityMeasure_condMeasure {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (i : Fin d) (u : Fin i.1 → ℝ) :
    IsProbabilityMeasure (condMeasure f i u) := ⟨by
  have hint : Integrable (condDensity f i u) volume :=
    (hf.integrable_marginalDensity_snoc i u).div_const _
  rw [condMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun t ↦ (hf.condDensity_pos i u t).le),
    show ∫ t : ℝ, condDensity f i u t = 1 by
      simp only [condDensity_def, integral_div, hf.integral_marginalDensity_snoc i u]
      exact div_self (hf.marginalDensity_pos i.1 i.2.le u).ne', ENNReal.ofReal_one]⟩

/-- The $i$-th Rosenblatt coordinate equals the 1D CDF of `condMeasure f i (prefixOf x i)` at
`x i`. -/
theorem IsRosenblattRegular.rosenblattCoord_eq_cdf {d : ℕ} {n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) (i : Fin d) (x : Fin d → ℝ) :
    rosenblattCoord f i x = cdf (condMeasure f i (prefixOf x i)) (x i) := by
  have := hf.isProbabilityMeasure_condMeasure i (prefixOf x i)
  have hint : IntegrableOn (condDensity f i (prefixOf x i)) (Set.Iic (x i)) volume :=
    ((hf.integrable_marginalDensity_snoc i (prefixOf x i)).div_const _).integrableOn
  rw [cdf_eq_real, Measure.real, condMeasure_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun t ↦ (hf.condDensity_pos i (prefixOf x i) t).le),
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ (hf.condDensity_pos i (prefixOf x i) t).le)]
  simp only [rosenblattCoord_def, condCdfNum_def, prefixUpdate_def, condDensity_def, integral_div]

/-- `rosenblattMap f` maps all of $\mathbb{R}^d$ into the open unit cube $(0, 1)^d$. -/
theorem IsRosenblattRegular.rosenblattMap_mem_unitCube {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (x : EuclideanSpaceD d) :
    rosenblattMap f x ∈ unitCube d := fun i ↦ by
  rw [rosenblattMap_apply, hf.rosenblattCoord_eq_cdf i x.ofLp]
  have := hf.isProbabilityMeasure_condMeasure i (prefixOf x.ofLp i)
  exact cdf_mem_Ioo_of_density (n := (0 : ℕ∞)) (hf.continuous_condDensity i (prefixOf x.ofLp i))
    (hf.condDensity_pos i (prefixOf x.ofLp i)) (condMeasure_def f i (prefixOf x.ofLp i)) (x.ofLp i)

/-- The Rosenblatt transformation `rosenblattMap f` is $C^n$ on $\mathbb{R}^d$ (for $n \le \infty$).
-/
theorem IsRosenblattRegular.contDiff_rosenblattMap {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (hn : n ≤ ∞) :
    ContDiff ℝ n (rosenblattMap f) :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff.of_le le_top).comp
    ((contDiff_pi.mpr fun i ↦ (hf.contDiff_condCdfNum i).div
      ((hf.contDiff_marginal i.1 i.2.le).comp ((contDiff_prefixVec i.1 i.2.le).of_le hn))
      (fun x ↦ (hf.marginalDensity_pos i.1 i.2.le (prefixOf x i)).ne')).comp
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.contDiff.of_le le_top))

private theorem IsRosenblattRegular.continuous_rosenblattMap {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) :
    Continuous (rosenblattMap f) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    ((continuous_pi fun i ↦ (hf.contDiff_condCdfNum i).continuous.div
      ((hf.contDiff_marginal i.1 i.2.le).continuous.comp (contDiff_prefixVec i.1 i.2.le).continuous)
      (fun x ↦ (hf.marginalDensity_pos i.1 i.2.le (prefixOf x i)).ne')).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.continuous)

/-- Recursive prefix construction of the triangular inverse of the Rosenblatt transformation. -/
def rosenblattInvPrefix {d : ℕ} (f : EuclideanSpaceD d → ℝ) (u : EuclideanSpaceD d) :
    (k : ℕ) → (k ≤ d) → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := rosenblattInvPrefix f u k (Nat.le_of_succ_le hk)
      Fin.snoc prev ((condMeasure f ⟨k, hk⟩ prev).quantile (u ⟨k, hk⟩))

/-- The explicit triangular inverse `rosenblattInv f : ℝ^d → ℝ^d` of `rosenblattMap f`
(`main.tex:148, 159`). -/
def rosenblattInv {d : ℕ} (f : EuclideanSpaceD d → ℝ) (u : EuclideanSpaceD d) : EuclideanSpaceD d :=
  WithLp.toLp 2 (rosenblattInvPrefix f u d le_rfl)

private theorem rosenblattInvPrefix_prefix {d : ℕ} (f : EuclideanSpaceD d → ℝ)
    (u : EuclideanSpaceD d) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ d) (j : Fin k),
      rosenblattInvPrefix f u m hm ⟨j.1, lt_of_lt_of_le j.2 hkm⟩ =
        rosenblattInvPrefix f u k (le_trans hkm hm) j
  | k, 0, hkm, _, j => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm; subst hk0; exact j.elim0
  | k, m + 1, hkm, hm, j => by
      by_cases hkeq : k = m + 1
      · subst hkeq; rfl
      · have hlt : k ≤ m := by omega
        dsimp [rosenblattInvPrefix]
        rw [show (⟨j.1, lt_of_lt_of_le j.2 hkm⟩ : Fin (m + 1)) =
            Fin.castSucc ⟨j.1, lt_of_lt_of_le j.2 hlt⟩ from rfl, Fin.snoc_castSucc]
        exact rosenblattInvPrefix_prefix f u hlt (Nat.le_of_succ_le hm) j

private theorem prefixOf_rosenblattInv {d : ℕ} (f : EuclideanSpaceD d → ℝ)
    (u : EuclideanSpaceD d) (i : Fin d) :
    prefixOf (rosenblattInv f u).ofLp i = rosenblattInvPrefix f u i.1 i.2.le := by
  ext j; exact rosenblattInvPrefix_prefix f u i.2.le le_rfl j

private theorem rosenblattInv_apply {d : ℕ} (f : EuclideanSpaceD d → ℝ) (u : EuclideanSpaceD d)
    (i : Fin d) :
    (rosenblattInv f u).ofLp i =
      (condMeasure f i (rosenblattInvPrefix f u i.1 i.2.le)).quantile (u i) := by
  have h1 := rosenblattInvPrefix_prefix f u i.2 le_rfl (Fin.last i.1)
  change rosenblattInvPrefix f u d le_rfl i = _
  rw [show i = ⟨(Fin.last i.1).1, lt_of_lt_of_le (Fin.last i.1).2 i.2⟩ from by ext; rfl, h1]
  dsimp [rosenblattInvPrefix]; rw [Fin.snoc_last]

/-- `rosenblattInv f` is a left inverse of `rosenblattMap f` on all of $\mathbb{R}^d$. -/
theorem IsRosenblattRegular.rosenblattInv_rosenblattMap {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (x : EuclideanSpaceD d) :
    rosenblattInv f (rosenblattMap f x) = x := by
  have haux : ∀ (k : ℕ) (hk : k ≤ d),
      rosenblattInvPrefix f (rosenblattMap f x) k hk = prefixVec k hk x.ofLp := by
    intro k
    induction k with
    | zero => intro hk; ext j; exact j.elim0
    | succ k ih =>
      intro hk
      dsimp [rosenblattInvPrefix]
      rw [ih (Nat.le_of_succ_le hk)]
      set i : Fin d := ⟨k, hk⟩
      have := hf.isProbabilityMeasure_condMeasure i (prefixOf x.ofLp i)
      have hq : (condMeasure f i (prefixVec k (Nat.le_of_succ_le hk) x.ofLp)).quantile
          (rosenblattMap f x i) = x.ofLp i := by
        rw [rosenblattMap_apply, hf.rosenblattCoord_eq_cdf i x.ofLp]
        exact quantile_cdf_of_density (n := (0 : ℕ∞))
          (hf.continuous_condDensity i (prefixOf x.ofLp i))
          (hf.condDensity_pos i (prefixOf x.ofLp i)) (condMeasure_def f i (prefixOf x.ofLp i))
          (x.ofLp i)
      rw [hq]; ext j; exact Fin.lastCases (by simp [i]) (fun m ↦ by simp) j
  ext i; exact congrFun (haux d le_rfl) i

/-- `rosenblattInv f` is a right inverse of `rosenblattMap f` on the open unit cube $(0, 1)^d$. -/
theorem IsRosenblattRegular.rosenblattMap_rosenblattInv {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) {u : EuclideanSpaceD d}
    (hu : u ∈ unitCube d) :
    rosenblattMap f (rosenblattInv f u) = u := by
  ext i
  rw [rosenblattMap_apply, hf.rosenblattCoord_eq_cdf i (rosenblattInv f u).ofLp,
    prefixOf_rosenblattInv f u i, rosenblattInv_apply f u i]
  have := hf.isProbabilityMeasure_condMeasure i (rosenblattInvPrefix f u i.1 i.2.le)
  exact cdf_quantile_of_density (n := (0 : ℕ∞))
    (hf.continuous_condDensity i (rosenblattInvPrefix f u i.1 i.2.le))
    (hf.condDensity_pos i (rosenblattInvPrefix f u i.1 i.2.le))
    (condMeasure_def f i (rosenblattInvPrefix f u i.1 i.2.le)) (hu i)

private theorem IsRosenblattRegular.fderiv_rosenblattMap_injective {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (hn : n ≠ 0) (hn_le : n ≤ ∞)
    (x : EuclideanSpaceD d) :
    Function.Injective (fderiv ℝ (rosenblattMap f) x) := by
  have hdiff : DifferentiableAt ℝ (rosenblattMap f) x :=
    ((hf.contDiff_rosenblattMap hn_le).differentiable hn).differentiableAt
  have hdir : ∀ (j i : Fin d),
      HasDerivAt (fun t : ℝ ↦ rosenblattMap f (x + t • EuclideanSpace.single j (1 : ℝ)) i)
        ((fderiv ℝ (rosenblattMap f) x (EuclideanSpace.single j (1 : ℝ))) i) 0 := fun j i ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd : HasFDerivAt (rosenblattMap f) (fderiv ℝ (rosenblattMap f) x)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by simpa using hdiff.hasFDerivAt
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 hline)
  have hpref_eq : ∀ (i j : Fin d) (hij : i ≤ j) (t : ℝ),
      prefixOf (x + t • EuclideanSpace.single j (1 : ℝ)).ofLp i = prefixOf x.ofLp i :=
    fun i j hij t ↦ by
      ext m
      have hne : (⟨m.1, lt_trans m.2 i.2⟩ : Fin d) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [prefixOf, EuclideanSpace.single, hne]
  have hupper : ∀ (i j : Fin d), i < j →
      (fderiv ℝ (rosenblattMap f) x (EuclideanSpace.single j (1 : ℝ))) i = 0 := fun i j hij ↦ by
    have hconst : (fun t : ℝ ↦ rosenblattMap f (x + t • EuclideanSpace.single j (1 : ℝ)) i) =
        fun _ ↦ rosenblattMap f x i := funext fun t ↦ by
      simp only [rosenblattMap_apply, rosenblattCoord_def, condCdfNum_def, prefixUpdate_def]
      rw [hpref_eq i j hij.le t, show (x + t • EuclideanSpace.single j (1 : ℝ)).ofLp i = x.ofLp i
        by simp [EuclideanSpace.single, hij.ne]]
    exact (hdir j i).unique (by rw [hconst]; exact hasDerivAt_const 0 _)
  have hdiag : ∀ i : Fin d,
      0 < (fderiv ℝ (rosenblattMap f) x (EuclideanSpace.single i (1 : ℝ))) i := fun i ↦ by
    have heq : (fun t : ℝ ↦ rosenblattMap f (x + t • EuclideanSpace.single i (1 : ℝ)) i) =
        fun t ↦ cdf (condMeasure f i (prefixOf x.ofLp i)) (x.ofLp i + t) := funext fun t ↦ by
      rw [rosenblattMap_apply, hf.rosenblattCoord_eq_cdf i, hpref_eq i i le_rfl t,
        show (x + t • EuclideanSpace.single i (1 : ℝ)).ofLp i = x.ofLp i + t
          by simp [EuclideanSpace.single]]
    have := hf.isProbabilityMeasure_condMeasure i (prefixOf x.ofLp i)
    have hcd : HasDerivAt (cdf (condMeasure f i (prefixOf x.ofLp i)))
        (condDensity f i (prefixOf x.ofLp i) (x.ofLp i)) (x.ofLp i + 0) := by
      simpa using oneDim_hasDerivAt_cdf (n := (0 : ℕ∞))
        (hf.continuous_condDensity i (prefixOf x.ofLp i))
        (hf.condDensity_pos i (prefixOf x.ofLp i))
        (condMeasure_def f i (prefixOf x.ofLp i)) (x.ofLp i)
    have hshift : HasDerivAt (fun t : ℝ ↦ cdf (condMeasure f i (prefixOf x.ofLp i)) (x.ofLp i + t))
        (condDensity f i (prefixOf x.ofLp i) (x.ofLp i)) 0 := by
      have hcomp := hcd.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x.ofLp i))
      rw [mul_one] at hcomp; exact hcomp
    rw [← heq] at hshift; rw [(hdir i i).unique hshift]
    exact hf.condDensity_pos i (prefixOf x.ofLp i) (x.ofLp i)
  change Function.Injective (fderiv ℝ (rosenblattMap f) x).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hzero : ∀ k : ℕ, ∀ (hk : k < d), v ⟨k, hk⟩ = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; set i : Fin d := ⟨k, hk⟩
      have hv_decomp : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext m; simp [EuclideanSpace.single, Pi.single_apply]
      have hsum : EuclideanSpace.proj i (fderiv ℝ (rosenblattMap f) x v) = 0 := by
        have hv0 : fderiv ℝ (rosenblattMap f) x v = 0 := hv; rw [hv0, map_zero]
      rw [hv_decomp, map_sum, map_sum] at hsum; simp only [map_smul, smul_eq_mul] at hsum
      change ∑ j : Fin d,
          v j * (fderiv ℝ (rosenblattMap f) x (EuclideanSpace.single j (1 : ℝ))) i = 0 at hsum
      have honly : ∑ j : Fin d,
          v j * (fderiv ℝ (rosenblattMap f) x (EuclideanSpace.single j (1 : ℝ))) i =
          v i * (fderiv ℝ (rosenblattMap f) x (EuclideanSpace.single i (1 : ℝ))) i := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [ih j.1 hlt j.2, zero_mul]
        · rw [hupper i j hgt, mul_zero]
      rw [honly] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (hdiag i).ne'
  ext i; exact hzero i.1 i.2

/-- For $1 \le n \le \infty$, the triangular inverse `rosenblattInv f` is $C^n$ on the open unit
cube $(0, 1)^d$. -/
theorem IsRosenblattRegular.contDiffOn_rosenblattInv {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (hn : n ≠ 0) (hn_le : n ≤ ∞) :
    ContDiffOn ℝ n (rosenblattInv f) (unitCube d) := by
  intro u hu
  set x := rosenblattInv f u
  have hdiff : DifferentiableAt ℝ (rosenblattMap f) x :=
    ((hf.contDiff_rosenblattMap hn_le).differentiable hn).differentiableAt
  have hinj := hf.fderiv_rosenblattMap_injective hn hn_le x
  have hbij : Function.Bijective (fderiv ℝ (rosenblattMap f) x).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let L : EuclideanSpaceD d ≃L[ℝ] EuclideanSpaceD d :=
    (LinearEquiv.ofBijective (fderiv ℝ (rosenblattMap f) x).toLinearMap
      hbij).toContinuousLinearEquiv
  have hf' : HasFDerivAt (rosenblattMap f) (L : EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d) x := by
    convert hdiff.hasFDerivAt using 1; ext v; rfl
  have hcd := (hf.contDiff_rosenblattMap hn_le).contDiffAt (x := x)
  have hloc := hcd.to_localInverse hf' hn
  have hright : ∀ᶠ v in 𝓝 (rosenblattMap f x), rosenblattMap f (hcd.localInverse hf' hn v) = v :=
    (hcd.hasStrictFDerivAt hf' hn).eventually_right_inverse
  rw [hf.rosenblattMap_rosenblattInv hu] at hloc hright
  have heq : rosenblattInv f =ᶠ[𝓝 u] hcd.localInverse hf' hn := by
    filter_upwards [(isOpen_unitCube d).mem_nhds hu, hright] with v _ hv_inv
    have hleft := hf.rosenblattInv_rosenblattMap (hcd.localInverse hf' hn v)
    rwa [hv_inv] at hleft
  exact (hloc.congr_of_eventuallyEq heq).contDiffWithinAt

private def prefixRegion {d : ℕ} (f : EuclideanSpaceD d → ℝ) (u : Fin d → ℝ) (k : ℕ)
    (hk : k ≤ d) : Set (Fin k → ℝ) :=
  {w : Fin k → ℝ | ∀ j : Fin k,
    cdf (condMeasure f ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (fun m : Fin j.1 ↦ w ⟨m.1, lt_trans m.2 j.2⟩))
      (w j) ≤ u ⟨j.1, lt_of_lt_of_le j.2 hk⟩}

private theorem measurableSet_prefixRegion {d : ℕ} {n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) (u : Fin d → ℝ) (k : ℕ) (hk : k ≤ d) :
    MeasurableSet (prefixRegion f u k hk) := by
  have hset : prefixRegion f u k hk =
      ⋂ j : Fin k, {w : Fin k → ℝ |
        rosenblattCoord f ⟨j.1, lt_of_lt_of_le j.2 hk⟩
          (splitMeasurableEquiv k hk (w, 0)) ≤ u ⟨j.1, lt_of_lt_of_le j.2 hk⟩} := by
    ext w
    simp only [prefixRegion, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun j ↦ ?_
    set idx : Fin d := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    rw [hf.rosenblattCoord_eq_cdf idx]
    have hpref : prefixOf (splitMeasurableEquiv k hk (w, 0)) idx =
        fun m : Fin j.1 ↦ w ⟨m.1, lt_trans m.2 j.2⟩ := by
      ext m
      exact splitMeasurableEquiv_apply_lt k hk w 0 ⟨m.1, lt_trans m.2 idx.2⟩ (lt_trans m.2 j.2)
    rw [hpref, splitMeasurableEquiv_apply_lt k hk w 0 idx j.2]
  rw [hset]
  refine MeasurableSet.iInter fun j ↦ measurableSet_le ?_ measurable_const
  exact ((EuclideanSpace.proj _).continuous.measurable.comp
      hf.continuous_rosenblattMap.measurable).comp
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable.comp
      ((splitMeasurableEquiv k hk).measurable.comp (measurable_id.prodMk measurable_const)))

private theorem lintegral_prefixRegion_eq_prod {d : ℕ} {n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) (u : Fin d → ℝ) (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ (k : ℕ) (hk : k ≤ d),
      ∫⁻ w : Fin k → ℝ in prefixRegion f u k hk, ENNReal.ofReal (marginalDensity f k hk w) =
        ENNReal.ofReal (∏ j : Fin k, u ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  | 0, hk => by
    rw [show prefixRegion f u 0 hk = Set.univ from by ext w; simp [prefixRegion],
      Measure.restrict_univ]
    have hm0 : ∀ w : Fin 0 → ℝ, marginalDensity f 0 hk w = 1 := fun w ↦ by
      rw [marginalDensity_zero, hf.integral_eq_one]
    simp [hm0, volume_fin_zero_univ rfl]
  | k + 1, hk => by
    set i : Fin d := ⟨k, hk⟩; have hkle : k ≤ d := Nat.le_of_succ_le hk
    have hih := lintegral_prefixRegion_eq_prod hf u hu k hkle
    let e : (Fin k → ℝ) × ℝ ≃ᵐ (Fin (k + 1) → ℝ) :=
      MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
    have hmp : MeasurePreserving e volume volume :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k))).comp
        Measure.measurePreserving_swap
    have he_snoc : ∀ (w : Fin k → ℝ) (t : ℝ), e (w, t) = Fin.snoc w t := fun w t ↦ by
      ext j; refine Fin.lastCases ?_ (fun m ↦ ?_) j <;>
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.prodComm]
    have hsnoc_pref : ∀ (w : Fin k → ℝ) (t : ℝ) (j : Fin k),
        (fun m : Fin j.1 ↦ Fin.snoc (α := fun _ ↦ ℝ) w t
          ⟨m.1, lt_trans m.2 (Nat.lt_succ_of_lt j.2)⟩) =
        fun m : Fin j.1 ↦ w ⟨m.1, lt_trans m.2 j.2⟩ :=
      fun w t j ↦ funext fun m ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) t w ⟨m.1, lt_trans m.2 j.2⟩
    have hsnoc_init : ∀ (w : Fin k → ℝ) (t : ℝ),
        (fun m : Fin k ↦ Fin.snoc (α := fun _ ↦ ℝ) w t ⟨m.1, Nat.lt_succ_of_lt m.2⟩) = w :=
      fun w t ↦ funext fun m ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) t w m
    let S : Set ((Fin k → ℝ) × ℝ) :=
      {p | p.1 ∈ prefixRegion f u k hkle ∧ cdf (condMeasure f i p.1) p.2 ≤ u i}
    have hpre : e ⁻¹' prefixRegion f u (k + 1) hk = S := by
      ext ⟨w, t⟩
      simp only [Set.mem_preimage, prefixRegion, S, Set.mem_ofPred_eq, he_snoc]
      refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hw, ht⟩ j ↦ ?_⟩
      · have hj : cdf (condMeasure f ⟨j.1, lt_of_lt_of_le j.2 hkle⟩ (fun m : Fin j.1 ↦
            Fin.snoc (α := fun _ ↦ ℝ) w t ⟨m.1, lt_trans m.2 (Nat.lt_succ_of_lt j.2)⟩))
            (Fin.snoc (α := fun _ ↦ ℝ) w t (Fin.castSucc j)) ≤ u ⟨j.1, _⟩ := h (Fin.castSucc j)
        rwa [hsnoc_pref w t j, Fin.snoc_castSucc (α := fun _ ↦ ℝ) t w j] at hj
      · have hl : cdf (condMeasure f i (fun m : Fin k ↦
            Fin.snoc (α := fun _ ↦ ℝ) w t ⟨m.1, Nat.lt_succ_of_lt m.2⟩))
            (Fin.snoc (α := fun _ ↦ ℝ) w t (Fin.last k)) ≤ u i := h (Fin.last k)
        rwa [hsnoc_init w t, Fin.snoc_last] at hl
      · refine Fin.lastCases ?_ (fun m ↦ ?_) j
        · change cdf (condMeasure f i (fun m : Fin k ↦
            Fin.snoc (α := fun _ ↦ ℝ) w t ⟨m.1, Nat.lt_succ_of_lt m.2⟩))
            (Fin.snoc (α := fun _ ↦ ℝ) w t (Fin.last k)) ≤ u i
          rwa [hsnoc_init w t, Fin.snoc_last]
        · change cdf (condMeasure f ⟨m.1, _⟩ (fun r : Fin m.1 ↦
            Fin.snoc (α := fun _ ↦ ℝ) w t ⟨r.1, lt_trans r.2 (Nat.lt_succ_of_lt m.2)⟩))
            (Fin.snoc (α := fun _ ↦ ℝ) w t (Fin.castSucc m)) ≤ u ⟨m.1, _⟩
          rw [hsnoc_pref w t m, Fin.snoc_castSucc (α := fun _ ↦ ℝ) t w m]; exact hw m
    have hmeas_S : MeasurableSet S := by
      rw [← hpre]; exact e.measurable (measurableSet_prefixRegion hf u (k + 1) hk)
    rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding, hpre,
      ← lintegral_indicator hmeas_S]
    change ∫⁻ a : (Fin k → ℝ) × ℝ,
      S.indicator (fun p ↦ ENNReal.ofReal (marginalDensity f (k + 1) hk (e p))) a
        ∂(volume.prod volume) = _
    have hmeas_ind : AEMeasurable
        (S.indicator fun p ↦ ENNReal.ofReal (marginalDensity f (k + 1) hk (e p)))
        (volume.prod volume) :=
      ((ENNReal.measurable_ofReal.comp
        ((hf.contDiff_marginal (k + 1) hk).continuous.measurable.comp e.measurable)).indicator
        hmeas_S).aemeasurable
    rw [lintegral_prod _ hmeas_ind]
    have hinner : ∀ w : Fin k → ℝ,
        ∫⁻ t : ℝ, S.indicator
          (fun p ↦ ENNReal.ofReal (marginalDensity f (k + 1) hk (e p))) (w, t) =
        (prefixRegion f u k hkle).indicator
          (fun w ↦ ENNReal.ofReal (marginalDensity f k hkle w) * ENNReal.ofReal (u i)) w := by
      intro w
      by_cases hw : w ∈ prefixRegion f u k hkle
      · rw [Set.indicator_of_mem hw]
        have := hf.isProbabilityMeasure_condMeasure i w
        have hmono := strictMono_cdf_of_density (n := (0 : ℕ∞)) (hf.continuous_condDensity i w)
          (hf.condDensity_pos i w) (condMeasure_def f i w)
        set q := (condMeasure f i w).quantile (u i)
        have hcdf_q : cdf (condMeasure f i w) q = u i :=
          cdf_quantile_of_density (n := (0 : ℕ∞)) (hf.continuous_condDensity i w)
            (hf.condDensity_pos i w) (condMeasure_def f i w) (hu i)
        have hslice : (fun t : ℝ ↦ S.indicator
            (fun p ↦ ENNReal.ofReal (marginalDensity f (k + 1) hk (e p))) (w, t)) =
            (Set.Iic q).indicator (fun t ↦
              ENNReal.ofReal (marginalDensity f k hkle w) *
                ENNReal.ofReal (condDensity f i w t)) := by
          funext t
          have hiff : cdf (condMeasure f i w) t ≤ u i ↔ t ≤ q := by
            rw [← hcdf_q]; exact hmono.le_iff_le
          by_cases ht : t ≤ q
          · rw [Set.indicator_of_mem (show (w, t) ∈ S from ⟨hw, hiff.mpr ht⟩),
              Set.indicator_of_mem ht, he_snoc,
              ← ENNReal.ofReal_mul (hf.marginalDensity_pos k hkle w).le]
            congr 1; rw [condDensity_def, mul_div_cancel₀ _ (hf.marginalDensity_pos k hkle w).ne']
          · rw [Set.indicator_of_notMem (show (w, t) ∉ S from fun h ↦ ht (hiff.mp h.2)),
              Set.indicator_of_notMem ht]
        have hm_cd : Measurable fun t : ℝ ↦ ENNReal.ofReal (condDensity f i w t) :=
          ENNReal.measurable_ofReal.comp (hf.continuous_condDensity i w).continuous.measurable
        rw [hslice, lintegral_indicator measurableSet_Iic, lintegral_const_mul _ hm_cd,
          ← withDensity_apply _ measurableSet_Iic, ← condMeasure_def,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, ← cdf_eq_real, hcdf_q]
      · rw [Set.indicator_of_notMem hw,
          show (fun t : ℝ ↦ S.indicator
            (fun p ↦ ENNReal.ofReal (marginalDensity f (k + 1) hk (e p))) (w, t)) = fun _ ↦ 0 from
            funext fun t ↦ Set.indicator_of_notMem (fun (h : (w, t) ∈ S) ↦ hw h.1) _,
          lintegral_zero]
    simp_rw [hinner]
    have hm_mk : Measurable fun w : Fin k → ℝ ↦ ENNReal.ofReal (marginalDensity f k hkle w) :=
      ENNReal.measurable_ofReal.comp (hf.contDiff_marginal k hkle).continuous.measurable
    rw [lintegral_indicator (measurableSet_prefixRegion hf u k hkle),
      lintegral_mul_const _ hm_mk, hih,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ (hu _).1.le), Fin.prod_univ_castSucc]
    rfl

/-- **Telescoping integral identity (`main.tex:156-169`)**: For any $u \in (0, 1)^d$, the
pushforward of $f\,dx$ by `rosenblattMap f` assigns mass $\prod_{i=1}^d u_i$ to the lower-left
orthant $\{y \in \mathbb{R}^d \mid \forall i,\; y_i \le u_i\}$. -/
theorem rosenblatt_pushforward_Iic_eq_prod {d : ℕ} {n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) (u : Fin d → ℝ) (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) :
    ((volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map (rosenblattMap f))
        {y : EuclideanSpaceD d | ∀ i, y i ≤ u i} =
      ENNReal.ofReal (∏ i : Fin d, u i) := by
  have hmeas_set := measurableSet_iic_pi u
  rw [Measure.map_apply hf.continuous_rosenblattMap.measurable hmeas_set,
    withDensity_apply _ (hf.continuous_rosenblattMap.measurable hmeas_set),
    ← (volume_preserving_toLp d).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹'
      (rosenblattMap f ⁻¹' {y : EuclideanSpaceD d | ∀ i, y i ≤ u i}) =
      prefixRegion f u d le_rfl := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, prefixRegion, MeasurableEquiv.toLp_apply,
      rosenblattMap_apply]
    refine forall_congr' fun j ↦ ?_
    rw [hf.rosenblattCoord_eq_cdf j w]; rfl
  rw [hpre]
  change ∫⁻ w in prefixRegion f u d le_rfl, ENNReal.ofReal (f (WithLp.toLp 2 w)) = _
  simp_rw [← marginalDensity_self f]
  exact lintegral_prefixRegion_eq_prod hf u hu d le_rfl

/-- **Uniformity of the Rosenblatt transformation (`main.tex:148, 170`)**: For any
Rosenblatt-regular probability density $f$ on $\mathbb{R}^d$, pushing $f\,dx$ forward by
`rosenblattMap f` produces the uniform measure on $(0, 1)^d$. -/
theorem rosenblatt_map_eq_uniformCube {d : ℕ} {n : ℕ∞ω} {f : EuclideanSpaceD d → ℝ}
    (hf : IsRosenblattRegular n f) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map (rosenblattMap f) =
      uniformUnitCube d := by
  let p : Measure (EuclideanSpaceD d) := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpaceD d := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hpi_Iic : IsPiSystem (Set.range (Set.Iic : ℝ → Set ℝ)) := by
    simpa [Set.image_univ] using isPiSystem_image_Iic (Set.univ : Set ℝ)
  have hspan : (volume.restrict (Set.Ioo (0 : ℝ) 1)).FiniteSpanningSetsIn
      (Set.range (Set.Iic : ℝ → Set ℝ)) :=
    { set := fun k : ℕ ↦ Set.Iic (k : ℝ)
      set_mem := fun k ↦ ⟨(k : ℝ), rfl⟩
      finite := fun k ↦ lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp)
      spanning := Set.iUnion_eq_univ_iff.mpr fun x ↦ exists_nat_ge x }
  have hp_map : (p.map (rosenblattMap f)).map e.symm =
      Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    symm
    refine Measure.pi_eq_generateFrom (C := fun _ ↦ Set.range Set.Iic)
      (fun _ ↦ by rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic])
      (fun _ ↦ hpi_Iic) (fun _ ↦ hspan) ?_
    intro s hs; choose a ha using hs
    rw [show Set.univ.pi s = {y : Fin d → ℝ | ∀ i, y i ≤ a i} by ext y; simp [← ha]]
    have hmeas_a : MeasurableSet {y : Fin d → ℝ | ∀ i, y i ≤ a i} := by
      rw [show {y : Fin d → ℝ | ∀ i, y i ≤ a i} =
          ⋂ i : Fin d, (fun y : Fin d → ℝ ↦ y i) ⁻¹' Set.Iic (a i) by ext y; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (measurable_pi_apply i)
    rw [Measure.map_apply e.symm.measurable hmeas_a]
    change (p.map (rosenblattMap f)) {y : EuclideanSpaceD d | ∀ i, y i ≤ a i} = _
    have hrhs : ∀ i : Fin d, (volume.restrict (Set.Ioo (0 : ℝ) 1)) (s i) =
        ENNReal.ofReal (max 0 (min (a i) 1)) := fun i ↦ by
      rw [← ha i, Measure.restrict_apply measurableSet_Iic]
      by_cases h0 : a i ≤ 0
      · rw [show Set.Iic (a i) ∩ Set.Ioo (0 : ℝ) 1 = ∅ by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
            iff_false, not_and]; intro h1 h2; linarith,
          measure_empty, max_eq_left (le_trans (min_le_left _ _) h0), ENNReal.ofReal_zero]
      · push Not at h0
        by_cases h1 : a i < 1
        · rw [show Set.Iic (a i) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 (a i) by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, lt_of_le_of_lt h1 ‹_›⟩⟩,
            Real.volume_Ioc, sub_zero, min_eq_left h1.le, max_eq_right h0.le]
        · push Not at h1
          rw [show Set.Iic (a i) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
            exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ⟨ht1, ht2⟩ ↦ ⟨le_trans ht2.le h1, ht1, ht2⟩⟩,
            Real.volume_Ioo, sub_zero, min_eq_right h1, max_eq_right zero_le_one]
    simp_rw [hrhs]
    by_cases hall : ∀ i : Fin d, 0 < a i
    · let uSeq : ℕ → Fin d → ℝ := fun k i ↦ min (a i) (1 - 1 / ((k : ℝ) + 2))
      have huSeq_mem : ∀ k i, uSeq k i ∈ Set.Ioo (0 : ℝ) 1 := fun k i ↦
        ⟨lt_min (hall i) (by
            rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]),
          lt_of_le_of_lt (min_le_right _ _) (by rw [sub_lt_self_iff]; positivity)⟩
      have hmono : Monotone fun k : ℕ ↦ {y : EuclideanSpaceD d | ∀ i, y i ≤ uSeq k i} :=
        fun k₁ k₂ hle y hy i ↦ le_trans (hy i) (min_le_min_left (a i)
          (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1))
      have hUnion : (⋃ k : ℕ, {y : EuclideanSpaceD d | ∀ i, y i ≤ uSeq k i}) ∩ unitCube d =
          {y : EuclideanSpaceD d | ∀ i, y i ≤ a i} ∩ unitCube d := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, mem_unitCube]
        refine ⟨fun ⟨⟨k, hk⟩, hy⟩ ↦ ⟨fun i ↦ le_trans (hk i) (min_le_left _ _), hy⟩, ?_⟩
        rintro ⟨hy_le, hy_cube⟩
        have hex : ∀ i : Fin d, ∃ k : ℕ, y i ≤ 1 - 1 / ((k : ℝ) + 2) := fun i ↦ by
          have hgap : 0 < 1 - y i := sub_pos.mpr (hy_cube i).2
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - y i))
          refine ⟨k, ?_⟩
          have h1 : 1 / ((k : ℝ) + 2) < 1 - y i := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hgap).mp hk]
          linarith
        choose K hK using hex
        refine ⟨⟨Finset.univ.sup K, fun i ↦ le_min (hy_le i) (le_trans (hK i)
          (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) 1))⟩, hy_cube⟩
        have hle : K i ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ i); gcongr
      have hsupp : ∀ s : Set (EuclideanSpaceD d), MeasurableSet s →
          (p.map (rosenblattMap f)) (s ∩ unitCube d) = (p.map (rosenblattMap f)) s := fun s hs ↦ by
        rw [Measure.map_apply hf.continuous_rosenblattMap.measurable
            (hs.inter (isOpen_unitCube d).measurableSet),
          Measure.map_apply hf.continuous_rosenblattMap.measurable hs]
        congr 1; ext x; simp [hf.rosenblattMap_mem_unitCube x]
      rw [← hsupp _ (measurableSet_iic_pi a), ← hUnion,
        hsupp _ (MeasurableSet.iUnion fun k ↦ measurableSet_iic_pi (uSeq k)), hmono.measure_iUnion]
      simp_rw [show ∀ k : ℕ,
          (p.map (rosenblattMap f)) {y : EuclideanSpaceD d | ∀ i, y i ≤ uSeq k i} =
            ENNReal.ofReal (∏ i : Fin d, uSeq k i) from
        fun k ↦ rosenblatt_pushforward_Iic_eq_prod hf (uSeq k) (huSeq_mem k)]
      have hcoord_tendsto : ∀ i : Fin d, Tendsto (fun k : ℕ ↦ uSeq k i) atTop (𝓝 (min (a i) 1)) :=
        fun i ↦ by
          have hlim : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [sub_zero] at hlim; exact tendsto_const_nhds.min hlim
      have hprod_real : Tendsto (fun k : ℕ ↦ ∏ i : Fin d, uSeq k i) atTop
          (𝓝 (∏ i : Fin d, min (a i) 1)) := by
        have haux : ∀ s : Finset (Fin d),
            Tendsto (fun k : ℕ ↦ ∏ i ∈ s, uSeq k i) atTop (𝓝 (∏ i ∈ s, min (a i) 1)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact (hcoord_tendsto i).mul ih
        exact haux Finset.univ
      have hprod_mono : Monotone fun k : ℕ ↦ ENNReal.ofReal (∏ i : Fin d, uSeq k i) :=
        fun k₁ k₂ hle ↦ by
          dsimp only
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (huSeq_mem k₁ i).1.le),
            ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (huSeq_mem k₂ i).1.le)]
          exact Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left (a i)
            (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1))
      rw [tendsto_nhds_unique (tendsto_atTop_iSup hprod_mono)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod_real)]
      have hnonneg : ∀ i : Fin d, 0 ≤ min (a i) 1 := fun i ↦ le_min (hall i).le zero_le_one
      simp_rw [fun i ↦ max_eq_right (hnonneg i)]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hnonneg i)]
    · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      rw [Measure.map_apply hf.continuous_rosenblattMap.measurable (measurableSet_iic_pi a),
        show rosenblattMap f ⁻¹' {y : EuclideanSpaceD d | ∀ i, y i ≤ a i} = ∅ by
          ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_forall]
          exact ⟨i₀, not_le.mpr (lt_of_le_of_lt hi₀ (hf.rosenblattMap_mem_unitCube x i₀).1)⟩,
        measure_empty]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [max_eq_left (le_trans (min_le_left _ _) hi₀), ENNReal.ofReal_zero])).symm
  rw [uniformUnitCube_def, ← hp_map]
  change p.map (rosenblattMap f) = ((p.map (rosenblattMap f)).map e.symm).map e
  rw [Measure.map_map e.measurable e.symm.measurable,
    show (e : (Fin d → ℝ) → EuclideanSpaceD d) ∘ e.symm = id from funext e.apply_symm_apply,
    Measure.map_id]

private theorem IsRosenblattRegular.eq_of_map_rosenblattMap_eq {d : ℕ} {n : ℕ∞ω}
    {f : EuclideanSpaceD d → ℝ} (hf : IsRosenblattRegular n f) (hn : n ≠ 0) (hn_le : n ≤ ∞)
    {μ ν : Measure (EuclideanSpaceD d)}
    (heq : μ.map (rosenblattMap f) = ν.map (rosenblattMap f)) : μ = ν := by
  classical
  let g : EuclideanSpaceD d → EuclideanSpaceD d :=
    fun u ↦ if u ∈ unitCube d then rosenblattInv f u else 0
  have hg_meas : Measurable g := measurable_of_isOpen fun t ht ↦ by
    rw [show g ⁻¹' t = (unitCube d ∩ rosenblattInv f ⁻¹' t) ∪
        ((unitCube d)ᶜ ∩ {u : EuclideanSpaceD d | (0 : EuclideanSpaceD d) ∈ t}) by
      ext u; simp only [Set.mem_preimage, g, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]; split_ifs with hu <;> simp [hu]]
    have h1 := (hf.contDiffOn_rosenblattInv hn hn_le).continuousOn.isOpen_inter_preimage
      (isOpen_unitCube d) ht
    have h2 : MeasurableSet ({u : EuclideanSpaceD d | (0 : EuclideanSpaceD d) ∈ t}) := by
      by_cases h0 : (0 : EuclideanSpaceD d) ∈ t <;> simp [h0]
    exact h1.measurableSet.union ((isOpen_unitCube d).measurableSet.compl.inter h2)
  have hcomp : g ∘ rosenblattMap f = id := funext fun x ↦ by
    change (if rosenblattMap f x ∈ unitCube d then rosenblattInv f (rosenblattMap f x) else 0) = x
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hf.rosenblattMap_mem_unitCube x) h,
      hf.rosenblattInv_rosenblattMap x]
  have hm := hf.continuous_rosenblattMap.measurable
  rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν), ← hcomp,
    ← Measure.map_map hg_meas hm, ← Measure.map_map hg_meas hm, heq]

/-- **General $d$-dimensional Rosenblatt $C^n$ diffeomorphism (`main.tex:148, 181`)**: Given two
Rosenblatt-regular $C^n$ probability densities $f_1, f_2$ on $\mathbb{R}^d$ with
$1 \le n \le \infty$, $\boldsymbol{\varphi} := (\boldsymbol{\varphi}^2)^{-1} \circ
\boldsymbol{\varphi}^1$ is a global $C^n$ diffeomorphism $\mathbb{R}^d \to \mathbb{R}^d$. -/
def rosenblattBetweenContDiffDiffeomorph {d : ℕ} {n : ℕ∞ω} {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁ : IsRosenblattRegular n f₁) (hf₂ : IsRosenblattRegular n f₂) (hn : n ≠ 0)
    (hn_le : n ≤ ∞) :
    Diffeomorph (EuclideanModel d) (EuclideanModel d) (EuclideanSpaceD d) (EuclideanSpaceD d) n
    where
  toFun := rosenblattInv f₂ ∘ rosenblattMap f₁
  invFun := rosenblattInv f₁ ∘ rosenblattMap f₂
  left_inv x := by
    dsimp [Function.comp]
    rw [hf₂.rosenblattMap_rosenblattInv (hf₁.rosenblattMap_mem_unitCube x),
      hf₁.rosenblattInv_rosenblattMap x]
  right_inv y := by
    dsimp [Function.comp]
    rw [hf₁.rosenblattMap_rosenblattInv (hf₂.rosenblattMap_mem_unitCube y),
      hf₂.rosenblattInv_rosenblattMap y]
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
    exact fun x ↦ ((hf₂.contDiffOn_rosenblattInv hn hn_le).contDiffAt
      ((isOpen_unitCube d).mem_nhds (hf₁.rosenblattMap_mem_unitCube x))).comp x
      (hf₁.contDiff_rosenblattMap hn_le).contDiffAt
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
    exact fun y ↦ ((hf₁.contDiffOn_rosenblattInv hn hn_le).contDiffAt
      ((isOpen_unitCube d).mem_nhds (hf₂.rosenblattMap_mem_unitCube y))).comp y
      (hf₂.contDiff_rosenblattMap hn_le).contDiffAt

/-- Evaluation lemma for `rosenblattBetweenContDiffDiffeomorph`. -/
@[simp]
theorem rosenblattBetweenContDiffDiffeomorph_apply {d : ℕ} {n : ℕ∞ω} {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁ : IsRosenblattRegular n f₁) (hf₂ : IsRosenblattRegular n f₂) (hn : n ≠ 0) (hn_le : n ≤ ∞)
    (x : EuclideanSpaceD d) :
    rosenblattBetweenContDiffDiffeomorph hf₁ hf₂ hn hn_le x =
      rosenblattInv f₂ (rosenblattMap f₁ x) := by rfl

/-- `rosenblattBetweenContDiffDiffeomorph` pushes $f_1\,dx$ forward to $f_2\,dx$
(`main.tex:144-171`). -/
theorem map_rosenblattBetweenContDiffDiffeomorph {d : ℕ} {n : ℕ∞ω} {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁ : IsRosenblattRegular n f₁) (hf₂ : IsRosenblattRegular n f₂) (hn : n ≠ 0)
    (hn_le : n ≤ ∞) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))).map
        (rosenblattBetweenContDiffDiffeomorph hf₁ hf₂ hn hn_le) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) := by
  refine hf₂.eq_of_map_rosenblattMap_eq hn hn_le ?_
  let φ := rosenblattBetweenContDiffDiffeomorph hf₁ hf₂ hn hn_le
  rw [Measure.map_map hf₂.continuous_rosenblattMap.measurable φ.continuous.measurable]
  have hcomp : rosenblattMap f₂ ∘ φ = rosenblattMap f₁ :=
    funext fun x ↦ hf₂.rosenblattMap_rosenblattInv (hf₁.rosenblattMap_mem_unitCube x)
  rw [hcomp, rosenblatt_map_eq_uniformCube hf₁, rosenblatt_map_eq_uniformCube hf₂]

/-- **General $d$-dimensional smooth Rosenblatt diffeomorphism (`main.tex:144-171`)**: Given two
$C^\infty$ Rosenblatt-regular probability densities $f_1, f_2$ on $\mathbb{R}^d$,
$\boldsymbol{\varphi} := (\boldsymbol{\varphi}^2)^{-1} \circ \boldsymbol{\varphi}^1$ is a
`EuclideanDiffeomorph d`. -/
def rosenblattBetweenDiffeomorph {d : ℕ} {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁ : IsRosenblattRegular ∞ f₁) (hf₂ : IsRosenblattRegular ∞ f₂) :
    EuclideanDiffeomorph d :=
  rosenblattBetweenContDiffDiffeomorph hf₁ hf₂ (by simp) le_rfl

/-- `rosenblattBetweenDiffeomorph` pushes $f_1\,dx$ forward to $f_2\,dx$ (`main.tex:144-171`). -/
theorem map_rosenblattBetweenDiffeomorph {d : ℕ} {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁ : IsRosenblattRegular ∞ f₁) (hf₂ : IsRosenblattRegular ∞ f₂) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))).map
        (rosenblattBetweenDiffeomorph hf₁ hf₂) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) :=
  map_rosenblattBetweenContDiffDiffeomorph hf₁ hf₂ (by simp) le_rfl

/-! ### Verification of `IsRosenblattRegular`: Product Densities, 1D, and Standard Gaussian -/

private theorem contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {n : ℕ∞ω} (s : Finset ι) (F : ι → E → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ n (F i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, F i x) = fun x ↦ F a x * ∏ i ∈ s, F i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem prod_splitMeasurableEquiv {d : ℕ} (g : Fin d → ℝ → ℝ) (k : ℕ) (hk : k ≤ d)
    (x : Fin k → ℝ) (y : Fin (d - k) → ℝ) :
    (∏ j : Fin d, g j (splitMeasurableEquiv k hk (x, y) j)) =
      (∏ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (x j)) *
        (∏ j : Fin (d - k), g ⟨k + j.1, by omega⟩ (y j)) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d ↦ j.1 < k)]
  congr 1
  · refine (Finset.prod_bij (fun (j : Fin k) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin d))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by
        rw [splitMeasurableEquiv_apply_lt k hk x y ⟨j.1, lt_of_lt_of_le j.2 hk⟩ j.2])).symm
  · refine (Finset.prod_bij (fun (j : Fin (d - k)) _ ↦ (⟨k + j.1, by omega⟩ : Fin d))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.1 - k, by have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_univ _, by ext; have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
      (fun j _ ↦ by
        rw [splitMeasurableEquiv_apply_ge k hk x y ⟨k + j.1, by omega⟩ (Nat.le_add_right k j.1)]
        congr 2; ext; simp)).symm

/-- Every product of 1D strictly positive $C^n$ probability densities (for $n \le \infty$) satisfies
`IsRosenblattRegular n`. -/
theorem isRosenblattRegular_prod {d : ℕ} {n : ℕ∞ω} (hn : n ≤ ∞) (g : Fin d → ℝ → ℝ)
    (hg_cd : ∀ i, ContDiff ℝ n (g i)) (hg_pos : ∀ i t, 0 < g i t)
    (hg_int : ∀ i, Integrable (g i) volume) (hg_one : ∀ i, ∫ t : ℝ, g i t = 1) :
    IsRosenblattRegular n (fun x : EuclideanSpaceD d ↦ ∏ i : Fin d, g i (x i)) := by
  have hsplit : ∀ (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ) (y : Fin (d - k) → ℝ),
      (∏ i : Fin d, g i ((WithLp.toLp 2 (splitMeasurableEquiv k hk (x, y))) i)) =
        (∏ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (x j)) *
          (∏ j : Fin (d - k), g ⟨k + j.1, by omega⟩ (y j)) :=
    fun k hk x y ↦ prod_splitMeasurableEquiv g k hk x y
  have hmarg : ∀ (k : ℕ) (hk : k ≤ d) (x : Fin k → ℝ),
      marginalDensity (fun x : EuclideanSpaceD d ↦ ∏ i : Fin d, g i (x i)) k hk x =
        ∏ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (x j) := fun k hk x ↦ by
    rw [marginalDensity_def]; simp_rw [hsplit k hk x]; rw [integral_const_mul]
    have htail : ∫ y : Fin (d - k) → ℝ, ∏ j : Fin (d - k), g ⟨k + j.1, by omega⟩ (y j) = 1 := by
      change ∫ y : Fin (d - k) → ℝ, ∏ j : Fin (d - k), g ⟨k + j.1, by omega⟩ (y j)
        ∂Measure.pi (fun _ : Fin (d - k) ↦ volume) = 1
      rw [integral_fintype_prod_eq_prod]; exact Finset.prod_eq_one fun j _ ↦ hg_one _
    rw [htail, mul_one]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, (m : ℕ∞ω) = n := by
    cases n with
    | top => exact absurd hn (by decide)
    | coe m => exact ⟨m, rfl⟩
  refine
    { contDiff := contDiff_finset_prod Finset.univ (fun i x ↦ g i (EuclideanSpace.proj i x))
        fun i _ ↦ (hg_cd i).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff.of_le le_top)
      pos := fun x ↦ Finset.prod_pos fun i _ ↦ hg_pos i (x i)
      integrable := by
        rw [← (volume_preserving_toLp d).integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
        exact Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) hg_int
      integral_eq_one := by
        rw [← (volume_preserving_toLp d).integral_comp'
          (g := fun x : EuclideanSpaceD d ↦ ∏ i : Fin d, g i (x i))]
        change ∫ x : Fin d → ℝ, ∏ i : Fin d, g i (x i) ∂Measure.pi (fun _ : Fin d ↦ volume) = 1
        rw [integral_fintype_prod_eq_prod]; exact Finset.prod_eq_one fun j _ ↦ hg_one _
      integrable_slice := fun k hk x ↦ by
        simp_rw [hsplit k hk x]
        exact (Integrable.fintype_prod (μ := fun _ : Fin (d - k) ↦ (volume : Measure ℝ))
          (fun j : Fin (d - k) ↦ hg_int ⟨k + j.1, by omega⟩)).const_mul _
      contDiff_marginal := fun k hk ↦ by
        rw [show marginalDensity (fun x : EuclideanSpaceD d ↦ ∏ i : Fin d, g i (x i)) k hk =
            fun x : Fin k → ℝ ↦ ∏ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (x j) from
          funext (hmarg k hk)]
        exact contDiff_finset_prod Finset.univ _ fun j _ ↦
          (hg_cd ⟨j.1, lt_of_lt_of_le j.2 hk⟩).comp
            ((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).of_le hn)
      contDiff_condCdfNum := fun i ↦ by
        let μi : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (g i t))
        have : IsProbabilityMeasure μi := ⟨by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal (hg_int i)
              (Filter.Eventually.of_forall fun t ↦ (hg_pos i t).le),
            hg_one i, ENNReal.ofReal_one]⟩
        have hnum : condCdfNum (fun x : EuclideanSpaceD d ↦ ∏ j : Fin d, g j (x j)) i =
            fun x : Fin d → ℝ ↦
              (∏ j : Fin i.1, g ⟨j.1, lt_trans j.2 i.2⟩ (x ⟨j.1, lt_trans j.2 i.2⟩)) *
                cdf μi (x i) := funext fun x ↦ by
          rw [condCdfNum_def]
          simp_rw [show ∀ t : ℝ,
              marginalDensity (fun z : EuclideanSpaceD d ↦ ∏ j : Fin d, g j (z j))
                  (i.1 + 1) i.2 (prefixUpdate x i t) =
                (∏ j : Fin i.1, g ⟨j.1, lt_trans j.2 i.2⟩ (x ⟨j.1, lt_trans j.2 i.2⟩)) * g i t
            from fun t ↦ by
              rw [hmarg (i.1 + 1) i.2 (prefixUpdate x i t), Fin.prod_univ_castSucc]
              simp [prefixUpdate_def]]
          rw [integral_const_mul, cdf_eq_real, Measure.real, withDensity_apply _ measurableSet_Iic,
            ← ofReal_integral_eq_lintegral_ofReal (hg_int i).integrableOn
              (Filter.Eventually.of_forall fun t ↦ (hg_pos i t).le),
            ENNReal.toReal_ofReal (integral_nonneg fun t ↦ (hg_pos i t).le)]
        rw [hnum]
        have hpref_cd := contDiff_finset_prod Finset.univ
          (fun j : Fin i.1 ↦ fun x : Fin d → ℝ ↦
            g ⟨j.1, lt_trans j.2 i.2⟩ (x ⟨j.1, lt_trans j.2 i.2⟩))
          fun j _ ↦ (hg_cd ⟨j.1, lt_trans j.2 i.2⟩).comp
            ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) ⟨j.1, lt_trans j.2 i.2⟩).of_le hn)
        have hcdf_cd : ContDiff ℝ (m : ℕ∞ω) (cdf μi) :=
          (contDiff_cdf_of_density (hg_cd i) (hg_pos i) rfl).of_le
            (WithTop.coe_le_coe.mpr le_self_add)
        exact hpref_cd.mul (hcdf_cd.comp ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).of_le hn)) }

/-- Every 1D strictly positive $C^n$ probability density (for $n \le \infty$) automatically
satisfies `IsRosenblattRegular n`. -/
theorem isRosenblattRegular_of_dim_one {n : ℕ∞ω} (hn : n ≤ ∞) {f : EuclideanSpaceD 1 → ℝ}
    (hf_cd : ContDiff ℝ n f) (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f volume)
    (hf_one : ∫ x, f x = 1) :
    IsRosenblattRegular n f := by
  let g : Fin 1 → ℝ → ℝ := fun _ t ↦ f (euclideanOneEquivReal.symm t)
  have hfeq : f = fun x : EuclideanSpaceD 1 ↦ ∏ i : Fin 1, g i (x i) := by
    funext x; rw [Fin.prod_univ_one]
    change f x = f (euclideanOneEquivReal.symm (euclideanOneEquivReal x))
    rw [euclideanOneEquivReal.symm_apply_apply]
  rw [hfeq]
  have hmp := volume_preserving_euclideanOneEquivReal.symm
    euclideanOneEquivReal.toHomeomorph.toMeasurableEquiv
  have hemb := euclideanOneEquivReal.toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
  refine isRosenblattRegular_prod hn g
    (fun _ ↦ hf_cd.comp (euclideanOneEquivReal.symm.contDiff.of_le le_top))
    (fun _ _ ↦ hf_pos _) (fun _ ↦ (hmp.integrable_comp_emb hemb).mpr hf_int) (fun _ ↦ ?_)
  change ∫ t : ℝ, f (euclideanOneEquivReal.toHomeomorph.toMeasurableEquiv.symm t) = 1
  rw [hmp.integral_comp' (g := f), hf_one]

/-- The standard multivariate Gaussian density on $\mathbb{R}^d$ factors as the product of $d$
copies of the 1D standard normal density `gaussianPDFReal 0 1`. -/
theorem multivariateGaussianPDFReal_zero_one_eq_prod (d : ℕ) (x : EuclideanSpaceD d) :
    TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpaceD d) 1 x =
      ∏ i : Fin d, gaussianPDFReal 0 1 (x i) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (mul_one (1 : Matrix (Fin d) (Fin d) ℝ))
  have hlin1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [hinv1, sub_zero, hlin1]
  simp only [Fintype.card_fin, Matrix.det_one, one_rpow, mul_one, gaussianPDFReal_def,
    NNReal.coe_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  have hpi_pos : (0 : ℝ) < 2 * π := by positivity
  have hconst : (2 * π) ^ (-(d : ℝ) / 2) = (√(2 * π))⁻¹ ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hpi_pos.le]
    congr 1; ring
  have hinner : ⟪x, x⟫ = ∑ i : Fin d, (x i) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, sq]
  rw [hconst, hinner]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  ring

/-- The standard multivariate Gaussian density $\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$ on
$\mathbb{R}^d$ is $C^\infty$ Rosenblatt-regular (`main.tex:174-179`). -/
theorem isRosenblattRegular_stdGaussianPDF (d : ℕ) :
    IsRosenblattRegular ∞
      (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpaceD d) 1) := by
  rw [show TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpaceD d) 1 =
      fun x : EuclideanSpaceD d ↦ ∏ i : Fin d, gaussianPDFReal 0 1 (x i) from
    funext (multivariateGaussianPDFReal_zero_one_eq_prod d)]
  have h1d_cd : ContDiff ℝ ∞ (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    have hpoly : ContDiff ℝ ∞ (fun x : ℝ ↦ -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) :=
      (((contDiff_id.sub contDiff_const).pow 2).neg).div_const _
    exact contDiff_const.mul ((contDiff_exp.of_le le_top).comp hpoly)
  have h1d_pos : ∀ t : ℝ, 0 < gaussianPDFReal 0 1 t := fun t ↦ by
    rw [gaussianPDFReal_def]; positivity
  exact isRosenblattRegular_prod le_rfl (fun _ : Fin d ↦ gaussianPDFReal 0 1)
    (fun _ ↦ h1d_cd) (fun _ ↦ h1d_pos)
    (fun _ ↦ integrable_gaussianPDFReal 0 1)
    (fun _ ↦ integral_gaussianPDFReal_eq_one 0 one_ne_zero)

end MultiDim

end

end Papers.arxiv_2507_00616

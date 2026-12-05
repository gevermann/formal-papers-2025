module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Universal Complexity
   Bounds for Universal Gradient Methods in Nonlinear Optimization", arXiv:2509.20902,
   https://arxiv.org/abs/2509.20902. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.CurvatureIntegral

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complexity Gauges and Curvature Scale Bounds

Inverse complexity gauges $s_f$ and $\hat{s}_f$, curvature scale bounds $\gamma_f$ and
$\hat{\gamma}_f$, their inversion/equivalence laws, square-root scaling, and antitonicity.

## Main declarations

- **Global curvature complexity gauge $s_f$**:
  `Papers.«arxiv-2509.20902».complexityGauge`, `Papers.«arxiv-2509.20902».complexityGauge_def`,
  `Papers.«arxiv-2509.20902».complexityGauge_zero`,
  `Papers.«arxiv-2509.20902».complexityGauge_nonneg`,
  `Papers.«arxiv-2509.20902».globalCurvatureBound_complexityGauge`,
  `Papers.«arxiv-2509.20902».complexityGauge_eq`, `Papers.«arxiv-2509.20902».complexityGauge_pos`,
  `Papers.«arxiv-2509.20902».complexityGauge_le_iff`,
  `Papers.«arxiv-2509.20902».le_complexityGauge_iff`,
  `Papers.«arxiv-2509.20902».strictMonoOn_complexityGauge`,
  `Papers.«arxiv-2509.20902».monotoneOn_complexityGauge`.
- **Integrated curvature complexity gauge $\hat{s}_f$**:
  `Papers.«arxiv-2509.20902».integralComplexityGauge`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_def`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_zero`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_nonneg`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_mem_curvatureDomain`,
  `Papers.«arxiv-2509.20902».exists_pos_globalCurvatureBound_of_pos_mem_image`,
  `Papers.«arxiv-2509.20902».globalCurvatureIntegral_mem_Icc_image`,
  `Papers.«arxiv-2509.20902».globalCurvatureIntegral_integralComplexityGauge`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_eq`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_pos`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_le_iff`,
  `Papers.«arxiv-2509.20902».le_integralComplexityGauge_iff`,
  `Papers.«arxiv-2509.20902».strictMonoOn_integralComplexityGauge`,
  `Papers.«arxiv-2509.20902».integralComplexityGauge_smul_le`.
- **Curvature scale bounds $\gamma_f$ and $\hat{\gamma}_f$**:
  `Papers.«arxiv-2509.20902».curvatureScaleBound`,
  `Papers.«arxiv-2509.20902».curvatureScaleBound_def`,
  `Papers.«arxiv-2509.20902».curvatureScaleBound_nonneg`,
  `Papers.«arxiv-2509.20902».curvatureScaleBound_pos`,
  `Papers.«arxiv-2509.20902».exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound`,
  `Papers.«arxiv-2509.20902».integralCurvatureScaleBound`,
  `Papers.«arxiv-2509.20902».integralCurvatureScaleBound_def`,
  `Papers.«arxiv-2509.20902».integralCurvatureScaleBound_nonneg`,
  `Papers.«arxiv-2509.20902».integralCurvatureScaleBound_pos`,
  `Papers.«arxiv-2509.20902».scaleBound_antitone_step`,
  `Papers.«arxiv-2509.20902».integralCurvatureScaleBound_antitoneOn`,
  `Papers.«arxiv-2509.20902».integralCurvatureScaleBound_smul_ge`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 3 (`\label{sc-CompGM}`, lines 657–666): `\label{def-CompGauge}`, `\label{def-CGauge}`.
- Section 4 (`\label{sc-NonConv}`, lines 781–817): `\label{def-HatS}`, `\label{lm-HSig}`,
  `\label{eq-HSig}`, `\label{def-HGammaF}`, `\label{eq-HGNon}`.
- Section 5 (`\label{sc-UMSimple}`, lines 1045–1056): `\label{def-GammaF}`.

## Formalization notes

- Minor typo in `SelfGMArXiv.tex:792` (`\label{eq-HSig}`): prints $\hat{s}_t(t)$ for $\hat{s}_f(t)$.
-/

public section

noncomputable section

open Filter MeasureTheory Optimization Set Topology

namespace Papers.arxiv_2509_20902

section GaugesAndScales

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complexity gauge $s_f(t) = \inf \{r \ge 0 : t \le \hat{\mu}_f(\mathrm{univ}; r)\}$. -/
def complexityGauge (f : E → ℝ) (t : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ t ≤ globalCurvatureBound f univ r}

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».complexityGauge`. -/
theorem complexityGauge_def (f : E → ℝ) (t : ℝ) :
    complexityGauge f t = sInf {r : ℝ | 0 ≤ r ∧ t ≤ globalCurvatureBound f univ r} := by
  rfl

@[simp, grind =]
theorem complexityGauge_zero (f : E → ℝ) : complexityGauge f 0 = 0 := by
  rw [complexityGauge_def]
  exact le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨le_rfl, by simp⟩)
    (Real.sInf_nonneg fun _ hr ↦ hr.1)

/-- Nonnegativity of `complexityGauge f t`. -/
theorem complexityGauge_nonneg (f : E → ℝ) (t : ℝ) : 0 ≤ complexityGauge f t := by
  rw [complexityGauge_def]
  exact Real.sInf_nonneg fun _ hr ↦ hr.1

/-- Inversion identity `globalCurvatureBound f univ (complexityGauge f t) = t` for `t ≥ 0`. -/
theorem globalCurvatureBound_complexityGauge {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t : ℝ} (ht : 0 ≤ t) : globalCurvatureBound f univ (complexityGauge f t) = t := by
  obtain ⟨t₀, hμ₀⟩ := hne
  obtain ⟨R, hR⟩ := ((tendsto_globalCurvatureBound_atTop h hconv ⟨t₀, hμ₀⟩).eventually_ge_atTop
    t).exists
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc (le_max_right R 0)
    ((continuousOn_globalCurvatureBound h).mono fun τ hτ ↦ mem_curvatureDomain_univ_of_pos hμ₀
      hτ.1) (by simpa [globalCurvatureBound_zero] using ⟨ht, hR.trans (h.mono (le_max_left R 0))⟩)
  have hmono := strictMonoOn_globalCurvatureBound_of_convexOn h hconv ⟨t₀, hμ₀⟩
  have hset : {r' : ℝ | 0 ≤ r' ∧ t ≤ globalCurvatureBound f univ r'} = Ici r := by
    ext r'; simp only [Set.mem_ofPred_eq, mem_Ici]
    exact ⟨fun ⟨hr'₀, hr't⟩ ↦ (hmono.le_iff_le hr_icc.1 hr'₀).1 (hr_eq.symm ▸ hr't),
      fun hr' ↦ ⟨hr_icc.1.trans hr', hr_eq ▸ hmono.monotoneOn hr_icc.1 (hr_icc.1.trans hr') hr'⟩⟩
  rw [complexityGauge_def, hset, csInf_Ici, hr_eq]

/-- Uniqueness of `complexityGauge`. -/
theorem complexityGauge_eq {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {r t : ℝ} (hr : 0 ≤ r) (heq : globalCurvatureBound f univ r = t) : complexityGauge f t = r :=
  (strictMonoOn_globalCurvatureBound_of_convexOn h hconv hne).injOn (complexityGauge_nonneg f t)
    hr ((globalCurvatureBound_complexityGauge h hconv hne
      (heq ▸ globalCurvatureBound_nonneg f univ r)).trans heq.symm)

/-- Strict positivity of `complexityGauge f t` for `t > 0`. -/
theorem complexityGauge_pos {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t : ℝ} (ht : 0 < t) : 0 < complexityGauge f t := by
  refine (complexityGauge_nonneg f t).lt_of_ne' fun h0 ↦ ?_
  have heq := globalCurvatureBound_complexityGauge h hconv hne ht.le
  rw [h0, globalCurvatureBound_zero] at heq; linarith

/-- Equivalence `complexityGauge f t ≤ r ↔ t ≤ globalCurvatureBound f univ r` for `t, r ≥ 0`. -/
theorem complexityGauge_le_iff {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    complexityGauge f t ≤ r ↔ t ≤ globalCurvatureBound f univ r := by
  simpa [globalCurvatureBound_complexityGauge h hconv hne ht] using
    ((strictMonoOn_globalCurvatureBound_of_convexOn h hconv hne).le_iff_le
      (complexityGauge_nonneg f t) hr).symm

/-- Equivalence `r ≤ complexityGauge f t ↔ globalCurvatureBound f univ r ≤ t` for `t, r ≥ 0`. -/
theorem le_complexityGauge_iff {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    r ≤ complexityGauge f t ↔ globalCurvatureBound f univ r ≤ t := by
  simpa [globalCurvatureBound_complexityGauge h hconv hne ht] using
    ((strictMonoOn_globalCurvatureBound_of_convexOn h hconv hne).le_iff_le
      hr (complexityGauge_nonneg f t)).symm

/-- Strict monotonicity of `complexityGauge f` on `[0, ∞)`. -/
theorem strictMonoOn_complexityGauge {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) :
    StrictMonoOn (complexityGauge f) (Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
  have hmono := (strictMonoOn_globalCurvatureBound_of_convexOn h hconv hne).lt_iff_lt
    (complexityGauge_nonneg f t₁) (complexityGauge_nonneg f t₂)
  rw [globalCurvatureBound_complexityGauge h hconv hne ht₁,
    globalCurvatureBound_complexityGauge h hconv hne ht₂] at hmono
  exact hmono.1 hlt

/-- Monotonicity of `complexityGauge f` on `[0, ∞)`. -/
theorem monotoneOn_complexityGauge {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) :
    MonotoneOn (complexityGauge f) (Ici 0) :=
  (strictMonoOn_complexityGauge h hconv hne).monotoneOn

/-- Integrated complexity gauge
$\hat{s}_f(t) = \inf \{r \in \Gamma(D) : t \le \hat{\sigma}_f(D; r)\}$. -/
def integralComplexityGauge (f : E → ℝ) (D : Set E) (t : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ curvatureDomain D ∧ t ≤ globalCurvatureIntegral f D r}

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».integralComplexityGauge`. -/
theorem integralComplexityGauge_def (f : E → ℝ) (D : Set E) (t : ℝ) :
    integralComplexityGauge f D t =
      sInf {r : ℝ | r ∈ curvatureDomain D ∧ t ≤ globalCurvatureIntegral f D r} := by
  rfl

@[simp, grind =]
theorem integralComplexityGauge_zero (f : E → ℝ) (D : Set E) :
    integralComplexityGauge f D 0 = 0 := by
  rw [integralComplexityGauge_def]
  exact le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨zero_mem_curvatureDomain D, by simp⟩)
    (Real.sInf_nonneg fun _ hr ↦ hr.1.1)

/-- Nonnegativity of `integralComplexityGauge f D t`. -/
theorem integralComplexityGauge_nonneg (f : E → ℝ) (D : Set E) (t : ℝ) :
    0 ≤ integralComplexityGauge f D t := by
  rw [integralComplexityGauge_def]
  exact Real.sInf_nonneg fun _ hr ↦ hr.1.1

/-- Membership in `curvatureDomain D` on `globalCurvatureIntegral f D '' curvatureDomain D`. -/
theorem integralComplexityGauge_mem_curvatureDomain {f : E → ℝ} {D : Set E} {t : ℝ}
    (ht : t ∈ globalCurvatureIntegral f D '' curvatureDomain D) :
    integralComplexityGauge f D t ∈ curvatureDomain D := by
  rcases ht with ⟨r, hr, rfl⟩
  refine mem_curvatureDomain_of_le (integralComplexityGauge_nonneg f D _) ?_ hr
  rw [integralComplexityGauge_def]
  exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨hr, le_rfl⟩

/-- Any strictly positive element in `globalCurvatureIntegral f D '' curvatureDomain D` witnesses
non-affineness on `curvatureDomain D`. -/
theorem exists_pos_globalCurvatureBound_of_pos_mem_image {f : E → ℝ} {D : Set E}
    {t : ℝ} (ht_pos : 0 < t) (him : t ∈ globalCurvatureIntegral f D '' curvatureDomain D) :
    ∃ t₀ ∈ curvatureDomain D, 0 < globalCurvatureBound f D t₀ := by
  rcases him with ⟨r, hr, hσr⟩; by_contra hnone; push Not at hnone
  have hμ0 : ∀ τ ∈ uIcc 0 r, globalCurvatureBound f D τ / τ = 0 := fun τ hτ ↦ by
    rw [uIcc_of_le hr.1] at hτ
    have heq : globalCurvatureBound f D τ = 0 := le_antisymm
      (hnone τ (mem_curvatureDomain_of_le hτ.1 hτ.2 hr)) (globalCurvatureBound_nonneg f D τ)
    simp [heq]
  have hzero : globalCurvatureIntegral f D r = 0 := by
    rw [globalCurvatureIntegral_def, intervalIntegral.integral_congr hμ0,
      intervalIntegral.integral_zero]
  linarith

/-- Intermediate-value membership for `globalCurvatureIntegral f D '' curvatureDomain D`. -/
theorem globalCurvatureIntegral_mem_Icc_image {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {R : ℝ} (hR : R ∈ curvatureDomain D) {t : ℝ}
    (ht₀ : 0 ≤ t) (htR : t ≤ globalCurvatureIntegral f D R) :
    t ∈ globalCurvatureIntegral f D '' curvatureDomain D := by
  let clamp : ℝ → ℝ := fun τ ↦ min (max τ 0) R
  have hφ_cont : Continuous (fun τ ↦ globalCurvatureBound f D (clamp τ) / clamp τ) :=
    (continuousOn_globalCurvatureBound_div h).comp_continuous
      ((continuous_id.max continuous_const).min continuous_const) fun τ ↦
      mem_curvatureDomain_of_le (le_min (le_max_right _ _) hR.1) (min_le_right _ _) hR
  have hcont_σ : ContinuousOn (globalCurvatureIntegral f D) (Icc 0 R) :=
    ((intervalIntegral.continuous_primitive (μ := volume)
      (fun s t ↦ hφ_cont.intervalIntegrable s t) 0).continuousOn).congr fun r hr ↦ by
      rw [globalCurvatureIntegral_def]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hr.1] at hτ; dsimp only [clamp]
      rw [max_eq_left hτ.1, min_eq_left (hτ.2.trans hr.2)]
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hR.1 hcont_σ (by
    simpa [globalCurvatureIntegral_zero] using ⟨ht₀, htR⟩)
  exact ⟨r, mem_curvatureDomain_of_le hr_icc.1 hr_icc.2 hR, hr_eq⟩

/-- Inversion identity `globalCurvatureIntegral f D (integralComplexityGauge f D t) = t`. -/
theorem globalCurvatureIntegral_integralComplexityGauge {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {t : ℝ}
    (ht : t ∈ globalCurvatureIntegral f D '' curvatureDomain D) :
    globalCurvatureIntegral f D (integralComplexityGauge f D t) = t := by
  rcases ht with ⟨r, hr, rfl⟩
  rcases (globalCurvatureIntegral_nonneg f D hr.1).eq_or_lt with h0 | hpos
  · rw [← h0, integralComplexityGauge_zero, globalCurvatureIntegral_zero]
  · have hmono := strictMonoOn_globalCurvatureIntegral h
      (exists_pos_globalCurvatureBound_of_pos_mem_image hpos ⟨r, hr, rfl⟩)
    have hset : {r' : ℝ | r' ∈ curvatureDomain D ∧
        globalCurvatureIntegral f D r ≤ globalCurvatureIntegral f D r'} =
        curvatureDomain D ∩ Ici r := by
      ext r'; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_Ici]
      exact and_congr_right fun hr' ↦ hmono.le_iff_le hr hr'
    have hbdd : BddBelow (curvatureDomain D ∩ Ici r) := ⟨r, fun _ hx ↦ hx.2⟩
    rw [integralComplexityGauge_def, hset]
    exact congrArg (globalCurvatureIntegral f D)
      (le_antisymm (csInf_le hbdd ⟨hr, le_rfl⟩) (le_csInf ⟨r, ⟨hr, le_rfl⟩⟩ fun _ hx ↦ hx.2))

/-- Uniqueness of `integralComplexityGauge` under non-affineness on `curvatureDomain D`. -/
theorem integralComplexityGauge_eq {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    (hne : ∃ t₀ ∈ curvatureDomain D, 0 < globalCurvatureBound f D t₀) {r t : ℝ}
    (hr : r ∈ curvatureDomain D) (heq : globalCurvatureIntegral f D r = t) :
    integralComplexityGauge f D t = r :=
  (strictMonoOn_globalCurvatureIntegral h hne).injOn
    (integralComplexityGauge_mem_curvatureDomain ⟨r, hr, heq⟩) hr
    ((globalCurvatureIntegral_integralComplexityGauge h ⟨r, hr, heq⟩).trans heq.symm)

/-- Strict positivity of `integralComplexityGauge f D t` for `t > 0` in the image. -/
theorem integralComplexityGauge_pos {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t : ℝ} (ht : 0 < t) (him : t ∈ globalCurvatureIntegral f D '' curvatureDomain D) :
    0 < integralComplexityGauge f D t := by
  refine (integralComplexityGauge_nonneg f D t).lt_of_ne' fun h0 ↦ ?_
  have heq := globalCurvatureIntegral_integralComplexityGauge h him
  rw [h0, globalCurvatureIntegral_zero] at heq; linarith

/-- Equivalence `integralComplexityGauge f D t ≤ r ↔ t ≤ globalCurvatureIntegral f D r`. -/
theorem integralComplexityGauge_le_iff {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t r : ℝ} (him : t ∈ globalCurvatureIntegral f D '' curvatureDomain D)
    (hr : r ∈ curvatureDomain D) :
    integralComplexityGauge f D t ≤ r ↔ t ≤ globalCurvatureIntegral f D r := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmon := globalCurvatureIntegral_monotoneOn h
      (integralComplexityGauge_mem_curvatureDomain him) hr hle
    rwa [globalCurvatureIntegral_integralComplexityGauge h him] at hmon
  · rw [integralComplexityGauge_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨hr, hle⟩

/-- Equivalence `r ≤ integralComplexityGauge f D t ↔ globalCurvatureIntegral f D r ≤ t`. -/
theorem le_integralComplexityGauge_iff {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    (hne : ∃ t₀ ∈ curvatureDomain D, 0 < globalCurvatureBound f D t₀) {t r : ℝ}
    (him : t ∈ globalCurvatureIntegral f D '' curvatureDomain D) (hr : r ∈ curvatureDomain D) :
    r ≤ integralComplexityGauge f D t ↔ globalCurvatureIntegral f D r ≤ t := by
  simpa [globalCurvatureIntegral_integralComplexityGauge h him] using
    ((strictMonoOn_globalCurvatureIntegral h hne).le_iff_le
      hr (integralComplexityGauge_mem_curvatureDomain him)).symm

/-- Strict monotonicity of `integralComplexityGauge f D` on the image of `curvatureDomain D`. -/
theorem strictMonoOn_integralComplexityGauge {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    StrictMonoOn (integralComplexityGauge f D)
      (globalCurvatureIntegral f D '' curvatureDomain D) := by
  intro t₁ ht₁ t₂ ht₂ hlt; rcases ht₂ with ⟨r₂, hr₂, rfl⟩
  have hnn₁ : 0 ≤ t₁ := by
    rcases ht₁ with ⟨r₁, hr₁, rfl⟩; exact globalCurvatureIntegral_nonneg f D hr₁.1
  have hr₂_im : globalCurvatureIntegral f D r₂ ∈ globalCurvatureIntegral f D '' curvatureDomain D :=
    ⟨r₂, hr₂, rfl⟩
  have hmono := (strictMonoOn_globalCurvatureIntegral h
    (exists_pos_globalCurvatureBound_of_pos_mem_image (hnn₁.trans_lt hlt) hr₂_im)).lt_iff_lt
    (integralComplexityGauge_mem_curvatureDomain ht₁)
    (integralComplexityGauge_mem_curvatureDomain hr₂_im)
  rw [globalCurvatureIntegral_integralComplexityGauge h ht₁,
    globalCurvatureIntegral_integralComplexityGauge h hr₂_im] at hmono
  exact hmono.1 hlt

/-- **Square-root scaling of `integralComplexityGauge`** (`lm-HSig`, `eq-HSig`). -/
theorem integralComplexityGauge_smul_le {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {t β : ℝ}
    (ht : t ∈ globalCurvatureIntegral f D '' curvatureDomain D) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    integralComplexityGauge f D (β * t) ≤ Real.sqrt β * integralComplexityGauge f D t := by
  rcases ht with ⟨r₀, hr₀, rfl⟩
  rcases (globalCurvatureIntegral_nonneg f D hr₀.1).eq_or_lt with h0 | _
  · rw [← h0, mul_zero, integralComplexityGauge_zero, mul_zero]
  · have hr_mem := integralComplexityGauge_mem_curvatureDomain (f := f) ⟨r₀, hr₀, rfl⟩
    have hsmul := globalCurvatureIntegral_smul_ge h hr_mem (Real.sqrt_nonneg β)
      (Real.sqrt_le_one.2 hβ₁)
    rw [Real.sq_sqrt hβ₀,
      globalCurvatureIntegral_integralComplexityGauge h ⟨r₀, hr₀, rfl⟩] at hsmul
    rw [integralComplexityGauge_def]
    exact csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩
      ⟨mul_mem_curvatureDomain hr_mem (Real.sqrt_nonneg β) (Real.sqrt_le_one.2 hβ₁), hsmul⟩

/-- Curvature scale bound $\gamma_f(t) = t / s_f(t/2)^2$. -/
def curvatureScaleBound (f : E → ℝ) (t : ℝ) : ℝ := t / complexityGauge f (t / 2) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».curvatureScaleBound`. -/
theorem curvatureScaleBound_def (f : E → ℝ) (t : ℝ) :
    curvatureScaleBound f t = t / complexityGauge f (t / 2) ^ 2 := by
  rfl

/-- Nonnegativity of `curvatureScaleBound f t` for `0 ≤ t`. -/
theorem curvatureScaleBound_nonneg (f : E → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ curvatureScaleBound f t := by
  rw [curvatureScaleBound_def]
  exact div_nonneg ht (sq_nonneg _)

/-- Strict positivity of `curvatureScaleBound f t` for `t > 0`. -/
theorem curvatureScaleBound_pos {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t : ℝ} (ht : 0 < t) : 0 < curvatureScaleBound f t := by
  rw [curvatureScaleBound_def]
  exact div_pos ht (sq_pos_of_pos (complexityGauge_pos h hconv hne (half_pos ht)))

/-- Positivity of `curvatureScaleBound f ε` for `ε > 0` implies non-affineness of `f`
(since affine functions yield `complexityGauge f (ε / 2) = sInf ∅ = 0` and thus
`curvatureScaleBound f ε = 0`). -/
theorem exists_pos_globalCurvatureBound_of_pos_curvatureScaleBound {f : E → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hγ : 0 < curvatureScaleBound f ε) :
    ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀ := by
  rw [curvatureScaleBound_def] at hγ
  have hs_ne : complexityGauge f (ε / 2) ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow two_ne_zero, div_zero] at hγ
    exact lt_irrefl 0 hγ
  rw [complexityGauge_def] at hs_ne
  by_contra hnone
  push Not at hnone
  have hemp : {r : ℝ | 0 ≤ r ∧ ε / 2 ≤ globalCurvatureBound f univ r} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    have hle := hnone r
    have hnn := globalCurvatureBound_nonneg f univ r
    have h0 : globalCurvatureBound f univ r = 0 := le_antisymm hle hnn
    linarith [half_pos hε]
  rw [hemp, Real.sInf_empty] at hs_ne
  exact hs_ne rfl

/-- Integrated curvature scale bound $\hat{\gamma}_f(t) = 2 t / \hat{s}_f(t/2)^2$. -/
def integralCurvatureScaleBound (f : E → ℝ) (D : Set E) (t : ℝ) : ℝ :=
  2 * t / integralComplexityGauge f D (t / 2) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2509.20902».integralCurvatureScaleBound`. -/
theorem integralCurvatureScaleBound_def (f : E → ℝ) (D : Set E) (t : ℝ) :
    integralCurvatureScaleBound f D t = 2 * t / integralComplexityGauge f D (t / 2) ^ 2 := by
  rfl

/-- Nonnegativity of `integralCurvatureScaleBound f D t` for `0 ≤ t`. -/
theorem integralCurvatureScaleBound_nonneg (f : E → ℝ) (D : Set E) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ integralCurvatureScaleBound f D t := by
  rw [integralCurvatureScaleBound_def]
  exact div_nonneg (mul_nonneg zero_le_two ht) (sq_nonneg _)

/-- Strict positivity of `integralCurvatureScaleBound f D t` for `t > 0` in the image. -/
theorem integralCurvatureScaleBound_pos {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t : ℝ} (ht : 0 < t) (him : t / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D) :
    0 < integralCurvatureScaleBound f D t := by
  rw [integralCurvatureScaleBound_def]
  exact div_pos (mul_pos zero_lt_two ht)
    (sq_pos_of_pos (integralComplexityGauge_pos h (half_pos ht) him))

/-- Generic antitonicity helper for curvature scale quotients `c * t / g (t / 2) ^ 2`. -/
theorem scaleBound_antitone_step {g : ℝ → ℝ} {c t₁ t₂ : ℝ} (hc : 0 ≤ c) (ht₁ : 0 < t₁)
    (hle : t₁ ≤ t₂) (hg₁ : 0 < g (t₁ / 2)) (hg₂ : 0 < g (t₂ / 2))
    (hsmul : g (t₁ / 2) ≤ Real.sqrt (t₁ / t₂) * g (t₂ / 2)) :
    c * t₂ / g (t₂ / 2) ^ 2 ≤ c * t₁ / g (t₁ / 2) ^ 2 := by
  have ht₂ : 0 < t₂ := ht₁.trans_le hle
  have hsq : g (t₁ / 2) ^ 2 ≤ (t₁ / t₂) * g (t₂ / 2) ^ 2 :=
    (sq_le_sq' (by linarith [hg₁]) hsmul).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (div_nonneg ht₁.le ht₂.le)])
  rw [div_le_div_iff₀ (sq_pos_of_pos hg₂) (sq_pos_of_pos hg₁)]
  have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg hc ht₂.le)
  have hcancel : c * t₂ * (t₁ / t₂ * g (t₂ / 2) ^ 2) = c * t₁ * g (t₂ / 2) ^ 2 := by
    field_simp [ht₂.ne']
  linarith

/-- **Antitonicity of `integralCurvatureScaleBound`** (`eq-HGNon`). -/
theorem integralCurvatureScaleBound_antitoneOn {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (him : t₂ / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D) :
    integralCurvatureScaleBound f D t₂ ≤ integralCurvatureScaleBound f D t₁ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le hle; obtain ⟨r₂, hr₂, hr₂_eq⟩ := him
  have him₁ := globalCurvatureIntegral_mem_Icc_image h hr₂ (half_pos ht₁).le
    (hr₂_eq.symm ▸ div_le_div_of_nonneg_right hle zero_le_two)
  have hsmul := integralComplexityGauge_smul_le h ⟨r₂, hr₂, hr₂_eq⟩
    (div_nonneg ht₁.le ht₂.le) ((div_le_one ht₂).2 hle)
  rw [show (t₁ / t₂) * (t₂ / 2) = t₁ / 2 by field_simp [ht₂.ne']] at hsmul
  exact scaleBound_antitone_step zero_le_two ht₁ hle
    (integralComplexityGauge_pos h (half_pos ht₁) him₁)
    (integralComplexityGauge_pos h (half_pos ht₂) ⟨r₂, hr₂, hr₂_eq⟩) hsmul

/-- Scaled antitonicity
`integralCurvatureScaleBound f D t ≤ integralCurvatureScaleBound f D (β * t)` for `0 < β ≤ 1`
(`eq-HGNon`). -/
theorem integralCurvatureScaleBound_smul_ge {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {t β : ℝ} (ht : 0 < t) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (him : t / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D) :
    integralCurvatureScaleBound f D t ≤ integralCurvatureScaleBound f D (β * t) :=
  integralCurvatureScaleBound_antitoneOn h (mul_pos hβ₀ ht) (mul_le_of_le_one_left ht.le hβ₁) him

end GaugesAndScales

end Papers.arxiv_2509_20902

end

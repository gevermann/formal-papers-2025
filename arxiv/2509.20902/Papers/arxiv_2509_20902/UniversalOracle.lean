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

public import Papers.arxiv_2509_20902.ClosedBregmanMap
public import Papers.arxiv_2509_20902.ComplexityGauge

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Universal Inexact Quadratic Oracles and Complexity Equivalences

Automatic differentiability of continuous convex functions with finite global curvature bounds,
nonconvex and convex universal quadratic oracle inequalities (`lm-ModS`, `lm-MBig`, `eq-FEUp`,
`eq-FPlus`), scaling and antitonicity of the convex gauge/scale bounds (`lm-GBound`, `eq-GNon`),
and equivalence between direct and inverse universal complexity bounds (`eq-fbound`, `eq-UComp`,
`eq-UComp1`).

## Main declarations

- **Nonconvex quadratic oracle (`lm-ModS`, `eq-ModSUp`)**:
  `Papers.«arxiv-2509.20902».abs_sub_sub_le_integralCurvatureScaleBound`,
  `Papers.«arxiv-2509.20902».abs_bregmanDivergence_le_integralCurvatureScaleBound`.
- **Automatic differentiability and gauge scaling (`lm-GBound`, `eq-GNon`)**:
  `Papers.«arxiv-2509.20902».differentiable_of_convexOn_of_continuous_of_hasGlobalCurvatureDom`,
  `Papers.«arxiv-2509.20902».differentiable_of_convexOn_of_hasGlobalCurvatureDom`,
  `Papers.«arxiv-2509.20902».mul_complexityGauge_le`,
  `Papers.«arxiv-2509.20902».complexityGauge_mul_le_sqrt`,
  `Papers.«arxiv-2509.20902».complexityGauge_mul_bounds`,
  `Papers.«arxiv-2509.20902».curvatureScaleBound_antitone`,
  `Papers.«arxiv-2509.20902».curvatureScaleBound_smul_ge`.
- **Convex universal quadratic oracle (`lm-MBig`, `eq-FEUp`, `eq-FPlus`) & complexity**:
  `Papers.«arxiv-2509.20902».abs_sub_sub_le_curvatureScaleBound`,
  `Papers.«arxiv-2509.20902».apply_le_add_hasFDerivAt_curvatureScaleBound`,
  `Papers.«arxiv-2509.20902».apply_le_add_fderiv_curvatureScaleBound`,
  `Papers.«arxiv-2509.20902».hasGlobalCurvatureDom_add`,
  `Papers.«arxiv-2509.20902».add_le_bregmanMapVal_add_half_of_mem`,
  `Papers.«arxiv-2509.20902».add_le_bregmanMapVal_add_half`,
  `Papers.«arxiv-2509.20902».globalCurvatureDelta_add_scale_le`,
  `Papers.«arxiv-2509.20902».div_complexityGauge_sq_le_iff`.

## Source correspondence

Read against `SelfGMArXiv.tex` (`arXiv:2509.20902v1`):
- Section 3 (`\label{sc-CompGM}`, lines 634–684): `\label{eq-fbound}`, `\label{eq-UComp}`,
  `\label{eq-UComp1}`.
- Section 4 (`\label{sc-NonConv}`, lines 820–837): `\label{lm-ModS}`, `\label{eq-ModSUp}`.
- Section 5 (`\label{sc-UMSimple}`, lines 993–1010, 1051–1087): `\label{lm-GBound}`,
  `\label{eq-GBound}`, `\label{eq-GNon}`, `\label{lm-MBig}`, `\label{eq-FEUp}`, `\label{eq-FPlus}`.

## Formalization notes

- Proof step in `\label{lm-ModS}` (`SelfGMArXiv.tex:829`, `arXiv:2509.20902v1`): invokes
  $\delta_f^+(r) \le \hat{\sigma}(r)$ for nonconvex $f$ on $D$, which relies on
  $\hat{\sigma}(r) \le \hat{\mu}(r)$ (`\label{eq-RelHSM}`, proved only for convex $f$ on
  $\mathbb{E}$). Statement `\label{eq-ModSUp}` holds unconditionally via direct case-splitting
  on $\|y - x\| \ge r$ and $0 < \|y - x\| < r$.
- Minor typo in `SelfGMArXiv.tex:1075`: prints `s_f^2(\epsilon/2)^2` for `s_f^2(\epsilon/2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Optimization Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2509_20902

section ComplexityAndOracles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integral_ge_linear_split {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t r : ℝ} (ht_pos : 0 < t) (htr : t ≤ r) (hr : r ∈ curvatureDomain D) :
    (3 / 2 - t / r) * globalCurvatureBound f D t ≤ globalCurvatureIntegral f D r := by
  have hr_pos : 0 < r := ht_pos.trans_le htr
  have ht_mem := mem_curvatureDomain_of_le ht_pos.le htr hr
  have hint_tr : IntervalIntegrable (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) volume t r :=
    (intervalIntegrable_globalCurvatureBound_div h hr).mono_set (by
      rw [uIcc_of_le hr_pos.le, uIcc_of_le htr]; exact Icc_subset_Icc_left ht_pos.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_globalCurvatureBound_div h ht_mem) hint_tr
  have hlow₁ := globalCurvatureBound_le_two_mul_globalCurvatureIntegral h ht_mem
  have hlow₂ : (1 - t / r) * globalCurvatureBound f D t ≤
      ∫ τ in t..r, globalCurvatureBound f D τ / τ := by
    rw [show (1 - t / r) * globalCurvatureBound f D t =
        (r - t) * (globalCurvatureBound f D t / r) by field_simp [hr_pos.ne'],
      show (r - t) * (globalCurvatureBound f D t / r) =
        ∫ _τ in t..r, (globalCurvatureBound f D t / r) by
        rw [intervalIntegral.integral_const, smul_eq_mul]]
    refine intervalIntegral.integral_mono_on htr intervalIntegrable_const hint_tr fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := ht_pos.trans_le hτ.1
    exact div_le_div₀ (globalCurvatureBound_nonneg f D τ)
      (h.monotoneOn ht_mem (mem_curvatureDomain_of_le hτ_pos.le hτ.2 hr) hτ.1) hτ_pos hτ.2
  rw [globalCurvatureIntegral_def] at hlow₁ ⊢; linarith

/-- **Nonconvex shifted quadratic oracle bound** (`lm-ModS`, `eq-ModSUp`). -/
theorem abs_sub_sub_le_integralCurvatureScaleBound {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (h : HasGlobalCurvatureDom f D)
    (hf' : ∀ z ∈ D, HasFDerivWithinAt f (g z) D z) {ε M : ℝ} (hε : 0 < ε)
    (him : ε / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D)
    (hM : integralCurvatureScaleBound f D ε ≤ M) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    |f y - f x - g x (y - x)| ≤ (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 + ε / 2 := by
  set r : ℝ := integralComplexityGauge f D (ε / 2)
  have hr_pos := integralComplexityGauge_pos h (half_pos hε) him; have hr_ne : r ≠ 0 := hr_pos.ne'
  have hσr := globalCurvatureIntegral_integralComplexityGauge h him
  have hmono : (1 / 2 : ℝ) * integralCurvatureScaleBound f D ε * ‖y - x‖ ^ 2 ≤
      (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hrhs : (1 / 2 : ℝ) * integralCurvatureScaleBound f D ε * ‖y - x‖ ^ 2 + ε / 2 =
      2 * globalCurvatureIntegral f D r / r ^ 2 * ‖y - x‖ ^ 2 + globalCurvatureIntegral f D r := by
    rw [integralCurvatureScaleBound_def, hσr]; ring
  suffices hbase : |f y - f x - g x (y - x)| ≤
      2 * globalCurvatureIntegral f D r / r ^ 2 * ‖y - x‖ ^ 2 + globalCurvatureIntegral f D r by
    linarith
  set t : ℝ := ‖y - x‖
  rcases le_total r t with hrt | htr
  · have h1 := abs_sub_sub_le_two_mul_globalCurvatureIntegral h hf' hx hy; rw [norm_sub_rev] at h1
    have ht_pos : 0 < t := hr_pos.trans_le hrt; have ht_ne : t ≠ 0 := ht_pos.ne'
    have hsmul := globalCurvatureIntegral_smul_ge h (norm_sub_mem_curvatureDomain hy hx)
      (div_pos hr_pos ht_pos).le ((div_le_one ht_pos).2 hrt)
    rw [div_mul_cancel₀ _ ht_ne] at hsmul
    have hmul := mul_le_mul_of_nonneg_left hsmul
      (div_nonneg (sq_nonneg t) (sq_pos_of_pos hr_pos).le)
    rw [show t ^ 2 / r ^ 2 * ((r / t) ^ 2 * globalCurvatureIntegral f D t) =
        globalCurvatureIntegral f D t by field_simp [hr_ne, ht_ne]] at hmul
    rw [show 2 * globalCurvatureIntegral f D r / r ^ 2 * t ^ 2 =
        2 * (t ^ 2 / r ^ 2 * globalCurvatureIntegral f D r) by ring]
    linarith [globalCurvatureIntegral_nonneg f D hr_pos.le]
  · rcases (norm_nonneg (y - x)).eq_or_lt with h0 | ht_pos
    · have hxy : y = x := sub_eq_zero.1 (norm_eq_zero.1 h0.symm); subst hxy
      simpa only [t, sub_self, norm_zero, map_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add] using
        globalCurvatureIntegral_nonneg f D hr_pos.le
    · have h1 := abs_sub_sub_le_globalCurvatureBound h hx hy (hf' x hx)
      have hsplit := integral_ge_linear_split h ht_pos htr
        (integralComplexityGauge_mem_curvatureDomain him)
      set u : ℝ := t / r
      have hpoly : 1 ≤ (2 * u ^ 2 + 1) * (3 / 2 - u) := by
        nlinarith [sq_nonneg u, sq_nonneg (u - 1),
          mul_nonneg (sq_nonneg u) (sub_nonneg.2 ((div_le_one hr_pos).2 htr))]
      have hμ_le : globalCurvatureBound f D t ≤ (2 * u ^ 2 + 1) * globalCurvatureIntegral f D r :=
        (by nlinarith [globalCurvatureBound_nonneg f D t] :
          globalCurvatureBound f D t ≤ (2 * u ^ 2 + 1) * ((3 / 2 - u) *
            globalCurvatureBound f D t)).trans
          (mul_le_mul_of_nonneg_left hsplit (by positivity))
      rw [show (2 * u ^ 2 + 1) * globalCurvatureIntegral f D r =
          2 * globalCurvatureIntegral f D r / r ^ 2 * t ^ 2 + globalCurvatureIntegral f D r by
        dsimp only [u]; field_simp [hr_ne]] at hμ_le
      linarith

/-- Bregman-divergence form of `abs_sub_sub_le_integralCurvatureScaleBound`. -/
theorem abs_bregmanDivergence_le_integralCurvatureScaleBound {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) (hf' : ∀ z ∈ D, DifferentiableAt ℝ f z) {ε M : ℝ}
    (hε : 0 < ε) (him : ε / 2 ∈ globalCurvatureIntegral f D '' curvatureDomain D)
    (hM : integralCurvatureScaleBound f D ε ≤ M) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    |bregmanDivergence f y x| ≤ (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 + ε / 2 := by
  have hstep := abs_sub_sub_le_integralCurvatureScaleBound h
    (fun z hz ↦ (hf' z hz).hasFDerivAt.hasFDerivWithinAt) hε him hM hx hy
  rwa [(hf' x hx).hasFDerivAt.bregmanDivergence_eq y]

private lemma exists_subgradient_of_convexOn_of_continuous {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hcont : Continuous f) (x : E) :
    ∃ g : E →L[ℝ] ℝ, ∀ y : E, f x + g (y - x) ≤ f y := by
  let epi : Set (E × ℝ) := {p : E × ℝ | f p.1 < p.2}
  have hepi_open : IsOpen epi := by
    have heq : epi = (fun p : E × ℝ ↦ p.2 - f p.1) ⁻¹' Ioi 0 := by ext p; simp [epi, sub_pos]
    rw [heq]; exact isOpen_Ioi.preimage (continuous_snd.sub (hcont.comp continuous_fst))
  have hepi_conv : Convex ℝ epi := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab; rw [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
    have hc := hconv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab; simp only [smul_eq_mul] at hc
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hp₂
    · exact hc.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ ha_pos)
        (mul_le_mul_of_nonneg_left (le_of_lt hp₂) hb))
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hepi_conv hepi_open
    (by simp only [epi, Set.mem_ofPred_eq]; exact lt_irrefl (f x) : (x, f x) ∉ epi)
  let φ₁ : E →L[ℝ] ℝ := φ.comp (.inl ℝ E ℝ); set c : ℝ := φ (0, 1); have hc_eq : φ (0, 1) = c := rfl
  have hc_neg : c < 0 := by
    have hsep := hφ (x, f x + 1) (by simp only [epi, Set.mem_ofPred_eq]; linarith)
    rw [show (x, f x + 1) = (x, f x) + (0, 1) by ext <;> simp, map_add, hc_eq] at hsep; linarith
  refine ⟨(-c)⁻¹ • φ₁, fun y ↦ ?_⟩
  have hle : φ (y, f y) ≤ φ (x, f x) := le_of_forall_pos_lt_add fun δ hδ ↦ by
    have hsep := hφ (y, f y + δ / (-c))
      (by simp only [epi, Set.mem_ofPred_eq]; linarith [div_pos hδ (neg_pos.2 hc_neg)])
    rw [show (y, f y + δ / (-c)) = (y, f y) + (δ / (-c)) • ((0 : E), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hc_eq,
      show δ / (-c) * c = -δ by field_simp [hc_neg.ne]] at hsep; linarith
  have hdecomp : ∀ (u : E) (r : ℝ), φ (u, r) = φ₁ u + c * r := fun u r ↦ by
    have hsp := φ.comp_inl_add_comp_inr (u, r)
    have hinr : φ.comp (.inr ℝ E ℝ) r = c * r := by
      change φ (0, r) = c * r
      rw [show ((0 : E), r) = r • ((0 : E), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul,
        hc_eq]; exact mul_comm r c
    dsimp only [φ₁] at hsp; linarith [hsp, hinr]
  rw [hdecomp y (f y), hdecomp x (f x)] at hle
  have hmul := mul_le_mul_of_nonneg_left (by rw [map_sub]; linarith : φ₁ (y - x) ≤ (-c) *
    (f y - f x)) (inv_pos.2 (neg_pos.2 hc_neg)).le
  rw [← mul_assoc, inv_mul_cancel₀ (neg_pos.2 hc_neg).ne', one_mul] at hmul
  rw [show ((-c)⁻¹ • φ₁) (y - x) = (-c)⁻¹ * φ₁ (y - x) by simp]; linarith

/-- Continuous convex `HasGlobalCurvatureDom` functions on `Set.univ` are Fréchet
differentiable. -/
theorem differentiable_of_convexOn_of_continuous_of_hasGlobalCurvatureDom {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hcont : Continuous f) (hdom : HasGlobalCurvatureDom f univ) :
    Differentiable ℝ f := by
  intro x; obtain ⟨g, hsubgrad⟩ := exists_subgradient_of_convexOn_of_continuous hconv hcont x
  have hupper : ∀ y : E, 0 ≤ f y - f x - g (y - x) ∧
      f y - f x - g (y - x) ≤ (1 / 2 : ℝ) * globalCurvatureBound f univ (2 * ‖y - x‖) := fun y ↦ by
    refine ⟨by linarith [hsubgrad y], ?_⟩; let z : E := (2 : ℝ) • x - y
    have hsub_z : f x - g (y - x) ≤ f z := by
      have h := hsubgrad z; rwa [show z - x = -(y - x) by dsimp only [z]; module, map_neg] at h
    have hcurv := abs_convex_comb_sub_le_globalCurvatureBound hdom (mem_univ y) (mem_univ z)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    rw [show (1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • z = x by dsimp only [z]; module,
      show ‖y - z‖ = 2 * ‖y - x‖ by
        rw [show y - z = (2 : ℝ) • (y - x) by dsimp only [z]; module, norm_smul,
          Real.norm_of_nonneg zero_le_two]] at hcurv
    linarith [(abs_le.1 hcurv).2]
  refine ⟨g, hasFDerivAt_iff_tendsto.2 ?_⟩
  have hdiv : Tendsto (fun y : E ↦
      globalCurvatureBound f univ (2 * ‖y - x‖) / (2 * ‖y - x‖)) (𝓝 x) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hdom.tendsto_div_zero ε hε
    refine ⟨δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x with rfl | hne
    · simpa using hε
    · have hpos : 0 < 2 * ‖y - x‖ := mul_pos zero_lt_two (norm_pos_iff.2 (sub_ne_zero.2 hne))
      rw [dist_eq_norm] at hy
      exact hball hpos (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos.le]; linarith)
  have hbound : Tendsto (fun y : E ↦
      ‖y - x‖⁻¹ * ((1 / 2 : ℝ) * globalCurvatureBound f univ (2 * ‖y - x‖))) (𝓝 x) (𝓝 0) :=
    hdiv.congr fun y ↦ by
      rcases eq_or_ne y x with rfl | hne
      · simp
      · field_simp [norm_ne_zero_iff.2 (sub_ne_zero.2 hne)]
  have hlim : Tendsto (fun y : E ↦ dist (‖y - x‖⁻¹ * ‖f y - f x - g (y - x)‖) 0) (𝓝 x) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ dist_nonneg) fun y ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _))
        (norm_nonneg _)), Real.norm_eq_abs, abs_of_nonneg (hupper y).1]
      exact mul_le_mul_of_nonneg_left (hupper y).2 (inv_nonneg.2 (norm_nonneg _))
  exact hlim.congr fun y ↦ by rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg
    (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))]

/-- **Automatic differentiability in finite dimension**. -/
theorem differentiable_of_convexOn_of_hasGlobalCurvatureDom [FiniteDimensional ℝ E] {f : E → ℝ}
    (hconv : ConvexOn ℝ univ f) (hdom : HasGlobalCurvatureDom f univ) : Differentiable ℝ f :=
  differentiable_of_convexOn_of_continuous_of_hasGlobalCurvatureDom hconv
    hconv.locallyLipschitz.continuous hdom

/-- Lower scaling bound `β * complexityGauge f t ≤ complexityGauge f (β * t)` (`lm-GBound`). -/
theorem mul_complexityGauge_le {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t β : ℝ} (ht : 0 ≤ t) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    β * complexityGauge f t ≤ complexityGauge f (β * t) := by
  rw [le_complexityGauge_iff h hconv hne (mul_nonneg hβ₀ ht)
    (mul_nonneg hβ₀ (complexityGauge_nonneg f t))]
  have hsmul := globalCurvatureBound_smul_le_of_convexOn h hconv
    (complexityGauge_nonneg f t) hβ₀ hβ₁
  rwa [globalCurvatureBound_complexityGauge h hconv hne ht] at hsmul

/-- Upper scaling bound `complexityGauge f (β * t) ≤ Real.sqrt β * complexityGauge f t`
(`lm-GBound`). -/
theorem complexityGauge_mul_le_sqrt {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t β : ℝ} (ht : 0 ≤ t) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    complexityGauge f (β * t) ≤ Real.sqrt β * complexityGauge f t := by
  rw [complexityGauge_le_iff h hconv hne (mul_nonneg hβ₀ ht)
    (mul_nonneg (Real.sqrt_nonneg β) (complexityGauge_nonneg f t))]
  obtain ⟨t₀, hμ₀⟩ := hne
  have hsmul := globalCurvatureBound_smul_ge h
    (mem_curvatureDomain_univ_of_pos hμ₀ (complexityGauge_nonneg f t))
    (Real.sqrt_nonneg β) (Real.sqrt_le_one.2 hβ₁)
  rwa [Real.sq_sqrt hβ₀, globalCurvatureBound_complexityGauge h hconv ⟨t₀, hμ₀⟩ ht] at hsmul

/-- Combined scaling bounds `β * s_f(t) ≤ s_f(β * t) ≤ √β * s_f(t)` (`lm-GBound`, `eq-GBound`). -/
theorem complexityGauge_mul_bounds {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t β : ℝ} (ht : 0 ≤ t) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    β * complexityGauge f t ≤ complexityGauge f (β * t) ∧
      complexityGauge f (β * t) ≤ Real.sqrt β * complexityGauge f t :=
  ⟨mul_complexityGauge_le h hconv hne ht hβ₀ hβ₁,
    complexityGauge_mul_le_sqrt h hconv hne ht hβ₀ hβ₁⟩

/-- **Antitonicity of `curvatureScaleBound`** (`eq-GNon`) on `(0, ∞)`. -/
theorem curvatureScaleBound_antitone {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) :
    AntitoneOn (curvatureScaleBound f) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hsmul := complexityGauge_mul_le_sqrt h hconv hne (half_pos ht₂).le
    (div_nonneg (le_of_lt ht₁) (le_of_lt ht₂)) ((div_le_one ht₂).2 hle)
  rw [show (t₁ / t₂) * (t₂ / 2) = t₁ / 2 by field_simp [ht₂.ne']] at hsmul
  simpa [curvatureScaleBound_def] using scaleBound_antitone_step zero_le_one ht₁ hle
    (complexityGauge_pos h hconv hne (half_pos ht₁))
    (complexityGauge_pos h hconv hne (half_pos ht₂)) hsmul

/-- Scaled antitonicity `curvatureScaleBound f t ≤ curvatureScaleBound f (β * t)` (`eq-GNon`). -/
theorem curvatureScaleBound_smul_ge {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {t β : ℝ} (ht : 0 < t) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    curvatureScaleBound f t ≤ curvatureScaleBound f (β * t) :=
  curvatureScaleBound_antitone h hconv hne (mul_pos hβ₀ ht) ht (mul_le_of_le_one_left ht.le hβ₁)

/-- Dimension-free two-sided quadratic oracle bound (`lm-MBig`, `eq-FEUp`), covering both
non-affine and affine convex `f`. -/
theorem abs_sub_sub_le_curvatureScaleBound {f : E → ℝ} {g : E → StrongDual ℝ E}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hf' : ∀ z : E, HasFDerivAt f (g z) z) {ε M : ℝ} (hε : 0 < ε)
    (hM : curvatureScaleBound f ε ≤ M) (x y : E) :
    |f y - f x - g x (y - x)| ≤ (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 + ε / 2 := by
  by_cases hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀
  · set r : ℝ := complexityGauge f (ε / 2)
    have hr_pos := complexityGauge_pos h hconv hne (half_pos hε)
    have hμr := globalCurvatureBound_complexityGauge h hconv hne (half_pos hε).le
    obtain ⟨t₀, hμ₀⟩ := hne
    have hδ := (globalCurvatureDelta_le_globalCurvatureBound h hconv hr_pos.le).trans_eq hμr
    have hL : globalCurvatureScale f univ r ≤ M := by
      rw [← show globalCurvatureScale f univ r = curvatureScaleBound f ε by
        rw [globalCurvatureScale_def, curvatureScaleBound_def, hμr]; ring] at hM; exact hM
    have hbb := abs_sub_sub_le_globalCurvatureDelta_add_scale h
      (fun z _ ↦ (hf' z).hasFDerivWithinAt) (mem_curvatureDomain_univ_of_pos hμ₀ hr_pos.le)
      hr_pos (mem_univ y) (mem_univ x)
    have hmono : (1 / 2 : ℝ) * globalCurvatureScale f univ r * ‖y - x‖ ^ 2 ≤
        (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · push Not at hne
    have h0 : globalCurvatureBound f univ ‖y - x‖ = 0 :=
      le_antisymm (hne ‖y - x‖) (globalCurvatureBound_nonneg f univ _)
    have hbd := abs_sub_sub_le_globalCurvatureBound h (mem_univ x) (mem_univ y)
      (hf' x).hasFDerivWithinAt
    rw [h0] at hbd
    have hM_nn : 0 ≤ M := (curvatureScaleBound_nonneg f hε.le).trans hM
    have hquad : 0 ≤ (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 + ε / 2 := by positivity
    linarith

/-- Dimension-free one-sided quadratic upper bound (`lm-MBig`, `eq-FEUp`). -/
theorem apply_le_add_hasFDerivAt_curvatureScaleBound {f : E → ℝ} {g : E → StrongDual ℝ E}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hf' : ∀ z : E, HasFDerivAt f (g z) z) {ε M : ℝ} (hε : 0 < ε)
    (hM : curvatureScaleBound f ε ≤ M) (x y : E) :
    f y ≤ f x + g x (y - x) + (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 + ε / 2 := by
  linarith [(abs_le.1 (abs_sub_sub_le_curvatureScaleBound h hconv hf' hε hM x y)).2]

/-- Finite-dimensional quadratic upper bound (`lm-MBig`, `eq-FEUp`) via `fderiv ℝ f`. -/
theorem apply_le_add_fderiv_curvatureScaleBound [FiniteDimensional ℝ E] {f : E → ℝ}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    {ε M : ℝ} (hε : 0 < ε) (hM : curvatureScaleBound f ε ≤ M) (x y : E) :
    f y ≤ f x + fderiv ℝ f x (y - x) + (1 / 2 : ℝ) * M * ‖y - x‖ ^ 2 + ε / 2 :=
  apply_le_add_hasFDerivAt_curvatureScaleBound h hconv
    (fun z ↦ (differentiable_of_convexOn_of_hasGlobalCurvatureDom hconv h z).hasFDerivAt)
    hε hM x y

/-- Closure of `HasGlobalCurvatureDom` under pointwise addition. -/
theorem hasGlobalCurvatureDom_add {f₁ f₂ : E → ℝ} {D : Set E} (h₁ : HasGlobalCurvatureDom f₁ D)
    (h₂ : HasGlobalCurvatureDom f₂ D) : HasGlobalCurvatureDom (f₁ + f₂) D := by
  refine ⟨h₁.convex, h₁.nonempty, fun t ht ↦ ?_, ?_⟩
  · refine ⟨globalCurvatureBound f₁ D t + globalCurvatureBound f₂ D t, fun d hd ↦ ?_⟩
    rcases hd with ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
    have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
    rw [show α * (f₁ + f₂) x + (1 - α) * (f₁ + f₂) y - (f₁ + f₂) (α • x + (1 - α) • y) =
        (α * f₁ x + (1 - α) * f₁ y - f₁ (α • x + (1 - α) • y)) +
          (α * f₂ x + (1 - α) * f₂ y - f₂ (α • x + (1 - α) • y)) by simp; ring]
    calc |(_ + _)| / (α * (1 - α))
        ≤ (|α * f₁ x + (1 - α) * f₁ y - f₁ (α • x + (1 - α) • y)| +
            |α * f₂ x + (1 - α) * f₂ y - f₂ (α • x + (1 - α) • y)|) / (α * (1 - α)) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hprod.le
      _ = |α * f₁ x + (1 - α) * f₁ y - f₁ (α • x + (1 - α) • y)| / (α * (1 - α)) +
            |α * f₂ x + (1 - α) * f₂ y - f₂ (α • x + (1 - α) • y)| / (α * (1 - α)) := by ring
      _ ≤ globalCurvatureBound f₁ D t + globalCurvatureBound f₂ D t :=
          add_le_add (le_globalCurvatureBound (h₁.bddAbove ht) hx hy hα hxy)
            (le_globalCurvatureBound (h₂.bddAbove ht) hx hy hα hxy)
  · have hsum := h₁.tendsto_div_zero.add h₂.tendsto_div_zero; rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (eventually_nhdsWithin_of_forall fun τ hτ ↦
        div_nonneg (globalCurvatureBound_nonneg _ D τ) (le_of_lt hτ))
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
    simpa [add_div] using div_le_div_of_nonneg_right
      (globalCurvatureBound_add_le (h₁.bddAbove_univ τ) (h₂.bddAbove_univ τ)) hτ.le

/-- Bregman-mapping damped relaxation inequality (`lm-MBig`, `eq-FPlus`) for any feasible point
`T = bregmanMap Q f d Ψ M x ∈ Q` when `x ∈ Q`, `d` is `1`-strongly convex and differentiable at
`x`, and `curvatureScaleBound f ε ≤ M`:
`f (bregmanMap Q f d Ψ M x) + Ψ (bregmanMap Q f d Ψ M x) ≤ bregmanMapVal Q f d Ψ M x + ε / 2`. -/
theorem add_le_bregmanMapVal_add_half_of_mem {Q : Set E} {f d Ψ : E → ℝ}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (hd_sc : StrongConvexOn Q 1 d) {x : E} (hd_diff_x : DifferentiableAt ℝ d x) {ε M : ℝ}
    (hε : 0 < ε) (hM_nn : 0 ≤ M) (hM : curvatureScaleBound f ε ≤ M) (hx : x ∈ Q)
    (hT : bregmanMap Q f d Ψ M x ∈ Q) :
    f (bregmanMap Q f d Ψ M x) + Ψ (bregmanMap Q f d Ψ M x) ≤
      bregmanMapVal Q f d Ψ M x + ε / 2 := by
  set xPlus := bregmanMap Q f d Ψ M x
  have hf_up := apply_le_add_hasFDerivAt_curvatureScaleBound h hconv
    (fun z ↦ (hf_diff z).hasFDerivAt) hε hM x xPlus
  have hd_lb := bregmanDivergence_ge_half_mul_norm_sq hd_sc hT hx hd_diff_x
  have hM_lb : (1 / 2 : ℝ) * M * ‖xPlus - x‖ ^ 2 ≤ M * bregmanDivergence d xPlus x := by
    nlinarith [mul_le_mul_of_nonneg_left hd_lb hM_nn]
  rw [bregmanMapVal_def, bregmanMapObj_def]
  linarith

/-- Finite-dimensional Bregman-mapping damped relaxation inequality (`lm-MBig`, `eq-FPlus`):
for any closed convex `Q`, `1`-strongly convex `d` differentiable on `Q`, convex LSC `Ψ` on `Q`,
`x ∈ Q`, `0 < ε`, and `0 < M` with `curvatureScaleBound f ε ≤ M`,
`f (bregmanMap Q f d Ψ M x) + Ψ (bregmanMap Q f d Ψ M x) ≤ bregmanMapVal Q f d Ψ M x + ε / 2`. -/
theorem add_le_bregmanMapVal_add_half [FiniteDimensional ℝ E] {Q : Set E} {f d Ψ : E → ℝ}
    (hQ_closed : IsClosed Q) (hQ_ne : Q.Nonempty) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ y ∈ Q, DifferentiableAt ℝ d y) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hΨ_lsc : LowerSemicontinuousOn Ψ Q) (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) {ε M : ℝ} (hε : 0 < ε) (hM_pos : 0 < M)
    (hM : curvatureScaleBound f ε ≤ M) {x : E} (hx : x ∈ Q) :
    f (bregmanMap Q f d Ψ M x) + Ψ (bregmanMap Q f d Ψ M x) ≤
      bregmanMapVal Q f d Ψ M x + ε / 2 :=
  add_le_bregmanMapVal_add_half_of_mem h hconv
    (differentiable_of_convexOn_of_hasGlobalCurvatureDom hconv h) hd_sc (hd_diff x hx) hε hM_pos.le
    hM hx (bregmanMap_mem hQ_closed hQ_ne hd_sc zero_lt_one hd_diff hΨ_conv hΨ_lsc hM_pos x)

/-- Rate-bound reduction (`eq-fbound`). -/
theorem globalCurvatureDelta_add_scale_le {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (r₀ : ℝ) :
    globalCurvatureDelta f univ r + 1 / (2 * k) * globalCurvatureScale f univ r * r₀ ^ 2 ≤
      globalCurvatureBound f univ r + 1 / k * globalCurvatureBound f univ r * (r₀ / r) ^ 2 := by
  have hδ := globalCurvatureDelta_le_globalCurvatureBound h hconv hr.le
  rw [show 1 / (2 * k) * globalCurvatureScale f univ r * r₀ ^ 2 =
      1 / k * globalCurvatureBound f univ r * (r₀ / r) ^ 2 by
    rw [globalCurvatureScale_def]; field_simp [hr.ne', hk.ne']]
  linarith

/-- Equivalence between inverse and direct universal complexity bounds
(`eq-UComp` ↔ `eq-UComp1`). -/
theorem div_complexityGauge_sq_le_iff {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀)
    {k ε r₀ : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) :
    r₀ ^ 2 / complexityGauge f (ε / 2) ^ 2 ≤ k ↔
      2 * globalCurvatureBound f univ (r₀ / Real.sqrt k) ≤ ε := by
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hs_pos := complexityGauge_pos h hconv hne (half_pos hε)
  have h1 : r₀ ^ 2 / complexityGauge f (ε / 2) ^ 2 ≤ k ↔
      (r₀ / Real.sqrt k) ^ 2 ≤ complexityGauge f (ε / 2) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hs_pos), div_pow, Real.sq_sqrt hk_pos.le, div_le_iff₀ hk_pos]
    exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  have h2 := sq_le_sq₀ (div_nonneg hr₀ (Real.sqrt_pos.2 hk_pos).le) hs_pos.le
  have h3 : r₀ / Real.sqrt k ≤ complexityGauge f (ε / 2) ↔
      2 * globalCurvatureBound f univ (r₀ / Real.sqrt k) ≤ ε := by
    rw [le_complexityGauge_iff h hconv hne (half_pos hε).le
      (div_nonneg hr₀ (Real.sqrt_pos.2 hk_pos).le)]
    exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  exact h1.trans (h2.trans h3)

end ComplexityAndOracles

end Papers.arxiv_2509_20902

end

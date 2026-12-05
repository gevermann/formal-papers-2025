module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose, "Rough
   isometry between Gromov hyperbolic spaces and unbounded uniformization", arXiv:2510.11114,
   https://arxiv.org/abs/2510.11114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import Papers.arxiv_2510_11114.ConformalDeformation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Upper Half-Plane Busemann Functions, Hyperbolic Circles, and Metric Rescaling

This module formalizes the upper half-plane computations and metric rescaling from Section 5
(`\label{allu_jose_004_026}`, lines 829–840) of Vasudevarao Allu and Alan P Jose, *Rough isometry
between Gromov hyperbolic spaces and unbounded uniformization* (`arXiv:2510.11114v1`):

- **Busemann function, density, and rough starlikeness at $\infty$ (`upperHalfPlaneInfty`,
  `busemannFn_upperHalfPlaneInfty`, `busemannDensity_upperHalfPlaneInfty`,
  `isRoughlyStarlike_upperHalfPlaneInfty`)**: exact formulas $b_{\infty, i}(z) =
  -\log(\mathrm{Im}(z))$ and $\rho_\epsilon(z) = (\mathrm{Im}(z))^\epsilon$, and $0$-rough
  starlikeness of `UpperHalfPlane` with respect to $\infty$.
- **Hyperbolic circle circumference (`upperHalfPlaneCircleLength`,
  `integral_sinh_div_cosh_sub_sinh_cos_eq_upperHalfPlaneCircleLength`)**: exact length
  $l_h(C_r) = \pi (e^r - e^{-r})$ of a hyperbolic circle of radius $r > 0$.
- **Rescaled upper half-plane (`RescaledUpperHalfPlane`,
  `RescaledUpperHalfPlane.busemannFn_infty`, `RescaledUpperHalfPlane.busemannDensity_infty`,
  `RescaledUpperHalfPlane.conformalDist_busemannDensity_eq`,
  `RescaledUpperHalfPlane.isUniformMetricSpace_conformalDeformation_iff`)**: for $c > 0$ with
  rescaled hyperbolic metric $d_c = c^{-1} d_{\mathbb{H}}$, the genuine Busemann function and
  density at $\infty$ satisfy $b_{\infty}(z) = -c^{-1}\log(\mathrm{Im}(z))$ and
  $\rho_{c, \epsilon}(z) = (\mathrm{Im}(z))^{\epsilon / c}$, so the genuine Busemann conformal
  metric is homothetic to that of `UpperHalfPlane` at parameter $\epsilon / c$ ($d_{c, \epsilon} =
  c^{-1} d_{\mathbb{H}, \epsilon / c}$) and preserves $A$-uniformity, together with formal
  counterexamples (`RescaledUpperHalfPlane.not_isRoughSimilarity_toUpperHalfPlane_inv`,
  `RescaledUpperHalfPlane.conformalDist_busemannDensity_ne_upperHalfPlane`) for the scaling slips
  in lines 832–834 of `arXiv:2510.11114v1`.

## Main declarations

- `Papers.arxiv_2510_11114.upperHalfPlaneInfty`,
  `Papers.arxiv_2510_11114.isRoughlyStarlike_upperHalfPlaneInfty`: boundary point
  $\infty \in \partial_\infty \mathbb{H}$ represented by $u_n = (n + 1) i$ and $0$-rough
  starlikeness of $\mathbb{H}$ with respect to $\infty$.
- `Papers.arxiv_2510_11114.busemannFn_upperHalfPlaneInfty`,
  `Papers.arxiv_2510_11114.busemannDensity_upperHalfPlaneInfty`: exact Busemann function and
  density at $\infty \in \partial_\infty \mathbb{H}$.
- `Papers.arxiv_2510_11114.upperHalfPlaneCircleLength`,
  `Papers.arxiv_2510_11114.integral_sinh_div_cosh_sub_sinh_cos_eq_upperHalfPlaneCircleLength`:
  hyperbolic circumference $l_h(C_r) = \pi (e^r - e^{-r})$.
- `Papers.arxiv_2510_11114.RescaledUpperHalfPlane`,
  `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.infty`,
  `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.busemannFn_infty`,
  `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.busemannDensity_infty`,
  `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.conformalDist_busemannDensity_eq`,
  `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.isUniformMetricSpace_conformalDeformation_iff`,
  `Papers.arxiv_2510_11114.RescaledUpperHalfPlane.not_isRoughSimilarity_toUpperHalfPlane_inv`,
  `RescaledUpperHalfPlane.conformalDist_busemannDensity_ne_upperHalfPlane`:
  genuine Busemann density, conformal homothety, uniformity equivalence, and erratum
  counterexamples for rescaled hyperbolic half-planes.

## Source correspondence

Read against the compiled TeX source in `arXiv:2510.11114v1`:

- Section 5, lines 829–835: `upperHalfPlaneInfty`, `busemannFn_upperHalfPlaneInfty`,
  `busemannDensity_upperHalfPlaneInfty`, `isRoughlyStarlike_upperHalfPlaneInfty`,
  `RescaledUpperHalfPlane`, `RescaledUpperHalfPlane.busemannFn_infty`,
  `RescaledUpperHalfPlane.busemannDensity_infty`,
  `RescaledUpperHalfPlane.conformalDist_busemannDensity_eq`,
  `RescaledUpperHalfPlane.isUniformMetricSpace_conformalDeformation_iff`.
- Section 5, line 839: `upperHalfPlaneCircleLength`,
  `integral_sinh_div_cosh_sub_sinh_cos_eq_upperHalfPlaneCircleLength`.

## Formalization Notes

- **Section 5, lines 832–834 (`arXiv:2510.11114v1`)**: For $X = (\mathbb{H}, d_h)$ and
  $Y = (\mathbb{H}, d_Y)$ with $d_Y = (\epsilon_0 / \epsilon) d_h$ ($\epsilon \ne \epsilon_0$),
  line 833 states that $\mathrm{id} : Y \to X$ is an $(\epsilon_0 / \epsilon, 0)$-rough similarity
  and line 834 writes $Y_\epsilon = X_{\epsilon_0}$. Because $d_h(x, y) = (\epsilon / \epsilon_0)
  d_Y(x, y)$, $\mathrm{id} : Y \to X$ is instead an $(\epsilon / \epsilon_0, 0)$-rough similarity
  (`RescaledUpperHalfPlane.isRoughSimilarity_toUpperHalfPlane`) and is not an
  $(\epsilon_0 / \epsilon, \tau)$-rough similarity for any $\tau \in \mathbb{R}$
  (`RescaledUpperHalfPlane.not_isRoughSimilarity_toUpperHalfPlane_inv`), while $\mathrm{id} :
  X \to Y$ is an $(\epsilon_0 / \epsilon, 0)$-rough similarity
  (`RescaledUpperHalfPlane.isRoughSimilarity_ofUpperHalfPlane`). Moreover, the genuine Busemann
  function on $Y$ scales by $\epsilon_0 / \epsilon$, so $\rho_{Y, \epsilon}(z) = y^{\epsilon_0}$
  (`RescaledUpperHalfPlane.busemannDensity_infty`), while $ds_Y = (\epsilon_0 / \epsilon) ds_h$
  yields $d_{Y_\epsilon} = (\epsilon_0 / \epsilon) d_{X_{\epsilon_0}} \ne d_{X_{\epsilon_0}}$
  (`RescaledUpperHalfPlane.conformalDist_busemannDensity_eq`,
  `RescaledUpperHalfPlane.conformalDist_busemannDensity_ne_upperHalfPlane`), a metric homothety
  that preserves $A$-uniformity
  (`RescaledUpperHalfPlane.isUniformMetricSpace_conformalDeformation_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

instance instIsGromovHyperbolicUpperHalfPlane :
    Metric.IsGromovHyperbolic UpperHalfPlane :=
  ⟨⟨Real.log 8, Metric.isDeltaHyperbolic_upperHalfPlane.1,
    Metric.isDeltaHyperbolic_upperHalfPlane.2⟩⟩

/-! ### Hyperbolic Distance Identities, Geodesics, and Busemann Function at $\infty$ -/

lemma cosh_dist_upperHalfPlane (z w : UpperHalfPlane) :
    Real.cosh (dist z w) =
      ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) := by
  have hsq : dist (z : ℂ) w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  rw [UpperHalfPlane.dist_eq, Real.cosh_two_mul, Real.cosh_sq', Real.sinh_arsinh, div_pow,
    mul_pow, Real.sq_sqrt (by positivity), hsq]
  field_simp [z.im_ne_zero, w.im_ne_zero]; ring

lemma arsinh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arsinh u ≤ u := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
  have hmono : Monotone (fun x : ℝ ↦ Real.sinh x - x) :=
    monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) fun x ↦ by
      rw [show (fun x : ℝ ↦ Real.sinh x - x) = Real.sinh - id from rfl,
        deriv_sub Real.differentiable_sinh.differentiableAt differentiableAt_id,
        Real.deriv_sinh, deriv_id]
      linarith [Real.one_le_cosh x]
  have h0 := hmono hu
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

/-- Unit-speed hyperbolic geodesic parameterization of the upper unit semicircle in
`UpperHalfPlane` passing through `i` at `s = 0`. -/
noncomputable def unitSemicircleParam (s : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk
    ⟨(Real.exp (2 * s) - 1) / (Real.exp (2 * s) + 1), 2 * Real.exp s / (Real.exp (2 * s) + 1)⟩
    (by positivity)

lemma unitSemicircleParam_zero : unitSemicircleParam 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im <;> simp [unitSemicircleParam]; norm_num

lemma unitSemicircleParam_on_circle (s : ℝ) :
    (unitSemicircleParam s).re ^ 2 + (unitSemicircleParam s).im ^ 2 = 1 := by
  change ((Real.exp (2 * s) - 1) / (Real.exp (2 * s) + 1)) ^ 2 +
    (2 * Real.exp s / (Real.exp (2 * s) + 1)) ^ 2 = 1
  have hd : Real.exp (2 * s) + 1 ≠ 0 := by positivity
  have he : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [two_mul, Real.exp_add, sq]
  field_simp [hd]; rw [he]; ring

lemma isometry_unitSemicircleParam : Isometry unitSemicircleParam := by
  refine Isometry.of_dist_eq fun s₁ s₂ ↦ ?_
  rw [Real.dist_eq]
  have h1 := unitSemicircleParam_on_circle s₁
  have h2 := unitSemicircleParam_on_circle s₂
  have hcosh : Real.cosh (dist (unitSemicircleParam s₁) (unitSemicircleParam s₂)) =
      Real.cosh |s₁ - s₂| := by
    rw [cosh_dist_upperHalfPlane,
      show ((unitSemicircleParam s₁).re - (unitSemicircleParam s₂).re) ^ 2 +
        (unitSemicircleParam s₁).im ^ 2 + (unitSemicircleParam s₂).im ^ 2 =
        2 - 2 * (unitSemicircleParam s₁).re * (unitSemicircleParam s₂).re by linarith,
      Real.cosh_abs, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub]
    change (2 - 2 * ((Real.exp (2 * s₁) - 1) / (Real.exp (2 * s₁) + 1)) *
        ((Real.exp (2 * s₂) - 1) / (Real.exp (2 * s₂) + 1))) /
      (2 * (2 * Real.exp s₁ / (Real.exp (2 * s₁) + 1)) *
        (2 * Real.exp s₂ / (Real.exp (2 * s₂) + 1))) =
      (Real.exp s₁ / Real.exp s₂ + Real.exp s₂ / Real.exp s₁) / 2
    field_simp [(by positivity : Real.exp (2 * s₁) + 1 ≠ 0),
      (by positivity : Real.exp (2 * s₂) + 1 ≠ 0), Real.exp_ne_zero s₁, Real.exp_ne_zero s₂]
    rw [show Real.exp (2 * s₁) = Real.exp s₁ ^ 2 by rw [two_mul, Real.exp_add, sq],
      show Real.exp (2 * s₂) = Real.exp s₂ ^ 2 by rw [two_mul, Real.exp_add, sq]]; ring
  have habs := le_antisymm (Real.cosh_le_cosh.mp hcosh.le) (Real.cosh_le_cosh.mp hcosh.ge)
  rwa [abs_of_nonneg dist_nonneg, abs_abs] at habs

private lemma exists_unitSemicircleParam_eq {u : UpperHalfPlane}
    (hu : u.re ^ 2 + u.im ^ 2 = 1) : ∃ s : ℝ, unitSemicircleParam s = u := by
  have hy := u.im_pos
  have h1p : 0 < 1 + u.re := by nlinarith
  have h1m : 0 < 1 - u.re := by nlinarith
  refine ⟨Real.log ((1 + u.re) / (1 - u.re)) / 2, ?_⟩
  have he2 : Real.exp (2 * (Real.log ((1 + u.re) / (1 - u.re)) / 2)) =
      (1 + u.re) / (1 - u.re) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (div_pos h1p h1m)]
  have he1 : Real.exp (Real.log ((1 + u.re) / (1 - u.re)) / 2) =
      Real.sqrt ((1 + u.re) / (1 - u.re)) := by
    rw [Real.exp_half, Real.exp_log (div_pos h1p h1m)]
  apply UpperHalfPlane.ext_re_im
  · change (Real.exp (2 * (Real.log ((1 + u.re) / (1 - u.re)) / 2)) - 1) /
      (Real.exp (2 * (Real.log ((1 + u.re) / (1 - u.re)) / 2)) + 1) = u.re
    rw [he2]; field_simp [h1m.ne']; ring
  · change 2 * Real.exp (Real.log ((1 + u.re) / (1 - u.re)) / 2) /
      (Real.exp (2 * (Real.log ((1 + u.re) / (1 - u.re)) / 2)) + 1) = u.im
    rw [he2, he1]
    have hsq : (2 * Real.sqrt ((1 + u.re) / (1 - u.re)) / ((1 + u.re) / (1 - u.re) + 1)) ^ 2 =
        u.im ^ 2 := by
      have hs := Real.sq_sqrt (div_nonneg h1p.le h1m.le)
      field_simp [h1m.ne']; rw [hs]; field_simp [h1m.ne']; nlinarith
    nlinarith [show 0 < 2 * Real.sqrt ((1 + u.re) / (1 - u.re)) /
      ((1 + u.re) / (1 - u.re) + 1) by positivity]

private lemma exists_geodesic_upperHalfPlane (z w : UpperHalfPlane) :
    ∃ (f : ℝ → UpperHalfPlane) (s₀ s₁ : ℝ), Isometry f ∧ f s₀ = z ∧ f s₁ = w := by
  by_cases hre : z.re = w.re
  · refine ⟨fun s ↦ UpperHalfPlane.mk ⟨z.re, Real.exp s⟩ (Real.exp_pos s),
      Real.log z.im, Real.log w.im, UpperHalfPlane.isometry_vertical_line z.re, ?_, ?_⟩
    · apply UpperHalfPlane.ext_re_im <;> simp [Real.exp_log z.im_pos]
    · apply UpperHalfPlane.ext_re_im <;> simp [hre, Real.exp_log w.im_pos]
  · have hsub_ne : z.re - w.re ≠ 0 := sub_ne_zero.mpr hre
    have hpos_r2 : ∀ a : ℝ, 0 < (z.re - a) ^ 2 + z.im ^ 2 := fun a ↦
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
    obtain ⟨a, ha⟩ : ∃ a : ℝ, 2 * (z.re - w.re) * a =
        (z.re ^ 2 + z.im ^ 2) - (w.re ^ 2 + w.im ^ 2) :=
      ⟨((z.re ^ 2 + z.im ^ 2) - (w.re ^ 2 + w.im ^ 2)) / (2 * (z.re - w.re)),
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hsub_ne)⟩
    obtain ⟨r, hr_pos, hr_sq_z⟩ : ∃ r : ℝ, 0 < r ∧ (z.re - a) ^ 2 + z.im ^ 2 = r ^ 2 :=
      ⟨Real.sqrt ((z.re - a) ^ 2 + z.im ^ 2), Real.sqrt_pos.mpr (hpos_r2 a),
        (Real.sq_sqrt (hpos_r2 a).le).symm⟩
    have hr_sq_w : (w.re - a) ^ 2 + w.im ^ 2 = r ^ 2 := by
      have hd : ((w.re - a) ^ 2 + w.im ^ 2) - ((z.re - a) ^ 2 + z.im ^ 2) =
          2 * (z.re - w.re) * a - ((z.re ^ 2 + z.im ^ 2) - (w.re ^ 2 + w.im ^ 2)) := by ring
      linarith
    have huz : ((UpperHalfPlane.mk ⟨(z.re - a) / r, z.im / r⟩
        (div_pos z.im_pos hr_pos)).re) ^ 2 +
        ((UpperHalfPlane.mk ⟨(z.re - a) / r, z.im / r⟩
        (div_pos z.im_pos hr_pos)).im) ^ 2 = 1 := by
      change ((z.re - a) / r) ^ 2 + (z.im / r) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, hr_sq_z, div_self (pow_ne_zero 2 hr_pos.ne')]
    have huw : ((UpperHalfPlane.mk ⟨(w.re - a) / r, w.im / r⟩
        (div_pos w.im_pos hr_pos)).re) ^ 2 +
        ((UpperHalfPlane.mk ⟨(w.re - a) / r, w.im / r⟩
        (div_pos w.im_pos hr_pos)).im) ^ 2 = 1 := by
      change ((w.re - a) / r) ^ 2 + (w.im / r) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, hr_sq_w, div_self (pow_ne_zero 2 hr_pos.ne')]
    obtain ⟨s₀, hs₀⟩ := exists_unitSemicircleParam_eq huz
    obtain ⟨s₁, hs₁⟩ := exists_unitSemicircleParam_eq huw
    let rPos : {x : ℝ // 0 < x} := ⟨r, hr_pos⟩
    have hf : Isometry (fun s : ℝ ↦ a +ᵥ (rPos • unitSemicircleParam s)) :=
      (UpperHalfPlane.isometry_real_vadd a).comp
        ((UpperHalfPlane.isometry_pos_mul rPos).comp isometry_unitSemicircleParam)
    refine ⟨fun s : ℝ ↦ a +ᵥ (rPos • unitSemicircleParam s), s₀, s₁, hf, ?_, ?_⟩
    · dsimp only [rPos]; rw [hs₀]; apply UpperHalfPlane.ext_re_im
      · simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re, UpperHalfPlane.mk_re]
        rw [mul_div_cancel₀ _ hr_pos.ne']; ring
      · simp only [UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im, UpperHalfPlane.mk_im]
        rw [mul_div_cancel₀ _ hr_pos.ne']
    · dsimp only [rPos]; rw [hs₁]; apply UpperHalfPlane.ext_re_im
      · simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re, UpperHalfPlane.mk_re]
        rw [mul_div_cancel₀ _ hr_pos.ne']; ring
      · simp only [UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im, UpperHalfPlane.mk_im]
        rw [mul_div_cancel₀ _ hr_pos.ne']

/-- The upper half-plane equipped with the hyperbolic metric is a geodesic space. -/
theorem isGeodesicSpace_upperHalfPlane : TauCeti.IsGeodesicSpace UpperHalfPlane := by
  refine ⟨fun z w ↦ ?_⟩
  obtain ⟨f, s₀, s₁, hf, hs₀, hs₁⟩ := exists_geodesic_upperHalfPlane z w
  refine ⟨fun t ↦ f ((1 - t) * s₀ + t * s₁), ⟨by simp [hs₀], by simp [hs₁], fun t₁ _ t₂ _ ↦ ?_⟩⟩
  rw [hf.dist_eq, ← hs₀, ← hs₁, hf.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm s₀ s₁,
    show (1 - t₁) * s₀ + t₁ * s₁ - ((1 - t₂) * s₀ + t₂ * s₁) = (t₁ - t₂) * (s₁ - s₀) by ring,
    abs_mul]

noncomputable instance instIsGeodesicSpaceUpperHalfPlane :
    TauCeti.IsGeodesicSpace UpperHalfPlane :=
  isGeodesicSpace_upperHalfPlane

/-- The upper half-plane equipped with the hyperbolic metric is a length space. -/
theorem isLengthSpace_upperHalfPlane : TauCeti.IsLengthSpace UpperHalfPlane :=
  inferInstance

/-- Vertical upward sequence $u_n = (n + 1) i \in \mathbb{H}$ representing the boundary point
$\infty \in \partial_\infty \mathbb{H}$. -/
noncomputable def upperHalfPlaneInftySeq (n : ℕ) : UpperHalfPlane :=
  UpperHalfPlane.mk ⟨0, (n : ℝ) + 1⟩ (by positivity)

lemma upperHalfPlaneInftySeq_def (n : ℕ) :
    upperHalfPlaneInftySeq n = UpperHalfPlane.mk ⟨0, (n : ℝ) + 1⟩ (by positivity) := rfl

@[simp, grind =] lemma upperHalfPlaneInftySeq_re (n : ℕ) :
    (upperHalfPlaneInftySeq n).re = 0 := rfl

@[simp, grind =] lemma upperHalfPlaneInftySeq_im (n : ℕ) :
    (upperHalfPlaneInftySeq n).im = (n : ℝ) + 1 := rfl

private lemma dist_I_upperHalfPlaneInftySeq (n : ℕ) :
    dist UpperHalfPlane.I (upperHalfPlaneInftySeq n) = Real.log ((n : ℝ) + 1) := by
  rw [UpperHalfPlane.dist_of_re_eq (z := UpperHalfPlane.I) (w := upperHalfPlaneInftySeq n) rfl,
    UpperHalfPlane.I_im, upperHalfPlaneInftySeq_im, Real.log_one, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))]

/-- The vertical sequence $u_n = (n + 1) i$ is a Gromov sequence in `UpperHalfPlane` based at
`UpperHalfPlane.I`. -/
theorem isGromovSeq_upperHalfPlaneInftySeq :
    Metric.IsGromovSeq UpperHalfPlane.I upperHalfPlaneInftySeq := by
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp M)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hgp : Metric.gromovProduct UpperHalfPlane.I
      (upperHalfPlaneInftySeq m) (upperHalfPlaneInftySeq n) =
      Real.log ((min m n : ℕ) + 1 : ℝ) := by
    rw [Metric.gromovProduct_eq, dist_I_upperHalfPlaneInftySeq, dist_I_upperHalfPlaneInftySeq,
      UpperHalfPlane.dist_of_re_eq (z := upperHalfPlaneInftySeq m)
        (w := upperHalfPlaneInftySeq n) rfl,
      upperHalfPlaneInftySeq_im, upperHalfPlaneInftySeq_im, Real.dist_eq]
    rcases le_total m n with hmn | hmn
    · have hle : Real.log ((m : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      rw [Nat.min_eq_left hmn, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; ring
    · have hle : Real.log ((n : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      rw [Nat.min_eq_right hmn, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  rw [hgp]
  have hmin_ge : (N : ℝ) ≤ (min m n : ℕ) := Nat.cast_le.mpr (le_min hm hn)
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)

/-- The boundary point $\infty \in \partial_\infty \mathbb{H}$ based at `UpperHalfPlane.I`,
represented by the vertical sequence $u_n = (n + 1) i$. -/
noncomputable def upperHalfPlaneInfty : Metric.GromovBoundary UpperHalfPlane.I :=
  Metric.GromovBoundary.mk upperHalfPlaneInftySeq isGromovSeq_upperHalfPlaneInftySeq

lemma upperHalfPlaneInfty_def :
    upperHalfPlaneInfty =
      Metric.GromovBoundary.mk upperHalfPlaneInftySeq isGromovSeq_upperHalfPlaneInftySeq := rfl

private lemma tendsto_gromovProduct_upperHalfPlaneInfty_rep (z : UpperHalfPlane)
    {v : ℕ → UpperHalfPlane}
    (hv : Metric.GromovSeqEquiv UpperHalfPlane.I upperHalfPlaneInftySeq v) :
    Tendsto (fun n ↦ Metric.gromovProduct UpperHalfPlane.I z (v n)) atTop
      (𝓝 ((dist UpperHalfPlane.I z + Real.log z.im) / 2)) ∧
    Tendsto (fun n ↦ Metric.gromovProduct z UpperHalfPlane.I (v n)) atTop
      (𝓝 ((dist UpperHalfPlane.I z - Real.log z.im) / 2)) := by
  let R2 : ℕ → ℝ := fun n ↦ (v n).re ^ 2 + (v n).im ^ 2
  have hgp_tendsto : Tendsto
      (fun n ↦ Metric.gromovProduct UpperHalfPlane.I (upperHalfPlaneInftySeq n) (v n))
      atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦
      Filter.eventually_atTop.mpr (let ⟨N, hN⟩ := hv M; ⟨N, fun n hn ↦ hN n hn n hn⟩)
  have hR2_tendsto : Tendsto R2 atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hgp_tendsto (Real.log (2 * max M 1 + 2)))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hR2_nn : 0 ≤ R2 n := by dsimp [R2]; positivity
    have h1 : Real.exp (2 * Metric.gromovProduct UpperHalfPlane.I
        (upperHalfPlaneInftySeq n) (v n)) ≤ 2 * (R2 n + 1) := by
      rw [Metric.gromovProduct_eq, mul_div_cancel₀ _ two_ne_zero, Real.exp_sub, Real.exp_add,
        dist_I_upperHalfPlaneInftySeq, Real.exp_log (by positivity)]
      have hIv : Real.exp (dist UpperHalfPlane.I (v n)) ≤
          2 * Real.cosh (dist UpperHalfPlane.I (v n)) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-dist UpperHalfPlane.I (v n))]
      have huv : Real.cosh (dist (upperHalfPlaneInftySeq n) (v n)) ≤
          Real.exp (dist (upperHalfPlaneInftySeq n) (v n)) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (dist_nonneg (x := upperHalfPlaneInftySeq n) (y := v n))),
          Real.one_le_exp (dist_nonneg (x := upperHalfPlaneInftySeq n) (y := v n))]
      have hcosh_I : Real.cosh (dist UpperHalfPlane.I (v n)) = (R2 n + 1) / (2 * (v n).im) := by
        rw [cosh_dist_upperHalfPlane, UpperHalfPlane.I_re, UpperHalfPlane.I_im]; dsimp [R2]; ring
      have hcosh_u : Real.cosh (dist (upperHalfPlaneInftySeq n) (v n)) =
          (R2 n + ((n : ℝ) + 1) ^ 2) / (2 * ((n : ℝ) + 1) * (v n).im) := by
        rw [cosh_dist_upperHalfPlane, upperHalfPlaneInftySeq_re, upperHalfPlaneInftySeq_im]
        dsimp [R2]; ring
      have hstep1 : ((n : ℝ) + 1) * Real.exp (dist UpperHalfPlane.I (v n)) /
          Real.exp (dist (upperHalfPlaneInftySeq n) (v n)) ≤
          ((n : ℝ) + 1) * (2 * Real.cosh (dist UpperHalfPlane.I (v n))) /
            Real.cosh (dist (upperHalfPlaneInftySeq n) (v n)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hIv (by positivity)) (Real.cosh_pos _) huv
      have hratio : ((n : ℝ) + 1) * (2 * ((R2 n + 1) / (2 * (v n).im))) /
          ((R2 n + ((n : ℝ) + 1) ^ 2) / (2 * ((n : ℝ) + 1) * (v n).im)) =
          2 * (R2 n + 1) * (((n : ℝ) + 1) ^ 2 / (R2 n + ((n : ℝ) + 1) ^ 2)) := by
        have hden_ne : R2 n + ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        field_simp [(v n).im_ne_zero, (by positivity : (n : ℝ) + 1 ≠ 0), hden_ne]
      rw [hcosh_I, hcosh_u, hratio] at hstep1
      exact hstep1.trans ((mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)).trans_eq (mul_one _))
    have hgp_nn := Metric.gromovProduct_nonneg UpperHalfPlane.I (upperHalfPlaneInftySeq n) (v n)
    have h2 : 2 * max M 1 + 2 ≤
        Real.exp (2 * Metric.gromovProduct UpperHalfPlane.I (upperHalfPlaneInftySeq n) (v n)) :=
      ((Real.log_le_iff_le_exp (by positivity)).mp (hN n hn)).trans
        (Real.exp_le_exp.mpr (by linarith))
    linarith [le_max_left M 1]
  have hdist_Iv_tendsto : Tendsto (fun n ↦ dist UpperHalfPlane.I (v n)) atTop atTop :=
    Filter.tendsto_atTop_mono
      (fun n ↦ Metric.gromovProduct_le_dist_right UpperHalfPlane.I (upperHalfPlaneInftySeq n) (v n))
      hgp_tendsto
  have hdist_zv_tendsto : Tendsto (fun n ↦ dist z (v n)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by linarith [dist_triangle UpperHalfPlane.I z (v n)])
      (tendsto_atTop_add_const_right atTop (-dist UpperHalfPlane.I z) hdist_Iv_tendsto)
  have hratio_poly : Tendsto
      (fun n ↦ (R2 n + 1) / (((v n).re - z.re) ^ 2 + (v n).im ^ 2 + z.im ^ 2)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := 2 * |z.re| + z.re ^ 2 + z.im ^ 2 + 1
    have hC_ge1 : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg z.re, sq_nonneg z.re, sq_nonneg z.im]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hR2_tendsto ((2 * C / ε + 2 * C + 1) ^ 2 + 2 * C + 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hR2_ge := hN n hn
    have hR2_ge1 : 1 ≤ R2 n := by nlinarith [show 0 ≤ (2 * C / ε + 2 * C + 1) ^ 2 by positivity]
    have hR2_pos : 0 < R2 n := by linarith
    have hre_bound : |(v n).re| ≤ Real.sqrt (R2 n) :=
      Real.abs_le_sqrt (by dsimp [R2]; linarith [sq_nonneg (v n).im])
    have hdiff_abs : |(((v n).re - z.re) ^ 2 + (v n).im ^ 2 + z.im ^ 2) - (R2 n + 1)| ≤
        C * Real.sqrt (R2 n) := by
      rw [show (((v n).re - z.re) ^ 2 + (v n).im ^ 2 + z.im ^ 2) - (R2 n + 1) =
        -2 * z.re * (v n).re + (z.re ^ 2 + z.im ^ 2 - 1) by dsimp [R2]; ring]
      have hsqrt_ge : 1 ≤ Real.sqrt (R2 n) := Real.one_le_sqrt.mpr hR2_ge1
      have h2 : |z.re ^ 2 + z.im ^ 2 - 1| ≤ z.re ^ 2 + z.im ^ 2 + 1 := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg z.re, sq_nonneg z.im]
      calc |-2 * z.re * (v n).re + (z.re ^ 2 + z.im ^ 2 - 1)|
          ≤ |-2 * z.re * (v n).re| + |z.re ^ 2 + z.im ^ 2 - 1| := abs_add_le _ _
        _ ≤ 2 * |z.re| * Real.sqrt (R2 n) + (z.re ^ 2 + z.im ^ 2 + 1) * Real.sqrt (R2 n) := by
            rw [abs_mul, abs_mul, abs_neg, abs_two]; nlinarith [abs_nonneg z.re]
        _ = C * Real.sqrt (R2 n) := by dsimp [C]; ring
    have hden_pos : 0 < ((v n).re - z.re) ^ 2 + (v n).im ^ 2 + z.im ^ 2 := by positivity [z.im_pos]
    rw [Real.dist_eq, ← abs_neg, neg_sub, one_sub_div hden_pos.ne', abs_div, abs_of_pos hden_pos,
      div_lt_iff₀ hden_pos]
    have hsqrt_gt : 2 * C / ε + 2 * C + 1 < Real.sqrt (R2 n) := by
      rw [Real.lt_sqrt (by positivity)]; nlinarith
    have h2C_lt_eps : 2 * C < ε * Real.sqrt (R2 n) := by
      have h1 : 2 * C / ε * ε < Real.sqrt (R2 n) * ε := mul_lt_mul_of_pos_right (by linarith) hε
      rw [div_mul_cancel₀ _ hε.ne'] at h1
      exact h1.trans_eq (mul_comm _ _)
    have h2C_le : 2 * C ≤ Real.sqrt (R2 n) := by linarith [show 0 < 2 * C / ε by positivity]
    have hsq_le : 2 * C * Real.sqrt (R2 n) ≤ R2 n :=
      (mul_le_mul_of_nonneg_right h2C_le (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hR2_pos.le)
    have hden_ge : R2 n ≤ 2 * (((v n).re - z.re) ^ 2 + (v n).im ^ 2 + z.im ^ 2) := by
      have h1 := (abs_le.mp hdiff_abs).1
      dsimp [R2] at h1 hsq_le ⊢; linarith
    have h2C_sqrt_lt : 2 * C * Real.sqrt (R2 n) < ε * R2 n :=
      (mul_lt_mul_of_pos_right h2C_lt_eps (Real.sqrt_pos.mpr hR2_pos)).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt hR2_pos.le])
    nlinarith
  have hcosh_ratio : Tendsto
      (fun n ↦ Real.cosh (dist UpperHalfPlane.I (v n)) / Real.cosh (dist z (v n)))
      atTop (𝓝 z.im) := by
    have heq : ∀ n, Real.cosh (dist UpperHalfPlane.I (v n)) / Real.cosh (dist z (v n)) =
        z.im * ((R2 n + 1) / (((v n).re - z.re) ^ 2 + (v n).im ^ 2 + z.im ^ 2)) := fun n ↦ by
      rw [cosh_dist_upperHalfPlane, cosh_dist_upperHalfPlane, UpperHalfPlane.I_re,
        UpperHalfPlane.I_im]
      dsimp [R2]
      have hden_ne : ((v n).re - z.re) ^ 2 + (v n).im ^ 2 + z.im ^ 2 ≠ 0 := by positivity [z.im_pos]
      field_simp [(v n).im_ne_zero, z.im_ne_zero, hden_ne]; ring
    simp_rw [heq]; simpa only [mul_one] using tendsto_const_nhds.mul hratio_poly
  have hexp_diff : Tendsto
      (fun n ↦ Real.exp (dist UpperHalfPlane.I (v n) - dist z (v n))) atTop (𝓝 z.im) := by
    have hfactor : ∀ n, Real.exp (dist UpperHalfPlane.I (v n) - dist z (v n)) =
        (Real.cosh (dist UpperHalfPlane.I (v n)) / Real.cosh (dist z (v n))) *
          ((1 + Real.exp (-2 * dist z (v n))) /
            (1 + Real.exp (-2 * dist UpperHalfPlane.I (v n)))) := fun n ↦ by
      rw [Real.exp_sub, Real.cosh_eq, Real.cosh_eq,
        show Real.exp (-dist z (v n)) =
          Real.exp (-2 * dist z (v n)) * Real.exp (dist z (v n)) by rw [← Real.exp_add]; ring_nf,
        show Real.exp (-dist UpperHalfPlane.I (v n)) =
          Real.exp (-2 * dist UpperHalfPlane.I (v n)) * Real.exp (dist UpperHalfPlane.I (v n)) by
          rw [← Real.exp_add]; ring_nf]
      have hd1 : 1 + Real.exp (-2 * dist z (v n)) ≠ 0 := by positivity
      have hd2 : 1 + Real.exp (-2 * dist UpperHalfPlane.I (v n)) ≠ 0 := by positivity
      field_simp [Real.exp_ne_zero _, hd1, hd2]
    simp_rw [hfactor]
    have hneg_zv : Tendsto (fun n ↦ Real.exp (-2 * dist z (v n))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) hdist_zv_tendsto)
    have hneg_Iv : Tendsto (fun n ↦ Real.exp (-2 * dist UpperHalfPlane.I (v n))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) hdist_Iv_tendsto)
    simpa only [Pi.div_apply, add_zero, div_one, mul_one] using hcosh_ratio.mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add hneg_zv).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hneg_Iv) (by norm_num : (1 : ℝ) + 0 ≠ 0))
  have hlog_diff : Tendsto (fun n ↦ dist UpperHalfPlane.I (v n) - dist z (v n))
      atTop (𝓝 (Real.log z.im)) := by
    have hcomp := (Real.continuousAt_log z.im_pos.ne').tendsto.comp hexp_diff
    change Tendsto (fun n ↦ Real.log (Real.exp (dist UpperHalfPlane.I (v n) - dist z (v n))))
      atTop (𝓝 (Real.log z.im)) at hcomp
    simpa only [Real.log_exp] using hcomp
  refine ⟨?_, ?_⟩
  · simp_rw [show ∀ n, Metric.gromovProduct UpperHalfPlane.I z (v n) =
      (dist UpperHalfPlane.I z + (dist UpperHalfPlane.I (v n) - dist z (v n))) / 2 by
      intro n; rw [Metric.gromovProduct_eq]; ring]
    exact (tendsto_const_nhds.add hlog_diff).div_const 2
  · simp_rw [show ∀ n, Metric.gromovProduct z UpperHalfPlane.I (v n) =
      (dist UpperHalfPlane.I z - (dist UpperHalfPlane.I (v n) - dist z (v n))) / 2 by
      intro n; rw [Metric.gromovProduct_eq, dist_comm z UpperHalfPlane.I]; ring]
    exact (tendsto_const_nhds.sub hlog_diff).div_const 2

private lemma iSup_iInf_ofReal_eq_of_tendsto (f : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (ht : Tendsto f atTop (𝓝 L)) :
    (⨆ N : ℕ, ⨅ n ≥ N, ENNReal.ofReal (f n)) = ENNReal.ofReal L := by
  refine le_antisymm (iSup_le fun N ↦ le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  · have hr_ne : r ≠ ⊤ := ne_top_of_lt (hr.trans_le le_top)
    rw [← ENNReal.ofReal_toReal hr_ne]
    refine ENNReal.ofReal_le_ofReal
      (ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩))
    have hr_lt_n : r < ENNReal.ofReal (f n) := hr.trans_le (iInf_le_of_le n (iInf_le _ hn))
    have h1 := (ENNReal.toReal_lt_toReal hr_ne ENNReal.ofReal_ne_top).mpr hr_lt_n
    rw [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp (zero_le.trans_lt hr_lt_n)).le] at h1
    exact h1.le
  · have hr_ne : r ≠ ⊤ := ne_top_of_lt (hr.trans_le le_top)
    have hr_lt : r.toReal < L := by
      have h1 := (ENNReal.toReal_lt_toReal hr_ne ENNReal.ofReal_ne_top).mpr hr
      rwa [ENNReal.toReal_ofReal hL] at h1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (Ioi_mem_nhds hr_lt))
    refine le_iSup_of_le N (le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
    rw [← ENNReal.ofReal_toReal hr_ne]; exact ENNReal.ofReal_le_ofReal (hN n hn).le

private lemma seqPointLiminf_upperHalfPlaneInfty_rep (z : UpperHalfPlane)
    {v : ℕ → UpperHalfPlane}
    (hv : Metric.GromovSeqEquiv UpperHalfPlane.I upperHalfPlaneInftySeq v) :
    seqPointLiminf UpperHalfPlane.I z v =
      ENNReal.ofReal ((dist UpperHalfPlane.I z + Real.log z.im) / 2) ∧
    seqPointLiminf z UpperHalfPlane.I v =
      ENNReal.ofReal ((dist UpperHalfPlane.I z - Real.log z.im) / 2) := by
  obtain ⟨ht1, ht2⟩ := tendsto_gromovProduct_upperHalfPlaneInfty_rep z hv
  have hlog_bound : |Real.log z.im| ≤ dist UpperHalfPlane.I z := by
    simpa [UpperHalfPlane.I_im, Real.dist_eq] using
      UpperHalfPlane.dist_log_im_le UpperHalfPlane.I z
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlog_bound
  exact ⟨iSup_iInf_ofReal_eq_of_tendsto _ _ (by linarith) ht1,
    iSup_iInf_ofReal_eq_of_tendsto _ _ (by linarith) ht2⟩

/-- Explicit Busemann function on `UpperHalfPlane` based at `UpperHalfPlane.I` and
`upperHalfPlaneInfty` (Section 5, line 830): $b_{\infty, i}(z) = -\log(\mathrm{Im}(z))$. -/
@[simp, grind =]
theorem busemannFn_upperHalfPlaneInfty (z : UpperHalfPlane) :
    busemannFn UpperHalfPlane.I upperHalfPlaneInfty z = -Real.log z.im := by
  have hlog_bound : |Real.log z.im| ≤ dist UpperHalfPlane.I z := by
    simpa [UpperHalfPlane.I_im, Real.dist_eq] using
      UpperHalfPlane.dist_log_im_le UpperHalfPlane.I z
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlog_bound
  have hp1 : pointBoundaryGromovProduct UpperHalfPlane.I z upperHalfPlaneInfty =
      ENNReal.ofReal ((dist UpperHalfPlane.I z + Real.log z.im) / 2) := by
    refine le_antisymm ((iInf_le_of_le upperHalfPlaneInftySeq <|
      (iInf_le _ isGromovSeq_upperHalfPlaneInftySeq).trans (iInf_le _ rfl)).trans
      (seqPointLiminf_upperHalfPlaneInfty_rep z ((Metric.GromovBoundary.mk_eq_mk_iff
        isGromovSeq_upperHalfPlaneInftySeq isGromovSeq_upperHalfPlaneInftySeq).mp rfl)).1.le)
      (le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hmk ↦ ?_)
    exact (seqPointLiminf_upperHalfPlaneInfty_rep z ((Metric.GromovBoundary.mk_eq_mk_iff
      isGromovSeq_upperHalfPlaneInftySeq hv).mp hmk.symm)).1.ge
  have hp2 : pointBoundaryGromovProduct z UpperHalfPlane.I
      (boundaryChangeBasepoint UpperHalfPlane.I z upperHalfPlaneInfty) =
      ENNReal.ofReal ((dist UpperHalfPlane.I z - Real.log z.im) / 2) := by
    have hu' := (isGromovSeq_iff_of_basepoint UpperHalfPlane.I z upperHalfPlaneInftySeq).mp
      isGromovSeq_upperHalfPlaneInftySeq
    refine le_antisymm ((iInf_le_of_le upperHalfPlaneInftySeq <|
      (iInf_le _ hu').trans (iInf_le _ rfl)).trans
      (seqPointLiminf_upperHalfPlaneInfty_rep z ((Metric.GromovBoundary.mk_eq_mk_iff
        isGromovSeq_upperHalfPlaneInftySeq isGromovSeq_upperHalfPlaneInftySeq).mp rfl)).2.le)
      (le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hmk ↦ ?_)
    rw [upperHalfPlaneInfty_def, boundaryChangeBasepoint_mk,
      Metric.GromovBoundary.mk_eq_mk_iff] at hmk
    exact (seqPointLiminf_upperHalfPlaneInfty_rep z
      ((gromovSeqEquiv_iff_of_basepoint z UpperHalfPlane.I upperHalfPlaneInftySeq v).mp
        hmk.symm)).2.ge
  calc busemannFn UpperHalfPlane.I upperHalfPlaneInfty z
      = (pointBoundaryGromovProduct z UpperHalfPlane.I
          (boundaryChangeBasepoint UpperHalfPlane.I z upperHalfPlaneInfty)).toReal -
        (pointBoundaryGromovProduct UpperHalfPlane.I z upperHalfPlaneInfty).toReal := rfl
    _ = ((dist UpperHalfPlane.I z - Real.log z.im) / 2) -
        ((dist UpperHalfPlane.I z + Real.log z.im) / 2) := by
      rw [hp1, hp2, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    _ = -Real.log z.im := by ring

/-- Explicit Busemann conformal density on `UpperHalfPlane` at `upperHalfPlaneInfty`
(Section 5, line 830): $\rho_\epsilon(z) = (\mathrm{Im}(z))^\epsilon$. -/
@[grind =]
theorem busemannDensity_upperHalfPlaneInfty (ε : ℝ) (z : UpperHalfPlane) :
    busemannDensity UpperHalfPlane.I upperHalfPlaneInfty ε z = z.im ^ ε := by
  rw [busemannDensity_apply, busemannFn_upperHalfPlaneInfty, Real.rpow_def_of_pos z.im_pos]; ring_nf

/-- For $\epsilon = 2$, the Busemann conformal density on `UpperHalfPlane` is
$\rho_2(z) = (\mathrm{Im}(z))^2$. -/
@[grind =]
theorem busemannDensity_upperHalfPlaneInfty_two (z : UpperHalfPlane) :
    busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2 z = z.im ^ (2 : ℕ) := by
  rw [busemannDensity_upperHalfPlaneInfty, Real.rpow_two]

private lemma gromovSeqEquiv_vertical_upperHalfPlaneInftySeq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Metric.GromovSeqEquiv UpperHalfPlane.I
      (fun n : ℕ ↦ UpperHalfPlane.mk ⟨a, Real.exp (c * (n : ℝ))⟩ (Real.exp_pos _))
      upperHalfPlaneInftySeq := fun M ↦ by
  let B := max 0 (M + |a|)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (B / c) (Real.exp B))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  let w_m : UpperHalfPlane := UpperHalfPlane.mk ⟨0, Real.exp (c * (m : ℝ))⟩ (Real.exp_pos _)
  have hdw : dist (UpperHalfPlane.mk ⟨a, Real.exp (c * (m : ℝ))⟩ (Real.exp_pos _)) w_m ≤ |a| := by
    rw [UpperHalfPlane.dist_eq]
    have hcdist :
        dist ((UpperHalfPlane.mk ⟨a, Real.exp (c * (m : ℝ))⟩ (Real.exp_pos _) :
          UpperHalfPlane) : ℂ) (w_m : ℂ) = |a| := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, w_m, sub_zero, sub_self, mul_zero, add_zero]
      exact Real.sqrt_mul_self_eq_abs a
    rw [hcdist]
    change 2 * Real.arsinh
      (|a| / (2 * Real.sqrt (Real.exp (c * (m : ℝ)) * Real.exp (c * (m : ℝ))))) ≤ _
    rw [Real.sqrt_mul_self (Real.exp_pos _).le]
    calc 2 * Real.arsinh (|a| / (2 * Real.exp (c * (m : ℝ))))
        ≤ 2 * (|a| / (2 * Real.exp (c * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (arsinh_le_self_of_nonneg (by positivity)) zero_le_two
      _ = |a| / Real.exp (c * (m : ℝ)) := by ring
      _ ≤ |a| := div_le_self (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg hc.le (Nat.cast_nonneg m)))
  have hgp_w : Metric.gromovProduct UpperHalfPlane.I w_m (upperHalfPlaneInftySeq n) =
      min (c * (m : ℝ)) (Real.log ((n : ℝ) + 1)) := by
    have hd1 : dist UpperHalfPlane.I w_m = c * (m : ℝ) := by
      rw [UpperHalfPlane.dist_of_re_eq (z := UpperHalfPlane.I) (w := w_m) rfl,
        UpperHalfPlane.I_im, Real.log_one, Real.dist_eq, zero_sub, abs_neg]
      change |Real.log (Real.exp (c * (m : ℝ)))| = c * (m : ℝ)
      rw [Real.log_exp, abs_of_nonneg (mul_nonneg hc.le (Nat.cast_nonneg m))]
    have hd3 : dist w_m (upperHalfPlaneInftySeq n) = |c * (m : ℝ) - Real.log ((n : ℝ) + 1)| := by
      rw [UpperHalfPlane.dist_of_re_eq (z := w_m) (w := upperHalfPlaneInftySeq n) rfl,
        upperHalfPlaneInftySeq_im, Real.dist_eq]
      change |Real.log (Real.exp (c * (m : ℝ))) - Real.log ((n : ℝ) + 1)| = _
      rw [Real.log_exp]
    rw [Metric.gromovProduct_eq, hd1, dist_I_upperHalfPlaneInftySeq, hd3]
    rcases le_total (c * (m : ℝ)) (Real.log ((n : ℝ) + 1)) with hmn | hnm
    · rw [min_eq_left hmn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmn)]; ring
    · rw [min_eq_right hnm, abs_of_nonneg (sub_nonneg.mpr hnm)]; ring
  have hm_ge : B ≤ c * (m : ℝ) :=
    (div_le_iff₀' hc).mp (((le_max_left _ _).trans hN.le).trans (Nat.cast_le.mpr hm))
  have hn_ge : B ≤ Real.log ((n : ℝ) + 1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr
      (((le_max_right _ _).trans hN.le).trans ((Nat.cast_le.mpr hn).trans (by linarith)))
  have hlip := Metric.gromovProduct_sub_le_dist UpperHalfPlane.I w_m
    (UpperHalfPlane.mk ⟨a, Real.exp (c * (m : ℝ))⟩ (Real.exp_pos _))
    (upperHalfPlaneInftySeq n)
  rw [dist_comm w_m _, hgp_w] at hlip
  have hB : M + |a| ≤ B := le_max_right _ _
  linarith [le_min hm_ge hn_ge]

/-- `UpperHalfPlane` is $0$-roughly starlike with respect to `upperHalfPlaneInfty` (every point
$z \in \mathbb{H}$ lies on the vertical geodesic line $s \mapsto \mathrm{Re}(z) + i e^s$ joining
$\mathrm{Re}(z) \in \partial_\infty \mathbb{H}$ to $\infty$). -/
theorem isRoughlyStarlike_upperHalfPlaneInfty :
    IsRoughlyStarlike UpperHalfPlane.I 0 upperHalfPlaneInfty := by
  refine ⟨le_rfl, fun z ↦ ?_⟩
  let γ : ℝ → UpperHalfPlane := fun s ↦ UpperHalfPlane.mk ⟨z.re, Real.exp s⟩ (Real.exp_pos s)
  have hγ : Metric.IsGeodesicLine γ := fun s t ↦ by
    rw [(UpperHalfPlane.isometry_vertical_line z.re).dist_eq, Real.dist_eq]
  let hq := hγ.isQuasiGeodesicLine
  have hneg_eq : (fun n : ℕ ↦ γ (0 - (n : ℝ))) = fun n : ℕ ↦ γ (-(n : ℝ)) := by ext n; simp
  have hpos_eq : (fun n : ℕ ↦ γ (0 + (n : ℝ))) = fun n : ℕ ↦ γ (n : ℝ) := by ext n; simp
  have hu : Metric.IsGromovSeq UpperHalfPlane.I (fun n : ℕ ↦ γ (-(n : ℝ))) :=
    hneg_eq ▸ (hq.isQuasiGeodesicRay_neg 0).isGromovSeq UpperHalfPlane.I
  have hv : Metric.IsGromovSeq UpperHalfPlane.I (fun n : ℕ ↦ γ (n : ℝ)) :=
    hpos_eq ▸ (hq.isQuasiGeodesicRay_pos 0).isGromovSeq UpperHalfPlane.I
  have heqv : Metric.GromovSeqEquiv UpperHalfPlane.I (fun n : ℕ ↦ γ (n : ℝ))
      upperHalfPlaneInftySeq := by
    simpa only [one_mul] using gromovSeqEquiv_vertical_upperHalfPlaneInftySeq zero_lt_one z.re
  refine ⟨Metric.GromovBoundary.mk _ hu, γ,
    ⟨hγ, ⟨hu, rfl⟩, ⟨hv, (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr heqv⟩⟩,
    Real.log z.im, ?_⟩
  have hγ_eq : γ (Real.log z.im) = z := by
    apply UpperHalfPlane.ext_re_im <;> simp [γ, Real.exp_log z.im_pos]
  rw [hγ_eq, dist_self]

/-! ### Hyperbolic Circle Length and Rescaled Upper Half-Plane -/

/-- Hyperbolic circumference $l_h(C_r) = \pi (e^r - e^{-r})$ of a hyperbolic circle of radius $r$
in `UpperHalfPlane` (Section 5, line 839). -/
noncomputable def upperHalfPlaneCircleLength (r : ℝ) : ℝ :=
  Real.pi * (Real.exp r - Real.exp (-r))

lemma upperHalfPlaneCircleLength_def (r : ℝ) :
    upperHalfPlaneCircleLength r = Real.pi * (Real.exp r - Real.exp (-r)) := rfl

theorem upperHalfPlaneCircleLength_eq_two_pi_mul_sinh (r : ℝ) :
    upperHalfPlaneCircleLength r = 2 * Real.pi * Real.sinh r := by
  rw [upperHalfPlaneCircleLength_def, Real.sinh_eq]; ring

/-- Hyperbolic arclength integral $\int_{-\pi}^{\pi} \frac{\sinh r}{\cosh r - \sinh r \cos \theta}\,
d\theta = \pi (e^r - e^{-r})$ along the hyperbolic circle of radius $r$ centered at $i$. -/
theorem integral_sinh_div_cosh_sub_sinh_cos_eq_upperHalfPlaneCircleLength {r : ℝ} (hr : 0 < r) :
    (∫ θ in (-Real.pi)..Real.pi,
      Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ)) =
      upperHalfPlaneCircleLength r := by
  have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hcosh_sub_pos : ∀ θ : ℝ, 0 < Real.cosh r - Real.sinh r * Real.cos θ := fun θ ↦ by
    have hlt : Real.sinh r * Real.cos θ < Real.cosh r :=
      (mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hsinh_pos.le).trans_lt
        (by rw [mul_one]; exact Real.sinh_lt_cosh r)
    linarith
  have hcont_f : Continuous (fun θ : ℝ ↦
      Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ)) :=
    continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      fun θ ↦ (hcosh_sub_pos θ).ne'
  have hderiv : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      HasDerivAt (fun x : ℝ ↦ Real.sinh r * (2 * Real.arctan (Real.exp r * Real.tan (x / 2))))
        (Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ)) θ := by
    intro θ hθ
    have hcos_half : Real.cos (θ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp r * Real.tan (x / 2))
        (Real.exp r * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))) θ := by
      simpa using ((Real.hasDerivAt_tan hcos_half).comp θ
        ((hasDerivAt_id θ).div_const 2)).const_mul (Real.exp r)
    refine (((h1.arctan).const_mul 2).const_mul (Real.sinh r)).congr_deriv ?_
    have hcos_double : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; exact h
    have hsin_sq : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [Real.tan_eq_sin_div_cos, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hcos_double,
      div_eq_mul_inv]
    congr 1
    have hpos_d : 0 < Real.cos (θ / 2) ^ 2 + Real.exp r ^ 2 * Real.sin (θ / 2) ^ 2 := by
      positivity [hcos_half]
    have h1 : 2 * (1 / (1 + (Real.exp r * (Real.sin (θ / 2) / Real.cos (θ / 2))) ^ 2) *
        (Real.exp r * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)))) =
        Real.exp r / (Real.cos (θ / 2) ^ 2 + Real.exp r ^ 2 * Real.sin (θ / 2) ^ 2) := by
      have hden1 : 1 + (Real.exp r * (Real.sin (θ / 2) / Real.cos (θ / 2))) ^ 2 ≠ 0 := by
        positivity
      field_simp [pow_ne_zero 2 hcos_half, hden1, hpos_d.ne']
    have h2 : ((Real.exp r + (Real.exp r)⁻¹) / 2 -
        (Real.exp r - (Real.exp r)⁻¹) * 2⁻¹ * (2 * Real.cos (θ / 2) ^ 2 - 1))⁻¹ =
        Real.exp r / (Real.cos (θ / 2) ^ 2 + Real.exp r ^ 2 * Real.sin (θ / 2) ^ 2) := by
      have hden2 : (Real.exp r + (Real.exp r)⁻¹) / 2 -
          (Real.exp r - (Real.exp r)⁻¹) * 2⁻¹ * (2 * Real.cos (θ / 2) ^ 2 - 1) ≠ 0 := by
        have h := (hcosh_sub_pos θ).ne'
        rwa [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hcos_double, div_eq_mul_inv] at h
      rw [inv_eq_one_div, div_eq_div_iff hden2 hpos_d.ne']
      field_simp [Real.exp_ne_zero r]; rw [hsin_sq]; ring
    rw [h1, h2]
  have hsub_int : ∀ δ : ℝ, 0 < δ → δ < Real.pi →
      (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
        Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ)) =
      Real.sinh r * (2 * Real.arctan (Real.exp r * Real.tan ((Real.pi - δ) / 2))) -
        Real.sinh r * (2 * Real.arctan (Real.exp r * Real.tan ((-Real.pi + δ) / 2))) := by
    intro δ hδ0 hδpi
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.sinh r * (2 * Real.arctan (Real.exp r * Real.tan (x / 2))))
      (fun θ hθ ↦ ?_) (hcont_f.intervalIntegrable _ _)
    rw [uIcc_of_le (by linarith)] at hθ
    exact hderiv θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hid_tendsto : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hlim_int : Tendsto (fun δ : ℝ ↦
      ∫ θ in (-Real.pi + δ)..(Real.pi - δ),
        Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ))
      (𝓝[>] 0) (𝓝 (∫ θ in (-Real.pi)..Real.pi,
        Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ))) := by
    have hprim_r := intervalIntegral.integral_hasDerivAt_right
      (hcont_f.intervalIntegrable (-Real.pi) Real.pi)
      (hcont_f.stronglyMeasurableAtFilter _ _) hcont_f.continuousAt
    have hprim_l := intervalIntegral.integral_hasDerivAt_right
      (hcont_f.intervalIntegrable (-Real.pi) (-Real.pi))
      (hcont_f.stronglyMeasurableAtFilter _ _) hcont_f.continuousAt
    have hleft : Tendsto (fun δ : ℝ ↦ -Real.pi + δ) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
      simpa using (tendsto_const_nhds (x := -Real.pi)).add hid_tendsto
    have hright : Tendsto (fun δ : ℝ ↦ Real.pi - δ) (𝓝[>] 0) (𝓝 Real.pi) := by
      simpa using (tendsto_const_nhds (x := Real.pi)).sub hid_tendsto
    simp_rw [fun δ : ℝ ↦ show (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
        Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ)) =
      (∫ θ in (-Real.pi)..(Real.pi - δ),
        Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ)) -
      (∫ θ in (-Real.pi)..(-Real.pi + δ),
        Real.sinh r / (Real.cosh r - Real.sinh r * Real.cos θ)) by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (-Real.pi) (-Real.pi + δ))
        (hcont_f.intervalIntegrable (-Real.pi + δ) (Real.pi - δ))]; ring]
    have h1 := hprim_r.continuousAt.tendsto.comp hright
    have h2 := hprim_l.continuousAt.tendsto.comp hleft
    simp only [intervalIntegral.integral_same] at h1 h2
    simpa only [Function.comp_apply, sub_zero] using h1.sub h2
  have htan_top : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      rw [← Real.sin_pi_div_two]
      exact (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
    have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by rw [← Real.cos_pi_div_two]; exact
        (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with x hx
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩⟩
    have hmul := Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos)
    dsimp only [Function.comp_apply] at hmul
    rwa [show (fun x : ℝ ↦ Real.sin x * (Real.cos x)⁻¹) = Real.tan by
      ext x; rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]] at hmul
  have htan_hi : Tendsto (fun δ : ℝ ↦ Real.exp r * Real.tan ((Real.pi - δ) / 2))
      (𝓝[>] 0) atTop := by
    have harg : Tendsto (fun δ : ℝ ↦ (Real.pi - δ) / 2) (𝓝[>] 0) (𝓝[<] (Real.pi / 2)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (((tendsto_const_nhds (x := Real.pi)).sub hid_tendsto).div_const 2)
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        change (Real.pi - δ) / 2 < Real.pi / 2; linarith [show (0 : ℝ) < δ from hδ]
    exact Tendsto.pos_mul_atTop (Real.exp_pos r) tendsto_const_nhds (htan_top.comp harg)
  have htan_lo : Tendsto (fun δ : ℝ ↦ Real.exp r * Real.tan ((-Real.pi + δ) / 2))
      (𝓝[>] 0) atBot := by
    simp_rw [fun δ : ℝ ↦ show Real.exp r * Real.tan ((-Real.pi + δ) / 2) =
      -(Real.exp r * Real.tan ((Real.pi - δ) / 2)) by
      rw [show (-Real.pi + δ) / 2 = -((Real.pi - δ) / 2) by ring, Real.tan_neg, mul_neg]]
    exact Filter.tendsto_neg_atTop_atBot.comp htan_hi
  have hlim_rhs : Tendsto (fun δ : ℝ ↦
      Real.sinh r * (2 * Real.arctan (Real.exp r * Real.tan ((Real.pi - δ) / 2))) -
        Real.sinh r * (2 * Real.arctan (Real.exp r * Real.tan ((-Real.pi + δ) / 2))))
      (𝓝[>] 0) (𝓝 (upperHalfPlaneCircleLength r)) := by
    have hsub := ((((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      htan_hi).const_mul (2 : ℝ)).const_mul (Real.sinh r)).sub
      ((((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        htan_lo).const_mul (2 : ℝ)).const_mul (Real.sinh r))
    rwa [show Real.sinh r * (2 * (Real.pi / 2)) - Real.sinh r * (2 * -(Real.pi / 2)) =
        upperHalfPlaneCircleLength r by
      rw [upperHalfPlaneCircleLength_eq_two_pi_mul_sinh]; ring] at hsub
  exact tendsto_nhds_unique hlim_int (hlim_rhs.congr' (by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ hδ; exact (hsub_int δ hδ.1 hδ.2).symm))

/-- The upper half-plane equipped with the rescaled hyperbolic metric $c^{-1} h$ ($c > 0$), so
that `id : RescaledUpperHalfPlane c → UpperHalfPlane` scales distances by $c$
(Section 5, lines 832–834). -/
def RescaledUpperHalfPlane (_c : ℝ) : Type := UpperHalfPlane

namespace RescaledUpperHalfPlane

/-- Canonical identification `UpperHalfPlane ≃ RescaledUpperHalfPlane c`. -/
def ofUpperHalfPlane {c : ℝ} : UpperHalfPlane ≃ RescaledUpperHalfPlane c := Equiv.refl _

/-- Canonical identification `RescaledUpperHalfPlane c ≃ UpperHalfPlane`. -/
def toUpperHalfPlane {c : ℝ} : RescaledUpperHalfPlane c ≃ UpperHalfPlane := Equiv.refl _

lemma ofUpperHalfPlane_def {c : ℝ} :
    (ofUpperHalfPlane : UpperHalfPlane ≃ RescaledUpperHalfPlane c) = Equiv.refl _ := rfl

lemma toUpperHalfPlane_def {c : ℝ} :
    (toUpperHalfPlane : RescaledUpperHalfPlane c ≃ UpperHalfPlane) = Equiv.refl _ := rfl

@[simp, grind =] lemma toUpperHalfPlane_ofUpperHalfPlane {c : ℝ} (z : UpperHalfPlane) :
    toUpperHalfPlane (ofUpperHalfPlane (c := c) z) = z := rfl

@[simp, grind =] lemma ofUpperHalfPlane_toUpperHalfPlane {c : ℝ} (z : RescaledUpperHalfPlane c) :
    ofUpperHalfPlane (toUpperHalfPlane z) = z := rfl

/-- Rescaled hyperbolic `MetricSpace` on `RescaledUpperHalfPlane c` for $c > 0$, with
$\mathrm{dist}(x, y) = c^{-1} \, \mathrm{dist}_{\mathbb{H}}(x, y)$. -/
@[instance_reducible] noncomputable def metricSpace {c : ℝ} (hc : 0 < c) :
    MetricSpace (RescaledUpperHalfPlane c) where
  dist x y := c⁻¹ * dist (toUpperHalfPlane x) (toUpperHalfPlane y)
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (inv_nonneg.mpr hc.le)
  edist x y := ENNReal.ofReal (c⁻¹ * dist (toUpperHalfPlane x) (toUpperHalfPlane y))
  edist_dist x y := rfl
  eq_of_dist_eq_zero {x y} h := toUpperHalfPlane.injective
    (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hc.ne')))

@[simp, grind =] lemma dist_eq {c : ℝ} (hc : 0 < c) (x y : RescaledUpperHalfPlane c) :
    @dist (RescaledUpperHalfPlane c) (metricSpace hc).toDist x y =
      c⁻¹ * dist (toUpperHalfPlane x) (toUpperHalfPlane y) := rfl

/-- The identity map `toUpperHalfPlane : RescaledUpperHalfPlane c → UpperHalfPlane` is a
$(c, 0)$-rough similarity for every $c > 0$. -/
theorem isRoughSimilarity_toUpperHalfPlane {c : ℝ} (hc : 0 < c) :
    let _ := metricSpace hc
    Metric.IsRoughSimilarity
      (toUpperHalfPlane : RescaledUpperHalfPlane c → UpperHalfPlane) c 0 := by
  let _ := metricSpace hc
  refine Metric.isRoughSimilarity_iff.mpr ⟨hc, le_rfl, fun x y ↦ ?_⟩
  rw [dist_eq hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, sub_self, abs_zero]

/-- For $\epsilon_0 > 0$ and $\epsilon > 0$, `id : RescaledUpperHalfPlane (ε₀ / ε) → UpperHalfPlane`
is a surjective $(\epsilon_0 / \epsilon, 0)$-rough similarity (Section 5, line 833). -/
theorem isRoughSimilarity_div {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε) :
    let _ := metricSpace (div_pos hε₀ hε)
    Metric.IsRoughSimilarity
        (toUpperHalfPlane : RescaledUpperHalfPlane (ε₀ / ε) → UpperHalfPlane) (ε₀ / ε) 0 ∧
      Function.Surjective (toUpperHalfPlane : RescaledUpperHalfPlane (ε₀ / ε) → UpperHalfPlane) :=
  ⟨isRoughSimilarity_toUpperHalfPlane (div_pos hε₀ hε), toUpperHalfPlane.surjective⟩

/-- `RescaledUpperHalfPlane c` is $(c^{-1} \log 8)$-Gromov hyperbolic for $c > 0$. -/
theorem isDeltaHyperbolic {c : ℝ} (hc : 0 < c) :
    let _ := metricSpace hc
    Metric.IsDeltaHyperbolic (RescaledUpperHalfPlane c) (c⁻¹ * Real.log 8) := by
  let _ := metricSpace hc
  refine Metric.isDeltaHyperbolic_iff.mpr ⟨mul_nonneg (inv_nonneg.mpr hc.le)
    (Real.log_nonneg (by norm_num)), fun w x y z ↦ ?_⟩
  have hgp : ∀ a b d : RescaledUpperHalfPlane c,
      Metric.gromovProduct a b d = c⁻¹ * Metric.gromovProduct
        (toUpperHalfPlane a) (toUpperHalfPlane b) (toUpperHalfPlane d) := fun a b d ↦ by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_eq hc, dist_eq hc, dist_eq hc]; ring
  rw [hgp, hgp, hgp, ← mul_min_of_nonneg _ _ (inv_nonneg.mpr hc.le), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (Metric.isDeltaHyperbolic_upperHalfPlane.gromovProduct_ge
    _ _ _ _) (inv_nonneg.mpr hc.le)

/-- `toUpperHalfPlane : RescaledUpperHalfPlane c → UpperHalfPlane` is continuous for $c > 0$. -/
theorem continuous_toUpperHalfPlane {c : ℝ} (hc : 0 < c) :
    let _ := metricSpace hc
    Continuous (toUpperHalfPlane : RescaledUpperHalfPlane c → UpperHalfPlane) := by
  let _ := metricSpace hc
  refine Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨c⁻¹ * ε, mul_pos (inv_pos.mpr hc) hε, fun y hy ↦ ?_⟩
  rw [dist_eq hc] at hy
  have hmul := mul_lt_mul_of_pos_left hy hc
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, ← mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul] at hmul

/-- `ofUpperHalfPlane : UpperHalfPlane → RescaledUpperHalfPlane c` is continuous for $c > 0$. -/
theorem continuous_ofUpperHalfPlane {c : ℝ} (hc : 0 < c) :
    let _ := metricSpace hc
    Continuous (ofUpperHalfPlane : UpperHalfPlane → RescaledUpperHalfPlane c) := by
  let _ := metricSpace hc
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨c * ε, mul_pos hc hε, fun y hy ↦ ?_⟩
  change c⁻¹ * dist y x < ε
  have hmul := mul_lt_mul_of_pos_left hy (inv_pos.mpr hc)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

lemma eVariationOn_ofUpperHalfPlane_comp {c : ℝ} (hc : 0 < c)
    (γ : ℝ → UpperHalfPlane) (s : Set ℝ) :
    let _ := metricSpace hc
    eVariationOn (ofUpperHalfPlane (c := c) ∘ γ) s = ENNReal.ofReal c⁻¹ * eVariationOn γ s := by
  let _ := metricSpace hc
  dsimp only [eVariationOn]; rw [ENNReal.mul_iSup]; congr 1 with p : 1; rw [Finset.mul_sum]
  congr 1 with i : 1
  change ENNReal.ofReal (c⁻¹ * dist (γ (p.2.1 (i + 1))) (γ (p.2.1 i))) =
    ENNReal.ofReal c⁻¹ * edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i))
  rw [edist_dist, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]

lemma curveLength_ofUpperHalfPlane_comp {c : ℝ} (hc : 0 < c)
    (γ : ℝ → UpperHalfPlane) (a b : ℝ) :
    let _ := metricSpace hc
    curveLength (ofUpperHalfPlane (c := c) ∘ γ) a b = c⁻¹ * curveLength γ a b := by
  let _ := metricSpace hc
  change (eVariationOn (ofUpperHalfPlane (c := c) ∘ γ) (Icc a b)).toReal =
    c⁻¹ * (eVariationOn γ (Icc a b)).toReal
  rw [eVariationOn_ofUpperHalfPlane_comp hc γ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)]

end RescaledUpperHalfPlane

/-- Positive metric homotheties $d_2(e(u), e(v)) = \kappa \, d_1(u, v)$ ($\kappa > 0$) preserve
`IsUniformMetricSpace` with the exact same uniformity constant $A$. -/
theorem IsUniformMetricSpace.of_dist_mul {M₁ M₂ : Type*} [MetricSpace M₁] [MetricSpace M₂]
    (e : M₁ ≃ M₂) {κ A : ℝ} (hκ : 0 < κ) (hd : ∀ u v : M₁, dist (e u) (e v) = κ * dist u v)
    (hM₁ : IsUniformMetricSpace M₁ A) : IsUniformMetricSpace M₂ A := by
  have hd_symm : ∀ x y : M₂, dist (e.symm x) (e.symm y) = κ⁻¹ * dist x y := fun x y ↦ by
    have h := hd (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  let he : M₁ ≃ₜ M₂ :=
    { toEquiv := e
      continuous_toFun := Metric.continuous_iff.mpr fun u r hr ↦
        ⟨κ⁻¹ * r, mul_pos (inv_pos.mpr hκ) hr, fun v hv ↦ by
          change dist (e v) (e u) < r
          rw [hd]
          exact (mul_lt_mul_of_pos_left hv hκ).trans_eq
            (by rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul])⟩
      continuous_invFun := Metric.continuous_iff.mpr fun x r hr ↦
        ⟨κ * r, mul_pos hκ hr, fun y hy ↦ by
          change dist (e.symm y) (e.symm x) < r
          rw [hd_symm]
          exact (mul_lt_mul_of_pos_left hy (inv_pos.mpr hκ)).trans_eq
            (by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul])⟩ }
  obtain ⟨hloc₁, hncomp₁, hA1, hcurves⟩ := hM₁
  have hloc₂ : LocallyCompactSpace M₂ := by
    have := hloc₁
    exact he.symm.isOpenEmbedding.locallyCompactSpace
  have hncomp₂ : ¬ CompleteSpace M₂ := fun hcomp₂ ↦ hncomp₁ <|
    Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
      have hu' : CauchySeq (e ∘ u) := by
        rw [Metric.cauchySeq_iff] at hu ⊢
        intro r hr; obtain ⟨N, hN⟩ := hu (κ⁻¹ * r) (mul_pos (inv_pos.mpr hκ) hr)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        dsimp [Function.comp]; rw [hd]
        exact (mul_lt_mul_of_pos_left (hN m hm n hn) hκ).trans_eq
          (by rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul])
      have := hcomp₂
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
      refine ⟨e.symm y, ?_⟩
      have hcomp : Tendsto (fun x ↦ e.symm (e (u x))) atTop (𝓝 (e.symm y)) :=
        (he.symm.continuous.tendsto y).comp hy
      simpa only [e.symm_apply_apply] using hcomp
  have hbd : ∀ u : M₁, κ * boundaryDistCompletion u ≤ boundaryDistCompletion (e u) := fun u ↦ by
    rw [boundaryDistCompletion_def, Metric.boundaryDist_def]
    refine (Metric.le_infDist ((metricBoundary_nonempty_iff M₂).mpr hncomp₂)).mpr fun w hw ↦ ?_
    have hcl : w ∈ closure (Set.range (completionEmbed M₂)) :=
      UniformSpace.Completion.denseRange_coe w
    have hex : ∀ n : ℕ, ∃ y : M₂, dist (completionEmbed M₂ y) w < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hcl (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨y, by rwa [dist_comm]⟩
    choose y_seq hy_seq using hex
    have hw_tend : Tendsto (fun n ↦ completionEmbed M₂ (y_seq n)) atTop (𝓝 w) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (hy_seq n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    let u_seq : ℕ → M₁ := fun n ↦ e.symm (y_seq n)
    have hcauchy₁ : CauchySeq (fun n ↦ completionEmbed M₁ (u_seq n)) := by
      have hc₂ := hw_tend.cauchySeq
      rw [Metric.cauchySeq_iff] at hc₂ ⊢
      intro r hr; obtain ⟨N, hN⟩ := hc₂ (κ * r) (mul_pos hκ hr)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [completionEmbed_dist, hd_symm]
      have hm_n := hN m hm n hn; rw [completionEmbed_dist] at hm_n
      exact (mul_lt_mul_of_pos_left hm_n (inv_pos.mpr hκ)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul])
    obtain ⟨z, hz_tend⟩ := cauchySeq_tendsto_of_complete hcauchy₁
    have hz_mem : z ∈ (Set.range (completionEmbed M₁))ᶜ := by
      rintro ⟨p, rfl⟩
      have hp_tend : Tendsto u_seq atTop (𝓝 p) := by
        rw [tendsto_iff_dist_tendsto_zero] at hz_tend ⊢
        simpa only [completionEmbed_dist] using hz_tend
      have hep_tend : Tendsto y_seq atTop (𝓝 (e p)) := by
        have hcomp : Tendsto (fun x ↦ e (e.symm (y_seq x))) atTop (𝓝 (e p)) :=
          (he.continuous.tendsto p).comp hp_tend
        simpa only [e.apply_symm_apply] using hcomp
      have hemb_tend : Tendsto (fun n ↦ completionEmbed M₂ (y_seq n)) atTop
          (𝓝 (completionEmbed M₂ (e p))) :=
        ((isometry_completionEmbed M₂).continuous.tendsto (e p)).comp hep_tend
      exact hw ⟨e p, tendsto_nhds_unique hemb_tend hw_tend⟩
    have hd_lim : κ * dist (completionEmbed M₁ u) z = dist (completionEmbed M₂ (e u)) w := by
      have ht₁ : Tendsto (fun n ↦ κ * dist (completionEmbed M₁ u) (completionEmbed M₁ (u_seq n)))
          atTop (𝓝 (κ * dist (completionEmbed M₁ u) z)) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.dist hz_tend)
      have ht₂ : Tendsto (fun n ↦ dist (completionEmbed M₂ (e u)) (completionEmbed M₂ (y_seq n)))
          atTop (𝓝 (dist (completionEmbed M₂ (e u)) w)) :=
        tendsto_const_nhds.dist hw_tend
      have heq_fn : (fun n ↦ κ * dist (completionEmbed M₁ u) (completionEmbed M₁ (u_seq n))) =
          fun n ↦ dist (completionEmbed M₂ (e u)) (completionEmbed M₂ (y_seq n)) := by
        ext n
        rw [completionEmbed_dist, completionEmbed_dist, ← hd u (u_seq n)]
        dsimp [u_seq]; rw [e.apply_symm_apply]
      exact tendsto_nhds_unique ht₁ (heq_fn ▸ ht₂)
    have hinf : Metric.infDist (completionEmbed M₁ u) (Set.range (completionEmbed M₁))ᶜ ≤
        dist (completionEmbed M₁ u) z :=
      Metric.infDist_le_dist_of_mem hz_mem
    linarith [mul_le_mul_of_nonneg_left hinf hκ.le]
  have hvar_eq : ∀ (γ : ℝ → M₁) (s : Set ℝ),
      eVariationOn (e ∘ γ) s = ENNReal.ofReal κ * eVariationOn γ s := fun γ s ↦ by
    dsimp only [eVariationOn]; rw [ENNReal.mul_iSup]; congr 1 with p : 1; rw [Finset.mul_sum]
    congr 1 with i : 1
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply, hd,
      ENNReal.ofReal_mul hκ.le]
  have hlen_eq : ∀ (γ : ℝ → M₁) (a b : ℝ),
      curveLength (e ∘ γ) a b = κ * curveLength γ a b := fun γ a b ↦ by
    rw [curveLength_def, curveLength_def, hvar_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hκ.le]
  refine ⟨hloc₂, hncomp₂, hA1, fun x y ↦ ?_⟩
  obtain ⟨γ, _, hγ_join, hγ_rect, hγ_len, hγ_cone⟩ := hcurves (e.symm x) (e.symm y)
  have hrect' : IsRectifiableOn (e ∘ γ) 0 1 := by
    rw [isRectifiableOn_iff, hvar_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hγ_rect
  refine ⟨e ∘ γ, hA1,
    ⟨he.continuous.comp_continuousOn hγ_join.continuousOn,
      by simp [hγ_join.source], by simp [hγ_join.target]⟩,
    hrect', ?_, fun t ht ↦ ?_⟩
  · rw [hlen_eq]
    rw [hd_symm x y] at hγ_len
    have hmul := mul_le_mul_of_nonneg_left hγ_len hκ.le
    exact hmul.trans_eq (by
      rw [← mul_assoc, mul_comm κ A, mul_assoc, ← mul_assoc κ, mul_inv_cancel₀ hκ.ne', one_mul])
  · dsimp only [Function.comp_apply]
    rw [hlen_eq, hlen_eq, ← mul_min_of_nonneg _ _ hκ.le]
    have h1 := mul_le_mul_of_nonneg_left (hγ_cone t ht) hκ.le
    have h2 := mul_le_mul_of_nonneg_left (hbd (γ t)) (zero_le_one.trans hA1)
    linarith [show κ * (A * boundaryDistCompletion (γ t)) =
      A * (κ * boundaryDistCompletion (γ t)) by ring]

/-- Two-sided equivalence of `IsUniformMetricSpace` under a positive metric homothety
$d_2(e(u), e(v)) = \kappa \, d_1(u, v)$ ($\kappa > 0$). -/
theorem IsUniformMetricSpace.iff_of_dist_mul {M₁ M₂ : Type*} [MetricSpace M₁] [MetricSpace M₂]
    (e : M₁ ≃ M₂) {κ A : ℝ} (hκ : 0 < κ) (hd : ∀ u v : M₁, dist (e u) (e v) = κ * dist u v) :
    IsUniformMetricSpace M₁ A ↔ IsUniformMetricSpace M₂ A :=
  ⟨IsUniformMetricSpace.of_dist_mul e hκ hd,
    IsUniformMetricSpace.of_dist_mul e.symm (inv_pos.mpr hκ) fun x y ↦ by
      have h := hd (e.symm x) (e.symm y)
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      rw [h, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]⟩

namespace RescaledUpperHalfPlane

/-- Canonical `Fact (0 < (2 : ℝ))` instance for the Section 5 choice $c = 2$. -/
instance instFactTwoPos : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩

/-- Canonical `MetricSpace` instance on `RescaledUpperHalfPlane c` whenever `[Fact (0 < c)]`. -/
noncomputable instance instMetricSpace (c : ℝ) [Fact (0 < c)] :
    MetricSpace (RescaledUpperHalfPlane c) :=
  metricSpace Fact.out

@[simp, grind =] lemma dist_eq_fact (c : ℝ) [Fact (0 < c)] (x y : RescaledUpperHalfPlane c) :
    dist x y = c⁻¹ * dist (toUpperHalfPlane x) (toUpperHalfPlane y) := rfl

/-- `RescaledUpperHalfPlane c` is proper for $c > 0$. -/
instance instProperSpace (c : ℝ) [Fact (0 < c)] : ProperSpace (RescaledUpperHalfPlane c) := by
  have hc : 0 < c := Fact.out
  refine ⟨fun x r ↦ ?_⟩
  have hball : Metric.closedBall x r =
      (ofUpperHalfPlane (c := c)) '' Metric.closedBall (toUpperHalfPlane x) (c * r) := by
    ext z
    simp only [Metric.mem_closedBall, Set.mem_image]
    constructor
    · intro hz
      refine ⟨toUpperHalfPlane z, ?_, ofUpperHalfPlane_toUpperHalfPlane z⟩
      have h1 := mul_le_mul_of_nonneg_left hz hc.le
      rwa [dist_eq_fact, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
    · rintro ⟨w, hw, rfl⟩
      rw [dist_eq_fact, toUpperHalfPlane_ofUpperHalfPlane]
      have h1 := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
  rw [hball]
  exact (isCompact_closedBall (toUpperHalfPlane x) (c * r)).image (continuous_ofUpperHalfPlane hc)

/-- `RescaledUpperHalfPlane c` is a geodesic metric space for $c > 0$. -/
noncomputable instance instIsGeodesicSpace (c : ℝ) [Fact (0 < c)] :
    TauCeti.IsGeodesicSpace (RescaledUpperHalfPlane c) := by
  have hc : 0 < c := Fact.out
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
    (toUpperHalfPlane x) (toUpperHalfPlane y)
  refine ⟨ofUpperHalfPlane ∘ γ, ⟨by simp [hγ.source], by simp [hγ.target], fun s hs t ht ↦ ?_⟩⟩
  simp only [Function.comp_apply, dist_eq_fact, toUpperHalfPlane_ofUpperHalfPlane,
    hγ.dist_eq s hs t ht]
  ring

/-- `RescaledUpperHalfPlane c` is Gromov hyperbolic for $c > 0$. -/
instance instIsGromovHyperbolic (c : ℝ) [Fact (0 < c)] :
    Metric.IsGromovHyperbolic (RescaledUpperHalfPlane c) :=
  ⟨⟨c⁻¹ * Real.log 8, (isDeltaHyperbolic (c := c) Fact.out).1,
    (isDeltaHyperbolic (c := c) Fact.out).2⟩⟩

/-- The identity map `ofUpperHalfPlane : UpperHalfPlane → RescaledUpperHalfPlane c` is a
surjective $(c^{-1}, 0)$-rough similarity for every $c > 0$. -/
theorem isRoughSimilarity_ofUpperHalfPlane (c : ℝ) [Fact (0 < c)] :
    Metric.IsRoughSimilarity
      (ofUpperHalfPlane : UpperHalfPlane → RescaledUpperHalfPlane c) c⁻¹ 0 := by
  have hc : 0 < c := Fact.out
  refine Metric.isRoughSimilarity_iff.mpr ⟨inv_pos.mpr hc, le_rfl, fun x y ↦ ?_⟩
  simp

/-- The boundary point $\infty \in \partial_\infty (\mathrm{RescaledUpperHalfPlane}\; c)$ obtained
by pushing forward `upperHalfPlaneInfty` along the rough similarity `ofUpperHalfPlane`. -/
noncomputable def infty (c : ℝ) [Fact (0 < c)] :
    Metric.GromovBoundary (ofUpperHalfPlane (c := c) UpperHalfPlane.I) :=
  mapGromovBoundaryRoughSimilarity (isRoughSimilarity_ofUpperHalfPlane c)
    UpperHalfPlane.I upperHalfPlaneInfty

lemma infty_def (c : ℝ) [Fact (0 < c)] :
    infty c = Metric.GromovBoundary.mk (ofUpperHalfPlane (c := c) ∘ upperHalfPlaneInftySeq)
      (IsGromovSeq.map_roughSimilarity (isRoughSimilarity_ofUpperHalfPlane c)
        isGromovSeq_upperHalfPlaneInftySeq) := rfl

/-- `RescaledUpperHalfPlane c` is $0$-roughly starlike with respect to `infty c`. -/
theorem isRoughlyStarlike_infty (c : ℝ) [Fact (0 < c)] :
    IsRoughlyStarlike (ofUpperHalfPlane (c := c) UpperHalfPlane.I) 0 (infty c) := by
  have hc : 0 < c := Fact.out
  refine ⟨le_rfl, fun x ↦ ?_⟩
  let z := toUpperHalfPlane x
  let γ : ℝ → RescaledUpperHalfPlane c := fun s ↦
    ofUpperHalfPlane (UpperHalfPlane.mk ⟨z.re, Real.exp (c * s)⟩ (Real.exp_pos _))
  have hγ : Metric.IsGeodesicLine γ := fun s t ↦ by
    change dist (ofUpperHalfPlane (UpperHalfPlane.mk ⟨z.re, Real.exp (c * s)⟩ (Real.exp_pos _)))
      (ofUpperHalfPlane (UpperHalfPlane.mk ⟨z.re, Real.exp (c * t)⟩ (Real.exp_pos _))) = |s - t|
    rw [dist_eq_fact, toUpperHalfPlane_ofUpperHalfPlane, toUpperHalfPlane_ofUpperHalfPlane,
      (UpperHalfPlane.isometry_vertical_line z.re).dist_eq (c * s) (c * t), Real.dist_eq,
      show c * s - c * t = c * (s - t) by ring, abs_mul, abs_of_pos hc,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  let hq := hγ.isQuasiGeodesicLine
  have hneg_eq : (fun n : ℕ ↦ γ (0 - (n : ℝ))) = fun n : ℕ ↦ γ (-(n : ℝ)) := by ext n; simp
  have hpos_eq : (fun n : ℕ ↦ γ (0 + (n : ℝ))) = fun n : ℕ ↦ γ (n : ℝ) := by ext n; simp
  have hu : Metric.IsGromovSeq (ofUpperHalfPlane UpperHalfPlane.I) (fun n : ℕ ↦ γ (-(n : ℝ))) :=
    hneg_eq ▸ (hq.isQuasiGeodesicRay_neg 0).isGromovSeq (ofUpperHalfPlane UpperHalfPlane.I)
  have hv : Metric.IsGromovSeq (ofUpperHalfPlane UpperHalfPlane.I) (fun n : ℕ ↦ γ (n : ℝ)) :=
    hpos_eq ▸ (hq.isQuasiGeodesicRay_pos 0).isGromovSeq (ofUpperHalfPlane UpperHalfPlane.I)
  have heqv : Metric.GromovSeqEquiv (ofUpperHalfPlane UpperHalfPlane.I) (fun n : ℕ ↦ γ (n : ℝ))
      (ofUpperHalfPlane ∘ upperHalfPlaneInftySeq) :=
    GromovSeqEquiv.map_roughSimilarity (isRoughSimilarity_ofUpperHalfPlane c)
      (gromovSeqEquiv_vertical_upperHalfPlaneInftySeq hc z.re)
  refine ⟨Metric.GromovBoundary.mk _ hu, γ,
    ⟨hγ, ⟨hu, rfl⟩, ⟨hv, (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr heqv⟩⟩,
    c⁻¹ * Real.log z.im, ?_⟩
  have hγ_eq : γ (c⁻¹ * Real.log z.im) = x := by
    dsimp [γ]
    have hmk : UpperHalfPlane.mk ⟨z.re, Real.exp (c * (c⁻¹ * Real.log z.im))⟩ (Real.exp_pos _) =
        z := by
      apply UpperHalfPlane.ext_re_im
      · rfl
      · simp [← mul_assoc, mul_inv_cancel₀ hc.ne', Real.exp_log z.im_pos]
    rw [hmk]; exact ofUpperHalfPlane_toUpperHalfPlane x
  rw [hγ_eq, dist_self]

private lemma gromovProduct_eq_mul_inv (c : ℝ) [Fact (0 < c)]
    (a b d : RescaledUpperHalfPlane c) :
    Metric.gromovProduct a b d = c⁻¹ * Metric.gromovProduct
      (toUpperHalfPlane a) (toUpperHalfPlane b) (toUpperHalfPlane d) := by
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_eq_fact, dist_eq_fact, dist_eq_fact]
  ring

private lemma seqPointLiminf_infty_rep (c : ℝ) [Fact (0 < c)] (z : RescaledUpperHalfPlane c)
    {v : ℕ → RescaledUpperHalfPlane c}
    (hv : Metric.GromovSeqEquiv (ofUpperHalfPlane UpperHalfPlane.I)
      (ofUpperHalfPlane ∘ upperHalfPlaneInftySeq) v) :
    seqPointLiminf (ofUpperHalfPlane UpperHalfPlane.I) z v =
      ENNReal.ofReal
        (c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) +
          Real.log (toUpperHalfPlane z).im) / 2)) ∧
    seqPointLiminf z (ofUpperHalfPlane UpperHalfPlane.I) v =
      ENNReal.ofReal
        (c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) -
          Real.log (toUpperHalfPlane z).im) / 2)) := by
  have hc : 0 < c := Fact.out
  have hv_H : Metric.GromovSeqEquiv UpperHalfPlane.I upperHalfPlaneInftySeq
      (toUpperHalfPlane ∘ v) :=
    GromovSeqEquiv.map_roughSimilarity (isRoughSimilarity_toUpperHalfPlane hc) hv
  obtain ⟨ht1, ht2⟩ := tendsto_gromovProduct_upperHalfPlaneInfty_rep (toUpperHalfPlane z) hv_H
  have hlog_bound : |Real.log (toUpperHalfPlane z).im| ≤
      dist UpperHalfPlane.I (toUpperHalfPlane z) := by
    simpa [UpperHalfPlane.I_im, Real.dist_eq] using
      UpperHalfPlane.dist_log_im_le UpperHalfPlane.I (toUpperHalfPlane z)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlog_bound
  have ht1' : Tendsto (fun n ↦ Metric.gromovProduct (ofUpperHalfPlane UpperHalfPlane.I) z (v n))
      atTop (𝓝 (c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) +
        Real.log (toUpperHalfPlane z).im) / 2))) := by
    simp_rw [gromovProduct_eq_mul_inv, toUpperHalfPlane_ofUpperHalfPlane]
    exact tendsto_const_nhds.mul ht1
  have ht2' : Tendsto (fun n ↦ Metric.gromovProduct z (ofUpperHalfPlane UpperHalfPlane.I) (v n))
      atTop (𝓝 (c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) -
        Real.log (toUpperHalfPlane z).im) / 2))) := by
    simp_rw [gromovProduct_eq_mul_inv, toUpperHalfPlane_ofUpperHalfPlane]
    exact tendsto_const_nhds.mul ht2
  exact ⟨iSup_iInf_ofReal_eq_of_tendsto _ _ (mul_nonneg (inv_nonneg.mpr hc.le) (by linarith)) ht1',
    iSup_iInf_ofReal_eq_of_tendsto _ _ (mul_nonneg (inv_nonneg.mpr hc.le) (by linarith)) ht2'⟩

/-- Genuine Busemann function on `RescaledUpperHalfPlane c` based at `ofUpperHalfPlane I` and
`infty c`: $b_{\infty}(z) = -c^{-1} \log(\mathrm{Im}(z))$. -/
@[simp, grind =]
theorem busemannFn_infty (c : ℝ) [Fact (0 < c)] (z : RescaledUpperHalfPlane c) :
    busemannFn (ofUpperHalfPlane UpperHalfPlane.I) (infty c) z =
      -c⁻¹ * Real.log (toUpperHalfPlane z).im := by
  have hc : 0 < c := Fact.out
  let u₀ : ℕ → RescaledUpperHalfPlane c := ofUpperHalfPlane ∘ upperHalfPlaneInftySeq
  have hu₀ : Metric.IsGromovSeq (ofUpperHalfPlane UpperHalfPlane.I) u₀ :=
    IsGromovSeq.map_roughSimilarity (isRoughSimilarity_ofUpperHalfPlane c)
      isGromovSeq_upperHalfPlaneInftySeq
  have hlog_bound : |Real.log (toUpperHalfPlane z).im| ≤
      dist UpperHalfPlane.I (toUpperHalfPlane z) := by
    simpa [UpperHalfPlane.I_im, Real.dist_eq] using
      UpperHalfPlane.dist_log_im_le UpperHalfPlane.I (toUpperHalfPlane z)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlog_bound
  have hp1 : pointBoundaryGromovProduct (ofUpperHalfPlane UpperHalfPlane.I) z (infty c) =
      ENNReal.ofReal (c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) +
        Real.log (toUpperHalfPlane z).im) / 2)) := by
    refine le_antisymm ((iInf_le_of_le u₀ <| (iInf_le _ hu₀).trans (iInf_le _ rfl)).trans
      (seqPointLiminf_infty_rep c z ((Metric.GromovBoundary.mk_eq_mk_iff hu₀ hu₀).mp rfl)).1.le)
      (le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hmk ↦ ?_)
    exact (seqPointLiminf_infty_rep c z
      ((Metric.GromovBoundary.mk_eq_mk_iff hu₀ hv).mp hmk.symm)).1.ge
  have hp2 : pointBoundaryGromovProduct z (ofUpperHalfPlane UpperHalfPlane.I)
      (boundaryChangeBasepoint (ofUpperHalfPlane UpperHalfPlane.I) z (infty c)) =
      ENNReal.ofReal (c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) -
        Real.log (toUpperHalfPlane z).im) / 2)) := by
    have hu' := (isGromovSeq_iff_of_basepoint (ofUpperHalfPlane UpperHalfPlane.I) z u₀).mp hu₀
    refine le_antisymm ((iInf_le_of_le u₀ <| (iInf_le _ hu').trans (iInf_le _ rfl)).trans
      (seqPointLiminf_infty_rep c z ((Metric.GromovBoundary.mk_eq_mk_iff hu₀ hu₀).mp rfl)).2.le)
      (le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hmk ↦ ?_)
    rw [infty_def, boundaryChangeBasepoint_mk, Metric.GromovBoundary.mk_eq_mk_iff] at hmk
    exact (seqPointLiminf_infty_rep c z
      ((gromovSeqEquiv_iff_of_basepoint z (ofUpperHalfPlane UpperHalfPlane.I) u₀ v).mp
        hmk.symm)).2.ge
  calc busemannFn (ofUpperHalfPlane UpperHalfPlane.I) (infty c) z
      = (pointBoundaryGromovProduct z (ofUpperHalfPlane UpperHalfPlane.I)
          (boundaryChangeBasepoint (ofUpperHalfPlane UpperHalfPlane.I) z (infty c))).toReal -
        (pointBoundaryGromovProduct (ofUpperHalfPlane UpperHalfPlane.I) z (infty c)).toReal := rfl
    _ = c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) -
          Real.log (toUpperHalfPlane z).im) / 2) -
        c⁻¹ * ((dist UpperHalfPlane.I (toUpperHalfPlane z) +
          Real.log (toUpperHalfPlane z).im) / 2) := by
      rw [hp1, hp2,
        ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc.le) (by linarith)),
        ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc.le) (by linarith))]
    _ = -c⁻¹ * Real.log (toUpperHalfPlane z).im := by ring

/-- Genuine Busemann conformal density on `RescaledUpperHalfPlane c` at `infty c`:
$\rho_{c, \epsilon}(z) = (\mathrm{Im}(z))^{\epsilon / c}$. -/
@[grind =]
theorem busemannDensity_infty (c : ℝ) [Fact (0 < c)] (ε : ℝ) (z : RescaledUpperHalfPlane c) :
    busemannDensity (ofUpperHalfPlane UpperHalfPlane.I) (infty c) ε z =
      (toUpperHalfPlane z).im ^ (ε / c) := by
  rw [busemannDensity_apply, busemannFn_infty, Real.rpow_def_of_pos (toUpperHalfPlane z).im_pos]
  congr 1; ring

/-- Exact conformal distance homothety for the genuine `busemannDensity` on
`RescaledUpperHalfPlane c`: $d_{c, \epsilon}(x, y) = c^{-1} d_{\mathbb{H}, \epsilon / c}(x, y)$. -/
theorem conformalDist_busemannDensity_eq (c : ℝ) [Fact (0 < c)] (ε : ℝ)
    (x y : RescaledUpperHalfPlane c) :
    conformalDist (busemannDensity (ofUpperHalfPlane UpperHalfPlane.I) (infty c) ε) x y =
      c⁻¹ * conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty (ε / c))
        (toUpperHalfPlane x) (toUpperHalfPlane y) := by
  have hc : 0 < c := Fact.out
  let ρc := busemannDensity (ofUpperHalfPlane UpperHalfPlane.I) (infty c) ε
  let ρH := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty (ε / c)
  have hρ_eq : ∀ z : RescaledUpperHalfPlane c, ρc z = ρH (toUpperHalfPlane z) := fun z ↦ by
    change busemannDensity (ofUpperHalfPlane UpperHalfPlane.I) (infty c) ε z =
      busemannDensity UpperHalfPlane.I upperHalfPlaneInfty (ε / c) (toUpperHalfPlane z)
    rw [busemannDensity_infty, busemannDensity_upperHalfPlaneInfty]
  have hpi_eq : ∀ (γ : ℝ → UpperHalfPlane),
      pathIntegral ρc (ofUpperHalfPlane ∘ γ) 0 1 = c⁻¹ * pathIntegral ρH γ 0 1 := fun γ ↦ by
    rw [pathIntegral_def, pathIntegral_def, curveLength_ofUpperHalfPlane_comp hc γ]
    have hcongr : EqOn (fun u : ℝ ↦ ρc (arclengthParamOf (ofUpperHalfPlane ∘ γ) 0 1 u))
        (fun u : ℝ ↦ ρH (arclengthParamOf γ 0 1 (c * u)))
        (uIcc 0 (c⁻¹ * curveLength γ 0 1)) := fun u _ ↦ by
      dsimp only
      rw [hρ_eq, arclengthParamOf_def, arclengthParamOf_def]
      simp only [Function.comp_apply, toUpperHalfPlane_ofUpperHalfPlane]
      refine congrArg (fun S : Set ℝ ↦ ρH (γ (sInf S))) (Set.ext fun t ↦ ?_)
      simp only [Set.mem_ofPred_eq, curveLength_ofUpperHalfPlane_comp hc γ]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left h hc.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
      · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_mul_left (fun s ↦ ρH (arclengthParamOf γ 0 1 s)) hc.ne',
      mul_zero, mul_inv_cancel_left₀ hc.ne', smul_eq_mul]
  have hedist_eq : conformalEDist ρc x y =
      ENNReal.ofReal c⁻¹ * conformalEDist ρH (toUpperHalfPlane x) (toUpperHalfPlane y) := by
    refine le_antisymm ?_ ?_
    · have hmul_c : ENNReal.ofReal c * conformalEDist ρc x y ≤
          conformalEDist ρH (toUpperHalfPlane x) (toUpperHalfPlane y) := by
        refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hrect ↦ ?_
        have hγ' : TauCeti.IsCurveJoining (ofUpperHalfPlane ∘ γ) x y :=
          ⟨(continuous_ofUpperHalfPlane hc).comp_continuousOn hγ.continuousOn,
            congrArg ofUpperHalfPlane hγ.source, congrArg ofUpperHalfPlane hγ.target⟩
        have hrect' : IsRectifiableOn (ofUpperHalfPlane (c := c) ∘ γ) 0 1 := by
          rw [isRectifiableOn_iff, eVariationOn_ofUpperHalfPlane_comp hc γ]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isRectifiableOn_iff.mp hrect)
        calc ENNReal.ofReal c * conformalEDist ρc x y
            ≤ ENNReal.ofReal c * ENNReal.ofReal (pathIntegral ρc (ofUpperHalfPlane ∘ γ) 0 1) :=
              mul_le_mul_of_nonneg_left (conformalEDist_le_ofReal_pathIntegral ρc hγ' hrect')
                zero_le
          _ = ENNReal.ofReal (pathIntegral ρH γ 0 1) := by
              rw [hpi_eq γ, ← ENNReal.ofReal_mul hc.le
                (q := c⁻¹ * pathIntegral ρH γ 0 1), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      calc conformalEDist ρc x y
          = (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c) * conformalEDist ρc x y := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
                ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * conformalEDist ρc x y) := by rw [mul_assoc]
        _ ≤ ENNReal.ofReal c⁻¹ * conformalEDist ρH (toUpperHalfPlane x) (toUpperHalfPlane y) :=
            mul_le_mul_of_nonneg_left hmul_c zero_le
    · refine le_iInf fun γ' ↦ le_iInf fun hγ' ↦ le_iInf fun hrect' ↦ ?_
      let γ : ℝ → UpperHalfPlane := toUpperHalfPlane ∘ γ'
      have hγ : TauCeti.IsCurveJoining γ (toUpperHalfPlane x) (toUpperHalfPlane y) :=
        ⟨(continuous_toUpperHalfPlane hc).comp_continuousOn hγ'.continuousOn,
          congrArg toUpperHalfPlane hγ'.source, congrArg toUpperHalfPlane hγ'.target⟩
      have hrect : IsRectifiableOn γ 0 1 := by
        have hvar : eVariationOn (ofUpperHalfPlane ∘ γ) (Icc 0 1) ≠ ⊤ :=
          isRectifiableOn_iff.mp hrect'
        rw [eVariationOn_ofUpperHalfPlane_comp hc γ] at hvar
        exact isRectifiableOn_iff.mpr fun htop ↦
          hvar (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'])
      calc ENNReal.ofReal c⁻¹ * conformalEDist ρH (toUpperHalfPlane x) (toUpperHalfPlane y)
          ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (pathIntegral ρH γ 0 1) :=
            mul_le_mul_of_nonneg_left (conformalEDist_le_ofReal_pathIntegral ρH hγ hrect) zero_le
        _ = ENNReal.ofReal (pathIntegral ρc γ' 0 1) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← hpi_eq γ]
            rfl
  rw [conformalDist_def, conformalDist_def, hedist_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)]

/-- Equivalence of $A$-uniformity between the genuine Busemann conformal deformation of
`RescaledUpperHalfPlane c` at parameter $\epsilon$ and that of `UpperHalfPlane` at parameter
$\epsilon / c$. -/
theorem isUniformMetricSpace_conformalDeformation_iff (c : ℝ) [Fact (0 < c)] (ε A : ℝ) :
    IsUniformMetricSpace
      (ConformalDeformation
        (busemannDensity (ofUpperHalfPlane (c := c) UpperHalfPlane.I) (infty c) ε)) A ↔
      IsUniformMetricSpace
        (ConformalDeformation
          (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty (ε / c))) A := by
  have hc : 0 < c := Fact.out
  let e : ConformalDeformation
      (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty (ε / c)) ≃
      ConformalDeformation
        (busemannDensity (ofUpperHalfPlane (c := c) UpperHalfPlane.I) (infty c) ε) :=
    ConformalDeformation.toX.trans (ofUpperHalfPlane.trans ConformalDeformation.ofX)
  exact (IsUniformMetricSpace.iff_of_dist_mul e (inv_pos.mpr hc) fun u v ↦ by
    change conformalDist (busemannDensity (ofUpperHalfPlane UpperHalfPlane.I) (infty c) ε)
        (ofUpperHalfPlane u.toX) (ofUpperHalfPlane v.toX) =
      c⁻¹ * conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty (ε / c))
        u.toX v.toX
    rw [conformalDist_busemannDensity_eq, toUpperHalfPlane_ofUpperHalfPlane,
      toUpperHalfPlane_ofUpperHalfPlane]).symm

/-- **Erratum counterexample for line 833 (`arXiv:2510.11114v1`)**: for $Y = (\mathbb{H}, d_Y)$
with $d_Y = (\epsilon_0 / \epsilon) d_h$ (`RescaledUpperHalfPlane (ε / ε₀)`), whenever
$\epsilon_0 > 0$, $\epsilon > 0$, and $\epsilon \ne \epsilon_0$, the identity map
`toUpperHalfPlane : Y → UpperHalfPlane` is **not** an $(\epsilon_0 / \epsilon, \tau)$-rough
similarity for any $\tau \in \mathbb{R}$ (it is instead an $(\epsilon / \epsilon_0, 0)$-rough
similarity by `isRoughSimilarity_toUpperHalfPlane`). -/
theorem not_isRoughSimilarity_toUpperHalfPlane_inv {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε)
    [Fact (0 < ε / ε₀)] (hne : ε ≠ ε₀) (τ : ℝ) :
    ¬ Metric.IsRoughSimilarity
        (toUpperHalfPlane : RescaledUpperHalfPlane (ε / ε₀) → UpperHalfPlane) (ε₀ / ε) τ := by
  intro hrs
  obtain ⟨_, hτ_nn, hdist⟩ := Metric.isRoughSimilarity_iff.mp hrs
  let q : ℝ := (ε₀ / ε) ^ 2
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    have hpos : 0 < ε₀ / ε := div_pos hε₀ hε
    have hdiv1 : ε₀ / ε = 1 := by nlinarith [sq_nonneg (ε₀ / ε - 1)]
    exact hne ((div_eq_one_iff_eq hε.ne').mp hdiv1).symm
  have hgap_pos : 0 < |1 - q| := abs_pos.mpr (sub_ne_zero.mpr hq_ne1.symm)
  let R : ℝ := (τ + 1) / |1 - q|
  have hR_pos : 0 < R := div_pos (by linarith) hgap_pos
  let x : RescaledUpperHalfPlane (ε / ε₀) := ofUpperHalfPlane UpperHalfPlane.I
  let y : RescaledUpperHalfPlane (ε / ε₀) :=
    ofUpperHalfPlane (UpperHalfPlane.mk ⟨0, Real.exp R⟩ (Real.exp_pos R))
  have hd_H : dist (toUpperHalfPlane x) (toUpperHalfPlane y) = R := by
    change dist UpperHalfPlane.I (UpperHalfPlane.mk ⟨0, Real.exp R⟩ (Real.exp_pos R)) = R
    rw [UpperHalfPlane.dist_of_re_eq (z := UpperHalfPlane.I)
      (w := UpperHalfPlane.mk ⟨0, Real.exp R⟩ (Real.exp_pos R)) rfl,
      UpperHalfPlane.I_im, Real.log_one, Real.dist_eq, zero_sub, abs_neg]
    change |Real.log (Real.exp R)| = R
    rw [Real.log_exp, abs_of_pos hR_pos]
  have hd_Y : dist x y = (ε₀ / ε) * R := by
    rw [dist_eq_fact, hd_H, inv_div]
  have hbound := hdist x y
  rw [hd_H, hd_Y, show R - (ε₀ / ε) * ((ε₀ / ε) * R) = (1 - q) * R by dsimp [q]; ring,
    abs_mul, abs_of_pos hR_pos,
    show |1 - q| * R = τ + 1 by dsimp [R]; exact mul_div_cancel₀ _ hgap_pos.ne'] at hbound
  linarith

/-- **Erratum counterexample for line 834 (`arXiv:2510.11114v1`)**: for $Y = (\mathbb{H}, d_Y)$
with $d_Y = (\epsilon_0 / \epsilon) d_h$ (`RescaledUpperHalfPlane (ε / ε₀)`), whenever
$\epsilon_0 > 0$, $\epsilon > 0$, $\epsilon \ne \epsilon_0$, and $z \ne w$ in $\mathbb{H}$, the
genuine Busemann conformal distance $d_{Y_\epsilon}(z, w)$ is strictly unequal to
$d_{X_{\epsilon_0}}(z, w)$ (instead $d_{Y_\epsilon}(z, w) = (\epsilon_0 / \epsilon)
d_{X_{\epsilon_0}}(z, w)$ by `conformalDist_busemannDensity_eq`). -/
theorem conformalDist_busemannDensity_ne_upperHalfPlane {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε)
    [Fact (0 < ε / ε₀)] (hne : ε ≠ ε₀) {z w : UpperHalfPlane} (hzw : z ≠ w) :
    conformalDist
      (busemannDensity (ofUpperHalfPlane (c := ε / ε₀) UpperHalfPlane.I) (infty (ε / ε₀)) ε)
      (ofUpperHalfPlane z) (ofUpperHalfPlane w) ≠
    conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty ε₀) z w := by
  rw [conformalDist_busemannDensity_eq, toUpperHalfPlane_ofUpperHalfPlane,
    toUpperHalfPlane_ofUpperHalfPlane, inv_div,
    show ε / (ε / ε₀) = ε₀ by field_simp]
  have hd_pos : 0 < conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty ε₀) z w :=
    conformalDist_pos_of_ne (isConformalWeight_busemannDensity UpperHalfPlane.I
      upperHalfPlaneInfty ε₀) hzw
  intro heq
  have h1 : ε₀ / ε = 1 := mul_right_cancel₀ hd_pos.ne' (heq.trans (one_mul _).symm)
  exact hne ((div_eq_one_iff_eq hε.ne').mp h1).symm

end RescaledUpperHalfPlane

end Papers.arxiv_2510_11114

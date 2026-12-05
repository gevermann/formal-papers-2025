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

public import Papers.arxiv_2510_11114.EuclideanUniformity

/-!
# Failure of Uniformity Under Rough Similarities on the Upper Half-Plane

This module formalizes the negative half and the combined rough-similarity counterexample of
Section 5 (`\label{allu_jose_004_026}`, lines 825–902) of Vasudevarao Allu and Alan P Jose,
*Rough isometry between Gromov hyperbolic spaces and unbounded uniformization*
(`arXiv:2510.11114v1`):

1. For $\epsilon = 2$, the Busemann conformal deformation $Y_2$ of `UpperHalfPlane` is not an
   $A$-uniform metric space for any $A \in \mathbb{R}$
   (`not_isUniformMetricSpace_upperHalfPlane_two`).
2. Combining this with the $3$-uniformity of the genuine $\epsilon = 2$ Busemann conformal
   deformation of `RescaledUpperHalfPlane 2` (`isUniformMetricSpace_rescaledUpperHalfPlane_two` in
   `EuclideanUniformity`), Theorem 4.1 fails when rough isometries are relaxed to rough similarities
   (`roughSimilarity_not_preserves_isUniformMetricSpace`).

## Main declarations

- `Papers.arxiv_2510_11114.literalPointZ`,
  `Papers.arxiv_2510_11114.literalPointZ_not_on_unit_circle`,
  `Papers.arxiv_2510_11114.dist_literalPointZ_I_ne`: erratum witness for the printed coordinates
  in line 843 of `arXiv:2510.11114v1`.
- `Papers.arxiv_2510_11114.counterexampleZ`, `Papers.arxiv_2510_11114.counterexampleW`,
  `Papers.arxiv_2510_11114.dist_counterexampleZ_I`,
  `Papers.arxiv_2510_11114.dist_counterexampleW_I`,
  `Papers.arxiv_2510_11114.conformalDist_counterexampleZ_counterexampleW_le`: corrected
  unit-semicircle points at hyperbolic distance $R$ from $i$ satisfying
  $d_2(z_R, w_R) \le 4 / (e^{2R} + 1)$.
- `Papers.arxiv_2510_11114.not_isUniformMetricSpace_upperHalfPlane_two`: for every
  $A \in \mathbb{R}$, the $\epsilon = 2$ Busemann conformal deformation of `UpperHalfPlane` is not
  an $A$-uniform metric space.
- `Papers.arxiv_2510_11114.roughSimilarity_not_preserves_isUniformMetricSpace`: combined Section 5
  rough-similarity counterexample refuting Theorem 4.1 for rough similarities.

## Source correspondence

Read against the compiled TeX source in `arXiv:2510.11114v1`:

- Section 5, lines 825–835, 900–902: `roughSimilarity_not_preserves_isUniformMetricSpace`.
- Section 5, lines 841–848: `literalPointZ`, `counterexampleZ`, `counterexampleW`,
  `conformalDist_counterexampleZ_counterexampleW_le`.
- Section 5, lines 849–902: `not_isUniformMetricSpace_upperHalfPlane_two`.

## Formalization Notes

- **Line 843 (`arXiv:2510.11114v1`)**: The source prints
  $z_R = \left(\frac{e^{2R}-1}{e^{2R}+1}, \frac{2e^{2R}}{e^{2R}+1}\right)$ and
  $w_R = \left(\frac{e^{-2R}-1}{e^{-2R}+1}, \frac{2e^{-2R}}{e^{-2R}+1}\right)$ as the two points
  on the hyperbolic circle of radius $R$ centered at $i$ (on the Euclidean unit semicircle
  $|z| = 1$). The imaginary parts have a typographical exponent $\pm 2R$ instead of $\pm R$:
  for $R \ne 0$, `literalPointZ R` does not lie on the unit circle
  (`literalPointZ_not_on_unit_circle`), and for $R \ge 1$ its hyperbolic distance to $i$ is not
  $R$ (`dist_literalPointZ_I_ne`). Replacing $2e^{\pm 2R}$ with $2e^{\pm R}$ (`counterexampleZ R`
  and `counterexampleW R`) places both points on the unit semicircle at exact hyperbolic distance
  $R$ from $i$ and preserves $d_2(z_R, w_R) \le 4 / (e^{2R} + 1)$.
- **Line 867 (`arXiv:2510.11114v1`)**: The displayed double-cone inequality prints
  $\min\{l_2(\gamma_R[z_R, z_0]), l_2(\gamma_R[z_0, w_R])\} \le \delta_2(z_0) \le h^2 / 2$,
  omitting the uniformity constant $A$ on the right-hand side; line 883 restores the factor $A$ in
  $\frac{1}{2}(y_R^2 - h^2) \le \frac{A}{2} h^2$, which is what the proof of
  `not_isUniformMetricSpace_upperHalfPlane_two` uses (`(A / 2) * h ^ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Line 843 Erratum Witness and Unit-Semicircle Counterexample Points -/

/-- The point $z_R^{\mathrm{lit}} = \left(\frac{e^{2R} - 1}{e^{2R} + 1},
\frac{2 e^{2R}}{e^{2R} + 1}\right) \in \mathbb{H}$ literally printed in line 843 of
`arXiv:2510.11114v1` (with exponent $2R$ instead of $R$ in the imaginary part). -/
noncomputable def literalPointZ (R : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk
    ⟨(Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1),
      2 * Real.exp (2 * R) / (Real.exp (2 * R) + 1)⟩
    (by positivity)

lemma literalPointZ_def (R : ℝ) :
    literalPointZ R = UpperHalfPlane.mk
      ⟨(Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1),
        2 * Real.exp (2 * R) / (Real.exp (2 * R) + 1)⟩
      (by positivity) := rfl

@[simp, grind =] lemma literalPointZ_re (R : ℝ) :
    (literalPointZ R).re = (Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1) := rfl

@[simp, grind =] lemma literalPointZ_im (R : ℝ) :
    (literalPointZ R).im = 2 * Real.exp (2 * R) / (Real.exp (2 * R) + 1) := rfl

/-- Erratum witness (line 843): for every $R \ne 0$, the printed point `literalPointZ R` does not
lie on the Euclidean unit circle $|z| = 1$. -/
theorem literalPointZ_not_on_unit_circle {R : ℝ} (hR : R ≠ 0) :
    (literalPointZ R).re ^ 2 + (literalPointZ R).im ^ 2 ≠ 1 := by
  rw [literalPointZ_re, literalPointZ_im]
  intro heq
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (by positivity))] at heq
  have hprod : 4 * Real.exp (2 * R) * (Real.exp (2 * R) - 1) = 0 := by linarith
  have hexp_eq : Real.exp (2 * R) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (by positivity))
  exact mul_ne_zero two_ne_zero hR ((Real.exp_eq_one_iff _).mp hexp_eq)

/-- Erratum witness (line 843): for $R \ge 1$, the printed point `literalPointZ R` does not have
hyperbolic distance $R$ to `UpperHalfPlane.I`. -/
theorem dist_literalPointZ_I_ne {R : ℝ} (hR : 1 ≤ R) :
    dist (literalPointZ R) UpperHalfPlane.I ≠ R := by
  intro hdist
  have hcosh := congrArg Real.cosh hdist
  rw [cosh_dist_upperHalfPlane, UpperHalfPlane.I_re, UpperHalfPlane.I_im,
    literalPointZ_re, literalPointZ_im, Real.cosh_eq, Real.exp_neg] at hcosh
  field_simp [(by positivity : Real.exp (2 * R) + 1 ≠ 0), Real.exp_ne_zero R] at hcosh
  rw [show Real.exp (2 * R) = Real.exp R ^ 2 by rw [two_mul, Real.exp_add, sq]] at hcosh
  have ht_ge : (2 : ℝ) < Real.exp R := by
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr
        (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mp (by linarith)
  set t : ℝ := Real.exp R
  have hpoly : 2 * t * (t - 1) * (t ^ 3 * (t - 2) + 1) = 0 := by
    have hlin : 2 * t * (t - 1) * (t ^ 3 * (t - 2) + 1) =
        2 * t ^ 2 * (t ^ 2 + 1) * (t ^ 2 + 1) -
          ((t ^ 2 - 1 - (t ^ 2 + 1) * 0) ^ 2 + 2 ^ 2 * (t ^ 2) ^ 2 + (t ^ 2 + 1) ^ 2) * t := by
      ring
    linarith
  have hpos1 : 0 < 2 * t := by positivity
  have hpos2 : 0 < t - 1 := by linarith
  have hpos3 : 0 < t ^ 3 * (t - 2) + 1 := by positivity
  linarith [mul_pos (mul_pos hpos1 hpos2) hpos3]

/-- Corrected first counterexample point
$z_R = \left(\frac{e^{2R} - 1}{e^{2R} + 1}, \frac{2 e^R}{e^{2R} + 1}\right) \in \mathbb{H}$ on
the Euclidean unit semicircle at hyperbolic distance $R$ from $i$. -/
noncomputable def counterexampleZ (R : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk
    ⟨(Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1), 2 * Real.exp R / (Real.exp (2 * R) + 1)⟩
    (by positivity)

/-- Corrected second counterexample point
$w_R = \left(\frac{e^{-2R} - 1}{e^{-2R} + 1}, \frac{2 e^{-R}}{e^{-2R} + 1}\right) \in \mathbb{H}$
on the Euclidean unit semicircle at hyperbolic distance $R$ from $i$. -/
noncomputable def counterexampleW (R : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk
    ⟨(Real.exp (-2 * R) - 1) / (Real.exp (-2 * R) + 1),
      2 * Real.exp (-R) / (Real.exp (-2 * R) + 1)⟩
    (by positivity)

lemma counterexampleZ_def (R : ℝ) :
    counterexampleZ R = UpperHalfPlane.mk
      ⟨(Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1), 2 * Real.exp R / (Real.exp (2 * R) + 1)⟩
      (by positivity) := rfl

lemma counterexampleW_def (R : ℝ) :
    counterexampleW R = UpperHalfPlane.mk
      ⟨(Real.exp (-2 * R) - 1) / (Real.exp (-2 * R) + 1),
        2 * Real.exp (-R) / (Real.exp (-2 * R) + 1)⟩
      (by positivity) := rfl

@[simp, grind =] lemma counterexampleZ_re (R : ℝ) :
    (counterexampleZ R).re = (Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1) := rfl

@[simp, grind =] lemma counterexampleZ_im (R : ℝ) :
    (counterexampleZ R).im = 2 * Real.exp R / (Real.exp (2 * R) + 1) := rfl

@[simp, grind =] lemma counterexampleW_re (R : ℝ) :
    (counterexampleW R).re = (Real.exp (-2 * R) - 1) / (Real.exp (-2 * R) + 1) := rfl

@[simp, grind =] lemma counterexampleW_im (R : ℝ) :
    (counterexampleW R).im = 2 * Real.exp (-R) / (Real.exp (-2 * R) + 1) := rfl

lemma counterexampleW_eq_counterexampleZ_neg (R : ℝ) :
    counterexampleW R = counterexampleZ (-R) := by
  apply UpperHalfPlane.ext_re_im <;>
    simp [counterexampleW_re, counterexampleW_im, counterexampleZ_re, counterexampleZ_im, mul_neg]

lemma counterexampleW_re_eq_neg (R : ℝ) :
    (counterexampleW R).re = -(counterexampleZ R).re := by
  rw [counterexampleW_re, counterexampleZ_re, show -2 * R = -(2 * R) by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero _, (by positivity : Real.exp (2 * R) + 1 ≠ 0)]; ring

lemma counterexampleW_im_eq (R : ℝ) :
    (counterexampleW R).im = (counterexampleZ R).im := by
  rw [counterexampleW_im, counterexampleZ_im, show -2 * R = -(2 * R) by ring,
    Real.exp_neg, Real.exp_neg, show Real.exp (2 * R) = Real.exp R ^ 2 by
      rw [two_mul, Real.exp_add, sq]]
  field_simp [Real.exp_ne_zero R, (by positivity : Real.exp R ^ 2 + 1 ≠ 0)]; ring

/-- `counterexampleZ R` lies on the Euclidean unit semicircle $|z| = 1$. -/
theorem counterexampleZ_on_unit_circle (R : ℝ) :
    (counterexampleZ R).re ^ 2 + (counterexampleZ R).im ^ 2 = 1 :=
  unitSemicircleParam_on_circle R

/-- `counterexampleW R` lies on the Euclidean unit semicircle $|w| = 1$. -/
theorem counterexampleW_on_unit_circle (R : ℝ) :
    (counterexampleW R).re ^ 2 + (counterexampleW R).im ^ 2 = 1 := by
  rw [counterexampleW_eq_counterexampleZ_neg]; exact counterexampleZ_on_unit_circle (-R)

/-- For $R \ge 0$, `counterexampleZ R` has exact hyperbolic distance $R$ from `UpperHalfPlane.I`. -/
theorem dist_counterexampleZ_I {R : ℝ} (hR : 0 ≤ R) :
    dist (counterexampleZ R) UpperHalfPlane.I = R := by
  change dist (unitSemicircleParam R) UpperHalfPlane.I = R
  rw [← unitSemicircleParam_zero, isometry_unitSemicircleParam.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg hR]

/-- For $R \ge 0$, `counterexampleW R` has exact hyperbolic distance $R$ from `UpperHalfPlane.I`. -/
theorem dist_counterexampleW_I {R : ℝ} (hR : 0 ≤ R) :
    dist (counterexampleW R) UpperHalfPlane.I = R := by
  rw [counterexampleW_eq_counterexampleZ_neg]
  change dist (unitSemicircleParam (-R)) UpperHalfPlane.I = R
  rw [← unitSemicircleParam_zero, isometry_unitSemicircleParam.dist_eq, Real.dist_eq, sub_zero,
    abs_neg, abs_of_nonneg hR]

private lemma conformalDist_vertical_segment_le (x y₁ y₂ : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)
      (UpperHalfPlane.mk ⟨x, y₁⟩ hy₁) (UpperHalfPlane.mk ⟨x, y₂⟩ hy₂) ≤
      |y₂ ^ 2 - y₁ ^ 2| / 2 := by
  wlog hy_le : y₁ ≤ y₂ generalizing y₁ y₂
  · rw [conformalDist_def, conformalEDist_comm, ← conformalDist_def, abs_sub_comm]
    exact this y₂ y₁ hy₂ hy₁ (le_of_not_ge hy_le)
  let L : ℝ := Real.log y₂ - Real.log y₁
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hy₁ hy_le)
  let γ : ℝ → UpperHalfPlane := fun s ↦
    UpperHalfPlane.mk ⟨x, Real.exp (Real.log y₁ + s)⟩ (Real.exp_pos _)
  have harc : IsArclengthParam γ L := by
    refine ⟨hL, ?_, fun s hs t ht hst ↦ ?_⟩
    · exact ((UpperHalfPlane.isometry_vertical_line x).continuous.comp
        (continuous_const.add continuous_id)).continuousOn
    · have hiso := UpperHalfPlane.isometry_vertical_line x
      have hseg : TauCeti.IsGeodesicSegment
          (fun u : ℝ ↦ γ ((1 - u) * s + u * t)) (γ s) (γ t) := by
        refine ⟨by simp, by simp, fun u₁ _ u₂ _ ↦ ?_⟩
        change dist (UpperHalfPlane.mk ⟨x, Real.exp (Real.log y₁ + ((1 - u₁) * s + u₁ * t))⟩ _)
            (UpperHalfPlane.mk ⟨x, Real.exp (Real.log y₁ + ((1 - u₂) * s + u₂ * t))⟩ _) =
          |u₁ - u₂| * dist (UpperHalfPlane.mk ⟨x, Real.exp (Real.log y₁ + s)⟩ _)
            (UpperHalfPlane.mk ⟨x, Real.exp (Real.log y₁ + t)⟩ _)
        rw [hiso.dist_eq, hiso.dist_eq, Real.dist_eq, Real.dist_eq,
          show Real.log y₁ + ((1 - u₁) * s + u₁ * t) -
            (Real.log y₁ + ((1 - u₂) * s + u₂ * t)) = (u₁ - u₂) * (t - s) by ring,
          show Real.log y₁ + s - (Real.log y₁ + t) = -(t - s) by ring, abs_neg, abs_mul]
      have hvar := hseg.eVariationOn_eq_edist (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) zero_le_one
      rw [hseg.source, hseg.target, edist_dist] at hvar
      have him : (fun u : ℝ ↦ (1 - u) * s + u * t) '' Icc 0 1 = Icc s t := by
        refine Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact
          ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩) ?_
        simpa using intermediate_value_Icc (f := fun u : ℝ ↦ (1 - u) * s + u * t) zero_le_one
          (((continuous_const.sub continuous_id).mul continuous_const |>.add
            (continuous_id.mul continuous_const)).continuousOn)
      rw [← him, ← eVariationOn.comp_eq_of_monotoneOn γ _ (fun _ _ _ _ h ↦ by nlinarith)]
      change eVariationOn (fun u : ℝ ↦ γ ((1 - u) * s + u * t)) (Icc 0 1) = ENNReal.ofReal (t - s)
      rw [hvar]
      change ENNReal.ofReal (dist (UpperHalfPlane.mk ⟨x, Real.exp (Real.log y₁ + s)⟩ _)
        (UpperHalfPlane.mk ⟨x, Real.exp (Real.log y₁ + t)⟩ _)) = ENNReal.ofReal (t - s)
      rw [hiso.dist_eq, Real.dist_eq, show Real.log y₁ + s - (Real.log y₁ + t) = -(t - s) by ring,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases eq_or_lt_of_le hL with hL0 | hL_pos
  · have hy_eq : y₁ = y₂ := Real.log_injOn_pos hy₁ hy₂ (sub_eq_zero.mp hL0.symm).symm
    subst hy_eq; simp [conformalDist_def, conformalEDist_self]
  · let η : ℝ → UpperHalfPlane := fun t ↦ γ (t * L)
    have him : (fun t : ℝ ↦ t * L) '' Icc 0 1 = Icc 0 L := by
      refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact
        ⟨mul_nonneg ht.1 hL, mul_le_of_le_one_left hL ht.2⟩) ?_
      simpa using intermediate_value_Icc (f := fun t : ℝ ↦ t * L) zero_le_one
        ((continuous_id : Continuous (fun t : ℝ ↦ t)).mul continuous_const).continuousOn
    have hη_join : TauCeti.IsCurveJoining η
        (UpperHalfPlane.mk ⟨x, y₁⟩ hy₁) (UpperHalfPlane.mk ⟨x, y₂⟩ hy₂) :=
      ⟨harc.continuousOn.comp
        ((continuous_id : Continuous (fun t : ℝ ↦ t)).mul continuous_const).continuousOn
        (fun t ht ↦ ⟨mul_nonneg ht.1 hL, mul_le_of_le_one_left hL ht.2⟩),
        by apply UpperHalfPlane.ext_re_im <;> simp [η, γ, Real.exp_log hy₁],
        by apply UpperHalfPlane.ext_re_im <;> simp [η, γ, L, Real.exp_log hy₂]⟩
    have hη_rect : IsRectifiableOn η 0 1 := by
      rw [isRectifiableOn_iff]
      change eVariationOn (γ ∘ fun t ↦ t * L) (Icc 0 1) ≠ ⊤
      rw [eVariationOn.comp_eq_of_monotoneOn γ _ (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_right h hL),
        him, harc.2.2 0 (left_mem_Icc.mpr hL) L (right_mem_Icc.mpr hL) hL]
      exact ENNReal.ofReal_ne_top
    refine (conformalDist_le_pathIntegral hη_join hη_rect
      (fun z _ ↦ (busemannDensity_pos _ _ _ z).le)).trans_eq ?_
    change pathIntegral (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)
      (γ ∘ fun t ↦ t * L) 0 1 = |y₂ ^ 2 - y₁ ^ 2| / 2
    rw [pathIntegral_comp_monotoneOn _ γ zero_le_one
      (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_right h hL)
      ((continuous_id : Continuous (fun t : ℝ ↦ t)).mul continuous_const).continuousOn
      him harc.continuousOn (harc.isRectifiableOn (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL),
      pathIntegral_eq_integral_of_isArclengthParam _ harc le_rfl hL le_rfl]
    simp_rw [fun s : ℝ ↦ show busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2 (γ s) =
      y₁ ^ 2 * Real.exp (2 * s) by
      rw [busemannDensity_upperHalfPlaneInfty_two]
      change (Real.exp (Real.log y₁ + s)) ^ 2 = y₁ ^ 2 * Real.exp (2 * s)
      rw [Real.exp_add, mul_pow, Real.exp_log hy₁, ← Real.exp_nat_mul]; ring_nf]
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (2 * s)) MeasureTheory.volume 0 L :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)) :
        Continuous fun s : ℝ ↦ Real.exp (2 * s)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ Real.exp (2 * u) / 2)
        (fun s _ ↦ by simpa using (((hasDerivAt_id s).const_mul 2).exp).div_const 2) hint]
    have hexp2L : Real.exp (2 * L) = y₂ ^ 2 / y₁ ^ 2 := by
      dsimp [L]
      rw [show 2 * (Real.log y₂ - Real.log y₁) =
          ((2 : ℕ) : ℝ) * Real.log y₂ - ((2 : ℕ) : ℝ) * Real.log y₁ by norm_num; ring,
        Real.exp_sub, ← Real.log_pow, ← Real.log_pow,
        Real.exp_log (pow_pos hy₂ 2), Real.exp_log (pow_pos hy₁ 2)]
    rw [mul_zero, Real.exp_zero, hexp2L, abs_of_nonneg (sub_nonneg.mpr (by nlinarith))]
    field_simp [hy₁.ne']

private lemma conformalDist_horizontal_segment_le (x₁ x₂ y : ℝ) (hy : 0 < y) :
    conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)
      (UpperHalfPlane.mk ⟨x₁, y⟩ hy) (UpperHalfPlane.mk ⟨x₂, y⟩ hy) ≤
      y * |x₂ - x₁| := by
  let γ : ℝ → UpperHalfPlane := fun t ↦ UpperHalfPlane.mk ⟨(1 - t) * x₁ + t * x₂, y⟩ hy
  have hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) ≤ (|x₂ - x₁| / y) * |s - t| := fun s t ↦ by
    rw [UpperHalfPlane.dist_eq]
    have hcdist : dist (γ s : ℂ) (γ t : ℂ) = |x₂ - x₁| * |s - t| := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, γ, sub_self, mul_zero, add_zero]
      rw [show (1 - s) * x₁ + s * x₂ - ((1 - t) * x₁ + t * x₂) = (x₂ - x₁) * (s - t) by ring,
        Real.sqrt_mul_self_eq_abs, abs_mul]
    rw [hcdist]
    change 2 * Real.arsinh (|x₂ - x₁| * |s - t| / (2 * Real.sqrt (y * y))) ≤ _
    rw [Real.sqrt_mul_self hy.le]
    calc 2 * Real.arsinh (|x₂ - x₁| * |s - t| / (2 * y))
        ≤ 2 * (|x₂ - x₁| * |s - t| / (2 * y)) :=
          mul_le_mul_of_nonneg_left (arsinh_le_self_of_nonneg (by positivity)) zero_le_two
      _ = (|x₂ - x₁| / y) * |s - t| := by ring
  have hγ_join : TauCeti.IsCurveJoining γ
      (UpperHalfPlane.mk ⟨x₁, y⟩ hy) (UpperHalfPlane.mk ⟨x₂, y⟩ hy) := by
    refine ⟨Metric.continuousOn_iff.mpr fun t _ ε hε ↦ ?_,
      by apply UpperHalfPlane.ext_re_im <;> simp [γ],
      by apply UpperHalfPlane.ext_re_im <;> simp [γ]⟩
    let K : ℝ := |x₂ - x₁| / y + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK, fun s _ hs ↦ ?_⟩
    rw [Real.dist_eq] at hs
    calc dist (γ s) (γ t) ≤ (|x₂ - x₁| / y) * |s - t| := hγ_dist s t
      _ ≤ K * |s - t| := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hs hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hγ_var : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (|x₂ - x₁| / y) := by
    refine iSup_le fun ⟨n, u, hu, hmem⟩ ↦ ?_
    have hsum_le : (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range n, (|x₂ - x₁| / y) * (u (i + 1) - u i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
        mul_nonneg (by positivity) (sub_nonneg.mpr (hu (Nat.le_succ _))))]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd := hγ_dist (u (i + 1)) (u i)
      rwa [abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))] at hd
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ u i) n]
    have h0 : 0 ≤ u 0 := (hmem 0).1
    have hn : u n ≤ 1 := (hmem n).2
    exact (mul_le_mul_of_nonneg_left (by linarith : u n - u 0 ≤ 1)
      (div_nonneg (abs_nonneg (x₂ - x₁)) hy.le)).trans_eq (mul_one _)
  have hγ_rect : IsRectifiableOn γ 0 1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ_var
  calc conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)
        (UpperHalfPlane.mk ⟨x₁, y⟩ hy) (UpperHalfPlane.mk ⟨x₂, y⟩ hy)
      ≤ pathIntegral (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2) γ 0 1 :=
        conformalDist_le_pathIntegral hγ_join hγ_rect (fun z _ ↦ (busemannDensity_pos _ _ _ z).le)
    _ ≤ y ^ 2 * curveLength γ 0 1 :=
        pathIntegral_le_const_mul zero_le_one hγ_join.continuousOn hγ_rect
          (busemannDensity_continuous _ _ _).continuousOn (by
            rintro _ ⟨t, _, rfl⟩; rw [busemannDensity_upperHalfPlaneInfty_two]; simp [γ])
    _ ≤ y ^ 2 * (|x₂ - x₁| / y) := mul_le_mul_of_nonneg_left
        (ENNReal.toReal_le_of_le_ofReal (by positivity) hγ_var) (sq_nonneg y)
    _ = y * |x₂ - x₁| := by field_simp [hy.ne']

/-- Conformal path distance upper bound $d_2(z_R, w_R) \le \frac{4}{e^{2R} + 1}$ for $\epsilon = 2$
(Section 5, line 847). -/
theorem conformalDist_counterexampleZ_counterexampleW_le (R : ℝ) :
    conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)
      (counterexampleZ R) (counterexampleW R) ≤ 4 / (Real.exp (2 * R) + 1) := by
  let ρ₂ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  have hρ₂_cont : Continuous ρ₂ := busemannDensity_continuous _ _ _
  have hρ₂_nn : ∀ z : UpperHalfPlane, 0 ≤ ρ₂ z := fun z ↦ (busemannDensity_pos _ _ _ z).le
  let xR : ℝ := (counterexampleZ R).re
  let yR : ℝ := (counterexampleZ R).im
  have hyR_pos : 0 < yR := (counterexampleZ R).im_pos
  let η : ℝ := min (yR / 2) ((Real.exp (2 * R) + 1) ^ 2)⁻¹
  have hη_pos : 0 < η := lt_min (half_pos hyR_pos) (inv_pos.mpr (by positivity))
  have hη_lt_yR : η < yR := (min_le_left _ _).trans_lt (half_lt_self hyR_pos)
  let p₁ : UpperHalfPlane := UpperHalfPlane.mk ⟨xR, η⟩ hη_pos
  let p₂ : UpperHalfPlane := UpperHalfPlane.mk ⟨-xR, η⟩ hη_pos
  have htri : conformalDist ρ₂ (counterexampleZ R) (counterexampleW R) ≤
      conformalDist ρ₂ (counterexampleZ R) p₁ +
        conformalDist ρ₂ p₁ p₂ + conformalDist ρ₂ p₂ (counterexampleW R) := by
    have hfin1 := (conformalEDist_lt_top ρ₂ (counterexampleZ R) p₁).ne
    have hfin2 := (conformalEDist_lt_top ρ₂ p₁ p₂).ne
    have hfin3 := (conformalEDist_lt_top ρ₂ p₂ (counterexampleW R)).ne
    have h3 : conformalEDist ρ₂ (counterexampleZ R) (counterexampleW R) ≤
        conformalEDist ρ₂ (counterexampleZ R) p₁ +
          conformalEDist ρ₂ p₁ p₂ + conformalEDist ρ₂ p₂ (counterexampleW R) := by
      rw [add_assoc]
      exact (conformalEDist_triangle hρ₂_cont hρ₂_nn (counterexampleZ R) p₁
        (counterexampleW R)).trans (add_le_add_right
          (conformalEDist_triangle hρ₂_cont hρ₂_nn p₁ p₂ (counterexampleW R))
          (conformalEDist ρ₂ (counterexampleZ R) p₁))
    have htoR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩) h3
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
      ENNReal.toReal_add hfin1 hfin2] at htoR
  have hd1 : conformalDist ρ₂ (counterexampleZ R) p₁ ≤ (yR ^ 2 - η ^ 2) / 2 := by
    rw [UpperHalfPlane.ext_re_im (a := counterexampleZ R)
      (b := UpperHalfPlane.mk ⟨xR, yR⟩ hyR_pos) rfl rfl]
    have h := conformalDist_vertical_segment_le xR yR η hyR_pos hη_pos
    rwa [abs_of_nonpos (sub_nonpos.mpr (by nlinarith)), neg_sub] at h
  have hd3 : conformalDist ρ₂ p₂ (counterexampleW R) ≤ (yR ^ 2 - η ^ 2) / 2 := by
    rw [UpperHalfPlane.ext_re_im (a := counterexampleW R)
      (b := UpperHalfPlane.mk ⟨-xR, yR⟩ hyR_pos)
      (counterexampleW_re_eq_neg R) (counterexampleW_im_eq R)]
    have h := conformalDist_vertical_segment_le (-xR) η yR hη_pos hyR_pos
    rwa [abs_of_nonneg (sub_nonneg.mpr (by nlinarith))] at h
  have hxR_lt_one : |xR| < 1 := by
    have hcirc := counterexampleZ_on_unit_circle R
    exact abs_lt.mpr ⟨by nlinarith [sq_pos_of_pos hyR_pos], by nlinarith [sq_pos_of_pos hyR_pos]⟩
  have hd2 : conformalDist ρ₂ p₁ p₂ ≤ 2 * η := by
    have h := conformalDist_horizontal_segment_le xR (-xR) η hη_pos
    rw [show |-xR - xR| = 2 * |xR| by
      rw [show -xR - xR = -(2 * xR) by ring, abs_neg, abs_mul, abs_two]] at h
    exact h.trans (by nlinarith)
  have hyR_sq : yR ^ 2 = 4 * Real.exp (2 * R) / (Real.exp (2 * R) + 1) ^ 2 := by
    change (2 * Real.exp R / (Real.exp (2 * R) + 1)) ^ 2 =
      4 * Real.exp (2 * R) / (Real.exp (2 * R) + 1) ^ 2
    rw [div_pow, mul_pow, show Real.exp R ^ 2 = Real.exp (2 * R) by rw [two_mul, Real.exp_add, sq]]
    ring
  have hη_bound : 2 * η ≤ 2 / (Real.exp (2 * R) + 1) ^ 2 := by
    have h1 : η ≤ ((Real.exp (2 * R) + 1) ^ 2)⁻¹ := min_le_right _ _
    rw [inv_eq_one_div] at h1
    linarith [show 2 * (1 / (Real.exp (2 * R) + 1) ^ 2) = 2 / (Real.exp (2 * R) + 1) ^ 2 by ring]
  have hden_pos : 0 < Real.exp (2 * R) + 1 := by positivity
  calc conformalDist ρ₂ (counterexampleZ R) (counterexampleW R)
      ≤ (yR ^ 2 - η ^ 2) / 2 + 2 * η + (yR ^ 2 - η ^ 2) / 2 := by linarith
    _ ≤ yR ^ 2 + 2 * η := by linarith [sq_nonneg η]
    _ ≤ 4 * Real.exp (2 * R) / (Real.exp (2 * R) + 1) ^ 2 + 2 / (Real.exp (2 * R) + 1) ^ 2 := by
        linarith
    _ ≤ 4 / (Real.exp (2 * R) + 1) := by
        rw [← add_div, div_le_div_iff₀ (pow_pos hden_pos 2) hden_pos]; nlinarith

/-! ### Failure of Uniformity for $X_2$ (`not_isUniformMetricSpace_upperHalfPlane_two`) -/

private lemma continuous_toX_two :
    let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
    Continuous (ConformalDeformation.toX :
      ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2) →
        UpperHalfPlane) := by
  let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
  let ρ₂ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  have hρ₂ := isConformalWeight_busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  rw [Metric.continuous_iff]; intro x ε hε
  obtain ⟨r₀, hr₀, c, hc, hball⟩ := hρ₂.2.2 (ConformalDeformation.toX x)
  let r := min r₀ (ε / 2); have hr_pos : 0 < r := lt_min hr₀ (half_pos hε)
  refine ⟨c * r, mul_pos hc hr_pos, fun y hy ↦ ?_⟩
  change conformalDist ρ₂ (ConformalDeformation.toX y) (ConformalDeformation.toX x) < c * r at hy
  rw [conformalDist_def, conformalEDist_comm] at hy; by_contra! hge
  change ε ≤ dist (ConformalDeformation.toX y) (ConformalDeformation.toX x) at hge
  have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ₂ _ _).ne
    (conformalEDist_ge_of_not_mem_closedBall (y := ConformalDeformation.toX y) hρ₂ hr_pos hc
      (fun z hz ↦ hball z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz))
      (by rw [dist_comm]; exact (min_le_right r₀ (ε / 2)).trans (by linarith)))
  rw [ENNReal.toReal_ofReal (mul_nonneg hc.le hr_pos.le)] at htoR; linarith

/-- On the $\epsilon = 2$ conformal deformation $X_2$ of `UpperHalfPlane`, the completion boundary
distance satisfies $\delta_2(\mathrm{ofX}\; z) \le \frac{1}{2} (\mathrm{Im}(z))^2$. -/
theorem boundaryDistCompletion_upperHalfPlane_two_le (z : UpperHalfPlane) :
    @boundaryDistCompletion
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2))
      (ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2)
      (ConformalDeformation.ofX z) ≤ (1 / 2) * z.im ^ 2 := by
  let ρ₂ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
  let p : ℕ → ConformalDeformation ρ₂ := fun n ↦
    ConformalDeformation.ofX
      (UpperHalfPlane.mk ⟨z.re, z.im / 2 ^ (n + 1)⟩ (div_pos z.im_pos (by positivity)))
  have hstep : ∀ n : ℕ, dist (p n) (p (n + 1)) ≤ (z.im ^ 2 / 8) * (1 / 4 : ℝ) ^ n := fun n ↦ by
    dsimp only [p]
    change conformalDist ρ₂
      (UpperHalfPlane.mk ⟨z.re, z.im / 2 ^ (n + 1)⟩ (div_pos z.im_pos (by positivity)))
      (UpperHalfPlane.mk ⟨z.re, z.im / 2 ^ (n + 2)⟩ (div_pos z.im_pos (by positivity))) ≤
      (z.im ^ 2 / 8) * (1 / 4 : ℝ) ^ n
    refine (conformalDist_vertical_segment_le z.re (z.im / 2 ^ (n + 1)) (z.im / 2 ^ (n + 2))
      (div_pos z.im_pos (by positivity)) (div_pos z.im_pos (by positivity))).trans ?_
    have hle : z.im / 2 ^ (n + 2) ≤ z.im / 2 ^ (n + 1) :=
      div_le_div_of_nonneg_left z.im_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (n + 1)))
    rw [abs_of_nonpos (sub_nonpos.mpr (by nlinarith [div_pos z.im_pos (by positivity :
      (0 : ℝ) < 2 ^ (n + 2))])), neg_sub,
      div_pow, div_pow, pow_succ (2 : ℝ) (n + 1), pow_succ (2 : ℝ) n, one_div_pow 4 n]
    have hpow : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    field_simp [(by positivity : (4 : ℝ) ^ n ≠ 0)]; rw [hpow]; nlinarith [sq_nonneg z.im]
  have hcauchy : CauchySeq p :=
    cauchySeq_of_le_geometric (1 / 4 : ℝ) (z.im ^ 2 / 8) (by norm_num) hstep
  have hcauchy_emb : CauchySeq (completionEmbed (ConformalDeformation ρ₂) ∘ p) := by
    rw [Metric.cauchySeq_iff] at hcauchy ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [Function.comp_apply, completionEmbed_dist] using hN m hm n hn
  obtain ⟨ζ, hζ⟩ := cauchySeq_tendsto_of_complete hcauchy_emb
  have hζ_notMem : ζ ∈ (Set.range (completionEmbed (ConformalDeformation ρ₂)))ᶜ := by
    rintro ⟨w, rfl⟩
    have hconv_w : Tendsto p atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop] at hζ ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hζ ε hε
      exact ⟨N, fun n hn ↦ by simpa only [Function.comp_apply, completionEmbed_dist] using hN n hn⟩
    have hconv_im : Tendsto (fun n : ℕ ↦ (ConformalDeformation.toX (p n)).im)
        atTop (𝓝 (ConformalDeformation.toX w).im) :=
      ((UpperHalfPlane.continuous_im.comp continuous_toX_two).tendsto w).comp hconv_w
    have hconv_zero : Tendsto (fun n : ℕ ↦ z.im / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, one_div, inv_pow] using h1
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hpow
    exact (ConformalDeformation.toX w).im_ne_zero (tendsto_nhds_unique hconv_im hconv_zero)
  have hdist_le :
      dist (completionEmbed (ConformalDeformation ρ₂) (ConformalDeformation.ofX z)) ζ ≤
        (1 / 2) * z.im ^ 2 := by
    refine le_of_tendsto (tendsto_const_nhds.dist hζ)
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
    rw [Function.comp_apply, completionEmbed_dist]
    dsimp only [p]
    change conformalDist ρ₂ z
      (UpperHalfPlane.mk ⟨z.re, z.im / 2 ^ (n + 1)⟩ (div_pos z.im_pos (by positivity))) ≤
      (1 / 2) * z.im ^ 2
    have hle : z.im / 2 ^ (n + 1) ≤ z.im := div_le_self z.im_pos.le (one_le_pow₀ (by norm_num))
    refine (conformalDist_vertical_segment_le z.re z.im (z.im / 2 ^ (n + 1))
      z.im_pos (div_pos z.im_pos (by positivity))).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (by nlinarith [div_pos z.im_pos (by positivity :
      (0 : ℝ) < 2 ^ (n + 1))])), neg_sub]
    linarith [sq_nonneg (z.im / 2 ^ (n + 1))]
  rw [boundaryDistCompletion_def, Metric.boundaryDist_def]
  exact (Metric.infDist_le_dist_of_mem hζ_notMem).trans hdist_le

private lemma conformalDist_ge_im_sq_mul_dist
    {p q : UpperHalfPlane} {δ : ℝ} (hd_lt : dist p q < δ) :
    p.im ^ 2 * Real.exp (-2 * δ) * dist p q ≤
      conformalDist (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2) p q := by
  let ρ₂ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  have hρ₂ := isConformalWeight_busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hd0 | hd_pos
  · rw [← hd0, mul_zero]; exact conformalDist_nonneg _ _ _
  · have hc_pos : 0 < p.im ^ 2 * Real.exp (-2 * δ) :=
      mul_pos (sq_pos_of_pos p.im_pos) (Real.exp_pos _)
    have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ₂ p q).ne
      (conformalEDist_ge_of_not_mem_closedBall hρ₂ hd_pos hc_pos
        (fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_comm] at hz
          rw [busemannDensity_upperHalfPlaneInfty_two]
          have him_z : p.im / Real.exp δ ≤ z.im :=
            (div_le_div_of_nonneg_left p.im_pos.le (Real.exp_pos _)
              (Real.exp_le_exp.mpr (hz.trans hd_lt.le))).trans
              (UpperHalfPlane.im_div_exp_dist_le p z)
          rw [show p.im ^ 2 * Real.exp (-2 * δ) = (p.im / Real.exp δ) ^ 2 by
            rw [div_pow, ← Real.exp_nat_mul, show -2 * δ = -((2 : ℕ) * δ) by push_cast; ring,
              Real.exp_neg, div_eq_mul_inv]]
          nlinarith [div_pos p.im_pos (Real.exp_pos δ)])
        le_rfl)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc_pos.le dist_nonneg)] at htoR

private lemma curveLength_two_ge_mesh_bound
    {γ₀ : ℝ → ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)}
    {a b : ℝ} (hab : a ≤ b) (L k : ℝ) (hk : 0 < k)
    (hcont : @ContinuousOn ℝ
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)) _
      (ConformalDeformation.instMetricSpaceBusemann
        UpperHalfPlane.I upperHalfPlaneInfty 2).toUniformSpace.toTopologicalSpace
      γ₀ (Icc a b))
    (hrect : @IsRectifiableOn
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2))
      (ConformalDeformation.instMetricSpaceBusemann
        UpperHalfPlane.I upperHalfPlaneInfty 2).toPseudoMetricSpace
      γ₀ a b)
    (hmesh : ∀ (δ : ℝ), 0 < δ → ∀ (m : ℕ) (w : ℕ → ℝ),
      Monotone w → w 0 = a → w m = b → (∀ j ≤ m, w j ∈ Icc a b) →
      (∀ j < m, dist (ConformalDeformation.toX (γ₀ (w j)))
        (ConformalDeformation.toX (γ₀ (w (j + 1)))) < δ) →
      L ≤ Real.exp (k * δ) *
        ∑ j ∈ Finset.range m,
          @dist (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2))
            (ConformalDeformation.instMetricSpaceBusemann
              UpperHalfPlane.I upperHalfPlaneInfty 2).toDist (γ₀ (w (j + 1))) (γ₀ (w j))) :
    let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
    L ≤ curveLength γ₀ a b := by
  let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
  let γ : ℝ → UpperHalfPlane := fun t ↦ ConformalDeformation.toX (γ₀ t)
  have hγ_cont : ContinuousOn γ (Icc a b) := continuous_toX_two.comp_continuousOn hcont
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M : ℝ := |L| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := Real.log (1 + ε / (2 * M)) / k
  have hδ_pos : 0 < δ :=
    div_pos (Real.log_pos (lt_add_of_pos_right (1 : ℝ)
      (div_pos hε (mul_pos zero_lt_two hM_pos)))) hk
  obtain ⟨η, hη_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont) δ hδ_pos
  obtain ⟨m, w, hw_mono, hw0, hwm, hw_mem, hw_mesh, _⟩ :=
    exists_mesh_refinement γ hη_pos 1 (fun i ↦ if i = 0 then a else b)
      (fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact hab
        · omega
        · exact le_rfl)
      (fun i _ ↦ by
        split_ifs
        · exact left_mem_Icc.mpr hab
        · exact right_mem_Icc.mpr hab)
  have hw0_eq : w 0 = a := by simpa using hw0
  have hwm_eq : w m = b := by simpa using hwm
  have hstep_d : ∀ j < m, dist (γ (w j)) (γ (w (j + 1))) < δ := fun j hj ↦ by
    rw [dist_comm]
    refine hunif (w (j + 1)) (hw_mem (j + 1) hj) (w j) (hw_mem j hj.le) ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hw_mono (Nat.le_succ j)))]
    exact hw_mesh j hj
  have hsum_d : (∑ j ∈ Finset.range m, dist (γ₀ (w (j + 1))) (γ₀ (w j))) ≤
      curveLength γ₀ a b := by
    have hed_le : (∑ j ∈ Finset.range m, edist (γ₀ (w (j + 1))) (γ₀ (w j))) ≤
        eVariationOn γ₀ (Icc a b) := by
      have hed_eq : (∑ j ∈ Finset.range m, edist (γ₀ (w (j + 1))) (γ₀ (w j))) =
          ∑ j ∈ Finset.range m, edist (γ₀ (w (min (j + 1) m))) (γ₀ (w (min j m))) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj_lt := Finset.mem_range.mp hj
          simp only [Nat.min_eq_left (Nat.succ_le_of_lt hj_lt), Nat.min_eq_left hj_lt.le]
      rw [hed_eq, eVariationOn]
      exact le_iSup_of_le ⟨m, ⟨fun i ↦ w (min i m), fun _ _ hij ↦ hw_mono (min_le_min_right m hij),
        fun i ↦ hw_mem (min i m) (Nat.min_le_right i m)⟩⟩ le_rfl
    have htoR := ENNReal.toReal_mono (isRectifiableOn_iff.mp hrect) hed_le
    rwa [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _, ← curveLength_def] at htoR
  have hexp_le : Real.exp (k * δ) ≤ 1 + ε / (2 * M) := by
    rw [show k * δ = Real.log (1 + ε / (2 * M)) from mul_div_cancel₀ _ hk.ne',
      Real.exp_log (by positivity)]
  have htot : L ≤ (1 + ε / (2 * M)) * curveLength γ₀ a b :=
    (hmesh δ hδ_pos m w hw_mono hw0_eq hwm_eq hw_mem hstep_d).trans
      ((mul_le_mul_of_nonneg_left hsum_d (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hexp_le (curveLength_nonneg _ _ _)))
  by_cases hcl : curveLength γ₀ a b ≤ M
  · have hmul : (ε / (2 * M)) * curveLength γ₀ a b ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hcl (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
    linarith
  · push Not at hcl; dsimp [M] at hcl; linarith [le_abs_self L]

private lemma curveLength_two_ge_half_sq_im_sub
    {γ₀ : ℝ → ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)}
    {a b : ℝ} (hab : a ≤ b)
    (hcont : @ContinuousOn ℝ
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)) _
      (ConformalDeformation.instMetricSpaceBusemann
        UpperHalfPlane.I upperHalfPlaneInfty 2).toUniformSpace.toTopologicalSpace
      γ₀ (Icc a b))
    (hrect : @IsRectifiableOn
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2))
      (ConformalDeformation.instMetricSpaceBusemann
        UpperHalfPlane.I upperHalfPlaneInfty 2).toPseudoMetricSpace
      γ₀ a b) :
    let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
    let γ : ℝ → UpperHalfPlane := fun t ↦ ConformalDeformation.toX (γ₀ t)
    |(γ b).im ^ 2 - (γ a).im ^ 2| / 2 ≤ curveLength γ₀ a b := by
  let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
  let γ : ℝ → UpperHalfPlane := fun t ↦ ConformalDeformation.toX (γ₀ t)
  refine curveLength_two_ge_mesh_bound hab _ 4 (by norm_num) hcont hrect
    fun δ hδ m w _ hw0 hwm _ hstep_d ↦ ?_
  have hsum_lhs : |(γ b).im ^ 2 - (γ a).im ^ 2| / 2 ≤
      ∑ j ∈ Finset.range m, |(γ (w (j + 1))).im ^ 2 - (γ (w j)).im ^ 2| / 2 := by
    rw [← hw0, ← hwm, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    rw [← Finset.sum_range_sub (fun j ↦ (γ (w j)).im ^ 2) m]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Finset.mul_sum]
  refine hsum_lhs.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_lt := Finset.mem_range.mp hj
  let d_j : ℝ := dist (γ (w j)) (γ (w (j + 1)))
  have hd_j_lt : d_j < δ := hstep_d j hj_lt
  let y_j : ℝ := (γ (w j)).im
  let y_j1 : ℝ := (γ (w (j + 1))).im
  have hyj_pos : 0 < y_j := (γ (w j)).im_pos
  have him_hi : y_j1 ≤ y_j * Real.exp d_j := by
    simpa only [dist_comm] using UpperHalfPlane.im_le_im_mul_exp_dist (γ (w (j + 1))) (γ (w j))
  have him_lo : y_j / Real.exp d_j ≤ y_j1 :=
    UpperHalfPlane.im_div_exp_dist_le (γ (w j)) (γ (w (j + 1)))
  have hdiff_im : |y_j1 - y_j| ≤ y_j * (Real.exp d_j - 1) := by
    rw [abs_le]; refine ⟨?_, by linarith⟩
    have h1 : y_j ≤ y_j1 * Real.exp d_j := (div_le_iff₀ (Real.exp_pos d_j)).mp him_lo
    have hexp_ge : 1 ≤ Real.exp d_j := Real.one_le_exp dist_nonneg
    nlinarith
  have hsq_diff : |y_j1 ^ 2 - y_j ^ 2| / 2 ≤ y_j ^ 2 * ((Real.exp (2 * d_j) - 1) / 2) := by
    have hsum_pos : 0 < y_j1 + y_j := add_pos (γ (w (j + 1))).im_pos hyj_pos
    rw [show y_j1 ^ 2 - y_j ^ 2 = (y_j1 - y_j) * (y_j1 + y_j) by ring, abs_mul,
      abs_of_pos hsum_pos]
    have hnn1 : 0 ≤ y_j * (Real.exp d_j - 1) :=
      mul_nonneg hyj_pos.le (sub_nonneg.mpr (Real.one_le_exp dist_nonneg))
    have hsum_nn : 0 ≤ y_j1 + y_j := hsum_pos.le
    have hsum_le : y_j1 + y_j ≤ y_j * (Real.exp d_j + 1) := by linarith
    calc |y_j1 - y_j| * (y_j1 + y_j) / 2
        ≤ (y_j * (Real.exp d_j - 1)) * (y_j * (Real.exp d_j + 1)) / 2 := by nlinarith
      _ = y_j ^ 2 * ((Real.exp (2 * d_j) - 1) / 2) := by
          rw [show Real.exp (2 * d_j) = Real.exp d_j ^ 2 by rw [two_mul, Real.exp_add, sq]]; ring
  have hexp_linear : (Real.exp (2 * d_j) - 1) / 2 ≤ Real.exp (2 * δ) * d_j := by
    have h1 : Real.exp (2 * d_j) - 1 = Real.exp (2 * d_j) * (1 - Real.exp (-(2 * d_j))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : 1 - Real.exp (-(2 * d_j)) ≤ 2 * d_j := by linarith [Real.add_one_le_exp (-(2 * d_j))]
    have h3 : Real.exp (2 * d_j) ≤ Real.exp (2 * δ) := Real.exp_le_exp.mpr (by linarith)
    rw [h1]; nlinarith [Real.exp_pos (2 * d_j), (dist_nonneg : 0 ≤ d_j)]
  have hconf := conformalDist_ge_im_sq_mul_dist hd_j_lt
  rw [dist_comm]
  change |y_j1 ^ 2 - y_j ^ 2| / 2 ≤
    Real.exp (4 * δ) * conformalDist _ (γ (w j)) (γ (w (j + 1)))
  have hcombine : y_j ^ 2 * (Real.exp (2 * δ) * d_j) =
      Real.exp (4 * δ) * (y_j ^ 2 * Real.exp (-2 * δ) * d_j) := by
    rw [show Real.exp (2 * δ) = Real.exp (4 * δ) * Real.exp (-2 * δ) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  exact hsq_diff.trans ((mul_le_mul_of_nonneg_left hexp_linear (sq_nonneg y_j)).trans
    (hcombine ▸ mul_le_mul_of_nonneg_left hconf (Real.exp_pos _).le))

private lemma curveLength_two_ge_im_mul_re_sub
    {γ₀ : ℝ → ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)}
    {a b h : ℝ} (hab : a ≤ b) (hh : 0 < h)
    (hcont : @ContinuousOn ℝ
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2)) _
      (ConformalDeformation.instMetricSpaceBusemann
        UpperHalfPlane.I upperHalfPlaneInfty 2).toUniformSpace.toTopologicalSpace
      γ₀ (Icc a b))
    (hrect : @IsRectifiableOn
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2))
      (ConformalDeformation.instMetricSpaceBusemann
        UpperHalfPlane.I upperHalfPlaneInfty 2).toPseudoMetricSpace
      γ₀ a b)
    (him_ge : ∀ t ∈ Icc a b, h ≤ (ConformalDeformation.toX (γ₀ t)).im) :
    let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
    let γ : ℝ → UpperHalfPlane := fun t ↦ ConformalDeformation.toX (γ₀ t)
    h * |(γ b).re - (γ a).re| ≤ curveLength γ₀ a b := by
  let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
  let γ : ℝ → UpperHalfPlane := fun t ↦ ConformalDeformation.toX (γ₀ t)
  refine curveLength_two_ge_mesh_bound hab _ 3 (by norm_num) hcont hrect
    fun δ hδ m w _ hw0 hwm hw_mem hstep_d ↦ ?_
  have hsum_lhs : h * |(γ b).re - (γ a).re| ≤
      ∑ j ∈ Finset.range m, h * |(γ (w (j + 1))).re - (γ (w j)).re| := by
    rw [← Finset.mul_sum, ← hw0, ← hwm]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    rw [← Finset.sum_range_sub (fun j ↦ (γ (w j)).re) m]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [Finset.mul_sum]
  refine hsum_lhs.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_lt := Finset.mem_range.mp hj
  let d_j : ℝ := dist (γ (w j)) (γ (w (j + 1)))
  have hd_j_lt : d_j < δ := hstep_d j hj_lt
  let y_j : ℝ := (γ (w j)).im
  have hyj_ge : h ≤ y_j := him_ge (w j) (hw_mem j hj_lt.le)
  have hre_le_cdist : |(γ (w (j + 1))).re - (γ (w j)).re| ≤
      dist (γ (w (j + 1)) : ℂ) (γ (w j) : ℂ) := by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg ((γ (w (j + 1))).im - (γ (w j)).im)])
  have hcdist_le : dist (γ (w (j + 1)) : ℂ) (γ (w j) : ℂ) ≤ y_j * (Real.exp d_j - 1) := by
    simpa only [dist_comm] using UpperHalfPlane.dist_coe_le (γ (w (j + 1))) (γ (w j))
  have hexp_linear : Real.exp d_j - 1 ≤ Real.exp δ * d_j := by
    have h1 : Real.exp d_j - 1 = Real.exp d_j * (1 - Real.exp (-d_j)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : 1 - Real.exp (-d_j) ≤ d_j := by linarith [Real.add_one_le_exp (-d_j)]
    have h3 : Real.exp d_j ≤ Real.exp δ := Real.exp_le_exp.mpr hd_j_lt.le
    rw [h1]; nlinarith [Real.exp_pos d_j, (dist_nonneg : 0 ≤ d_j)]
  have hconf := conformalDist_ge_im_sq_mul_dist hd_j_lt
  rw [dist_comm]
  change h * |(γ (w (j + 1))).re - (γ (w j)).re| ≤
    Real.exp (3 * δ) * conformalDist _ (γ (w j)) (γ (w (j + 1)))
  have hcombine : y_j ^ 2 * (Real.exp δ * d_j) =
      Real.exp (3 * δ) * (y_j ^ 2 * Real.exp (-2 * δ) * d_j) := by
    rw [show Real.exp δ = Real.exp (3 * δ) * Real.exp (-2 * δ) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  calc h * |(γ (w (j + 1))).re - (γ (w j)).re|
      ≤ y_j * (y_j * (Real.exp d_j - 1)) :=
        mul_le_mul hyj_ge (hre_le_cdist.trans hcdist_le)
          (abs_nonneg _) (lt_of_lt_of_le hh hyj_ge).le
    _ = y_j ^ 2 * (Real.exp d_j - 1) := by ring
    _ ≤ y_j ^ 2 * (Real.exp δ * d_j) := mul_le_mul_of_nonneg_left hexp_linear (sq_nonneg y_j)
    _ = Real.exp (3 * δ) * (y_j ^ 2 * Real.exp (-2 * δ) * d_j) := hcombine
    _ ≤ Real.exp (3 * δ) * conformalDist _ (γ (w j)) (γ (w (j + 1))) :=
        mul_le_mul_of_nonneg_left hconf (Real.exp_pos _).le

/-- **Main Section 5 counterexample (`\label{allu_jose_004_026}`, lines 849–902)**: for every
$A \in \mathbb{R}$, the $\epsilon = 2$ Busemann conformal deformation of `UpperHalfPlane` is not
an $A$-uniform metric space. -/
theorem not_isUniformMetricSpace_upperHalfPlane_two (A : ℝ) :
    ¬ @IsUniformMetricSpace
      (ConformalDeformation (busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2))
      (ConformalDeformation.instMetricSpaceBusemann
        UpperHalfPlane.I upperHalfPlaneInfty 2) A := by
  let _ := ConformalDeformation.instMetricSpaceBusemann UpperHalfPlane.I upperHalfPlaneInfty 2
  let ρ₂ := busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  have hρ₂ := isConformalWeight_busemannDensity UpperHalfPlane.I upperHalfPlaneInfty 2
  intro hUnif
  obtain ⟨_, _, hA1, hunif_curve⟩ := isUniformMetricSpace_iff.mp hUnif
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  let R : ℝ := max 1 (Real.log (4 * A * Real.sqrt (A + 1) + 1))
  have hR1 : 1 ≤ R := le_max_left 1 _
  let zR : UpperHalfPlane := counterexampleZ R
  let wR : UpperHalfPlane := counterexampleW R
  obtain ⟨γ₀, hγ₀⟩ := hunif_curve (ConformalDeformation.ofX zR) (ConformalDeformation.ofX wR)
  obtain ⟨_, hγ₀_join, hγ₀_rect, hγ₀_len, hγ₀_cone⟩ := isUniformCurveInSpace_iff.mp hγ₀
  let γ : ℝ → UpperHalfPlane := fun t ↦ ConformalDeformation.toX (γ₀ t)
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (ConformalDeformation.homeomorphOfIsLengthSpace hρ₂).symm.continuous.comp_continuousOn
      hγ₀_join.continuousOn
  obtain ⟨tmin, htmin_mem, htmin_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (UpperHalfPlane.continuous_im.continuousOn.comp hγ_cont (mapsTo_image γ _))
  let h : ℝ := (γ tmin).im
  have hh_pos : 0 < h := (γ tmin).im_pos
  have hh_le_all : ∀ t ∈ Icc (0 : ℝ) 1, h ≤ (γ t).im := fun t ht ↦ htmin_min ht
  let yR : ℝ := zR.im
  have hyR_pos : 0 < yR := zR.im_pos
  have hγ0_eq : γ 0 = zR := congrArg ConformalDeformation.toX hγ₀_join.source
  have hγ1_eq : γ 1 = wR := congrArg ConformalDeformation.toX hγ₀_join.target
  have hh_le_yR : h ≤ yR := by
    have := hh_le_all 0 (left_mem_Icc.mpr zero_le_one); rwa [hγ0_eq] at this
  have hdrop1 : (yR ^ 2 - h ^ 2) / 2 ≤ curveLength γ₀ 0 tmin := by
    have h1 := curveLength_two_ge_half_sq_im_sub htmin_mem.1
      (hγ₀_join.continuousOn.mono (Icc_subset_Icc le_rfl htmin_mem.2))
      (hγ₀_rect.mono le_rfl htmin_mem.2)
    change |(γ tmin).im ^ 2 - (γ 0).im ^ 2| / 2 ≤ curveLength γ₀ 0 tmin at h1
    rw [hγ0_eq] at h1
    rwa [abs_of_nonpos (sub_nonpos.mpr (by nlinarith)), neg_sub] at h1
  have hdrop2 : (yR ^ 2 - h ^ 2) / 2 ≤ curveLength γ₀ tmin 1 := by
    have h2 := curveLength_two_ge_half_sq_im_sub htmin_mem.2
      (hγ₀_join.continuousOn.mono (Icc_subset_Icc htmin_mem.1 le_rfl))
      (hγ₀_rect.mono htmin_mem.1 le_rfl)
    change |(γ 1).im ^ 2 - (γ tmin).im ^ 2| / 2 ≤ curveLength γ₀ tmin 1 at h2
    rw [hγ1_eq, counterexampleW_im_eq R] at h2
    rwa [abs_of_nonneg (sub_nonneg.mpr (by nlinarith))] at h2
  have hcone_tmin : (yR ^ 2 - h ^ 2) / 2 ≤ (A / 2) * h ^ 2 := by
    have hmin_le : (yR ^ 2 - h ^ 2) / 2 ≤
        min (curveLength γ₀ 0 tmin) (curveLength γ₀ tmin 1) := le_min hdrop1 hdrop2
    have hbd : boundaryDistCompletion (γ₀ tmin) ≤ (1 / 2) * h ^ 2 :=
      boundaryDistCompletion_upperHalfPlane_two_le (γ tmin)
    have hcone := hγ₀_cone tmin htmin_mem
    have hmul := mul_le_mul_of_nonneg_left hbd hA_pos.le
    linarith [show A * ((1 / 2) * h ^ 2) = (A / 2) * h ^ 2 by ring]
  have hh_ge_yR : yR / Real.sqrt (A + 1) ≤ h := by
    have hA1_pos : 0 < A + 1 := by linarith
    have hdiv : (yR / Real.sqrt (A + 1)) ^ 2 ≤ h ^ 2 := by
      rw [div_pow, Real.sq_sqrt hA1_pos.le, div_le_iff₀ hA1_pos]; linarith
    nlinarith [div_pos hyR_pos (Real.sqrt_pos.mpr hA1_pos)]
  have hyR_ge_exp : Real.exp (-R) ≤ yR := by
    change Real.exp (-R) ≤ 2 * Real.exp R / (Real.exp (2 * R) + 1)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos R) (by positivity),
      show Real.exp (2 * R) = Real.exp R ^ 2 by rw [two_mul, Real.exp_add, sq]]
    have he1 : 1 ≤ Real.exp R := Real.one_le_exp (by linarith)
    nlinarith [Real.exp_pos R]
  have hh_ge_exp : Real.exp (-R) / Real.sqrt (A + 1) ≤ h :=
    (div_le_div_of_nonneg_right hyR_ge_exp (Real.sqrt_nonneg _)).trans hh_ge_yR
  have hre_diff_ge : 1 ≤ |wR.re - zR.re| := by
    rw [show wR.re - zR.re = -(2 * ((Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1))) by
      rw [counterexampleW_re_eq_neg R]
      change -((Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1)) -
        (Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1) = _; ring, abs_neg]
    have he2R : 3 ≤ Real.exp (2 * R) := by
      have hexp2 : Real.exp 2 ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
      nlinarith
    rw [abs_of_nonneg (mul_nonneg zero_le_two (div_nonneg (by linarith) (by positivity))),
      ← div_le_iff₀' zero_lt_two, le_div_iff₀ (by positivity)]
    linarith
  have hlen_lower : Real.exp (-R) / Real.sqrt (A + 1) ≤ curveLength γ₀ 0 1 := by
    have hhor := curveLength_two_ge_im_mul_re_sub zero_le_one hh_pos hγ₀_join.continuousOn hγ₀_rect
      hh_le_all
    change h * |(γ 1).re - (γ 0).re| ≤ curveLength γ₀ 0 1 at hhor
    rw [hγ0_eq, hγ1_eq] at hhor
    calc Real.exp (-R) / Real.sqrt (A + 1)
        ≤ h * 1 := hh_ge_exp.trans_eq (mul_one h).symm
      _ ≤ h * |wR.re - zR.re| := mul_le_mul_of_nonneg_left hre_diff_ge hh_pos.le
      _ ≤ curveLength γ₀ 0 1 := hhor
  have hlen_upper : curveLength γ₀ 0 1 ≤ 4 * A * Real.exp (-2 * R) := by
    have hd_bound :
        dist (ConformalDeformation.ofX (ρ := ρ₂) zR) (ConformalDeformation.ofX (ρ := ρ₂) wR) ≤
          4 / (Real.exp (2 * R) + 1) := by
      change conformalDist ρ₂ zR wR ≤ _
      exact conformalDist_counterexampleZ_counterexampleW_le R
    have h1 : 4 / (Real.exp (2 * R) + 1) ≤ 4 * Real.exp (-2 * R) := by
      rw [show -2 * R = -(2 * R) by ring, Real.exp_neg, div_le_iff₀ (by positivity)]
      field_simp [Real.exp_ne_zero (2 * R)]; linarith [Real.exp_pos (2 * R)]
    calc curveLength γ₀ 0 1
        ≤ A * dist (ConformalDeformation.ofX (ρ := ρ₂) zR)
            (ConformalDeformation.ofX (ρ := ρ₂) wR) := hγ₀_len
      _ ≤ A * (4 / (Real.exp (2 * R) + 1)) := mul_le_mul_of_nonneg_left hd_bound hA_pos.le
      _ ≤ A * (4 * Real.exp (-2 * R)) := mul_le_mul_of_nonneg_left h1 hA_pos.le
      _ = 4 * A * Real.exp (-2 * R) := by ring
  have hcontra_exp : Real.exp R ≤ 4 * A * Real.sqrt (A + 1) := by
    have hmul := mul_le_mul_of_nonneg_left (hlen_lower.trans hlen_upper)
      (mul_nonneg (Real.exp_pos (2 * R)).le (Real.sqrt_nonneg (A + 1)))
    have hlhs : Real.exp (2 * R) * Real.sqrt (A + 1) * (Real.exp (-R) / Real.sqrt (A + 1)) =
        Real.exp R := by
      have hsq_ne : Real.sqrt (A + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      calc Real.exp (2 * R) * Real.sqrt (A + 1) * (Real.exp (-R) / Real.sqrt (A + 1))
          = (Real.exp (2 * R) * Real.exp (-R)) * (Real.sqrt (A + 1) / Real.sqrt (A + 1)) := by ring
        _ = Real.exp R * 1 := by
            rw [← Real.exp_add]; rw [show 2 * R + -R = R by ring, div_self hsq_ne]
        _ = Real.exp R := mul_one _
    have hrhs : Real.exp (2 * R) * Real.sqrt (A + 1) * (4 * A * Real.exp (-2 * R)) =
        4 * A * Real.sqrt (A + 1) := by
      calc Real.exp (2 * R) * Real.sqrt (A + 1) * (4 * A * Real.exp (-2 * R))
          = (Real.exp (2 * R) * Real.exp (-2 * R)) * (4 * A * Real.sqrt (A + 1)) := by ring
        _ = 4 * A * Real.sqrt (A + 1) := by
            rw [← Real.exp_add, show 2 * R + -2 * R = 0 by ring, Real.exp_zero, one_mul]
    rwa [hlhs, hrhs] at hmul
  have hexp_gt : 4 * A * Real.sqrt (A + 1) + 1 ≤ Real.exp R :=
    ((Real.exp_log (by positivity)).symm).trans_le (Real.exp_le_exp.mpr (le_max_right 1 _))
  linarith

/-! ### Combined Rough-Similarity Counterexample -/

/-- **Section 5 Combined Rough-Similarity Counterexample** (`\label{allu_jose_004_026}`, lines
825–902 of `arXiv:2510.11114v1`): Theorem 4.1 fails when rough isometries are relaxed to rough
similarities. Specifically, for $Y = \mathbb{H}$ (`UpperHalfPlane`) and
$X = \mathrm{RescaledUpperHalfPlane}\; 2$ ($d_X = \frac{1}{2} d_{\mathbb{H}}$), both $X$ and $Y$
are proper geodesic Gromov hyperbolic spaces, $\phi = \mathrm{id} : Y \to X$ is a surjective
$(\frac{1}{2}, 0)$-rough similarity mapping $\omega = \infty \in \partial_\infty Y$ to
$\omega' = \infty \in \partial_\infty X$, both $Y$ and $X$ are $0$-roughly starlike with respect to
$\omega$ and $\omega'$, and for $\epsilon = 2$ the genuine Busemann conformal deformation $X_2$ is
$3$-uniform whereas $Y_2$ is not $A'$-uniform for any $A' \in \mathbb{R}$. -/
theorem roughSimilarity_not_preserves_isUniformMetricSpace :
    let φ : UpperHalfPlane → RescaledUpperHalfPlane 2 :=
      RescaledUpperHalfPlane.ofUpperHalfPlane (c := 2)
    let o : UpperHalfPlane := UpperHalfPlane.I
    let ω : Metric.GromovBoundary o := upperHalfPlaneInfty
    have hφ : Metric.IsRoughSimilarity φ (1 / 2) 0 := by
      simpa only [one_div] using RescaledUpperHalfPlane.isRoughSimilarity_ofUpperHalfPlane 2
    let ω' : Metric.GromovBoundary (φ o) := mapGromovBoundaryRoughSimilarity hφ o ω
    ProperSpace (RescaledUpperHalfPlane 2) ∧
      TauCeti.IsGeodesicSpace (RescaledUpperHalfPlane 2) ∧
      Metric.IsGromovHyperbolic (RescaledUpperHalfPlane 2) ∧
      ProperSpace UpperHalfPlane ∧
      TauCeti.IsGeodesicSpace UpperHalfPlane ∧
      Metric.IsGromovHyperbolic UpperHalfPlane ∧
      Metric.IsRoughSimilarity φ (1 / 2) 0 ∧
      Function.Surjective φ ∧
      IsRoughlyStarlike o 0 ω ∧
      IsRoughlyStarlike (φ o) 0 ω' ∧
      IsUniformMetricSpace (ConformalDeformation (busemannDensity (φ o) ω' 2)) 3 ∧
      ∀ A' : ℝ, ¬ IsUniformMetricSpace (ConformalDeformation (busemannDensity o ω 2)) A' := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa only [one_div] using RescaledUpperHalfPlane.isRoughSimilarity_ofUpperHalfPlane 2,
    RescaledUpperHalfPlane.ofUpperHalfPlane.surjective,
    isRoughlyStarlike_upperHalfPlaneInfty, ?_, ?_,
    not_isUniformMetricSpace_upperHalfPlane_two⟩
  · have hω' : mapGromovBoundaryRoughSimilarity
        (by simpa only [one_div] using RescaledUpperHalfPlane.isRoughSimilarity_ofUpperHalfPlane 2)
        UpperHalfPlane.I upperHalfPlaneInfty = RescaledUpperHalfPlane.infty 2 := rfl
    exact hω' ▸ RescaledUpperHalfPlane.isRoughlyStarlike_infty 2
  · have hω' : mapGromovBoundaryRoughSimilarity
        (by simpa only [one_div] using RescaledUpperHalfPlane.isRoughSimilarity_ofUpperHalfPlane 2)
        UpperHalfPlane.I upperHalfPlaneInfty = RescaledUpperHalfPlane.infty 2 := rfl
    exact hω' ▸ isUniformMetricSpace_rescaledUpperHalfPlane_two

end Papers.arxiv_2510_11114

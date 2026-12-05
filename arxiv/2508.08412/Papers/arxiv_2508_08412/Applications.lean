module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, R Mitchell Hughes, "Multiple
   Regression Analysis of Unmeasured Confounding", arXiv:2508.08412 (v1),
   https://arxiv.org/abs/2508.08412v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08412.ConfoundingIntervals
public import Papers.arxiv_2508_08412.Sharpness

/-!
# Empirical Applications and Sensitivity Verification (Section 3)

Formal verification of the mathematical bounds, confounding interval brackets, and
practical-significance contour classifications from Section 3 of Knaeble and Hughes
(`arXiv:2508.08412v1`) evaluated at the 2-decimal summary inputs reported in the text for:

1. **Smoking and birth weight** (Section 3.1, Eqs. `(\ref{app1result})`, `(\ref{highy})`,
   `(\ref{highx})`, `(\ref{contoura})`);
2. **Wind and air quality** (Section 3.2, Eqs. `(\ref{app1result2})`, `(\ref{app1result3})`,
   `(\ref{contourb})`).

The empirical values printed in Section 3 of `arXiv:2508.08412v1` were computed in R from full
floating-point dataset statistics before rounding $s, \rho, R^2_{w; x}, R^2_{w; y}$ to two decimal
places; evaluating `ciLowerBound` and `ciUpperBound` directly at those 2-decimal summary parameters
reproduces every qualitative and quantitative conclusion of Section 3 (wide sign-indeterminate
interval spanning $0$ and non-membership in the $\beta^\star = -1$ region for smoking; strictly
negative intervals inside the $\beta^\star = -0.1$ region and interval narrowing from
$(0.60, 0.45)$ to $(0.25, 0.40)$ for wind) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_08412.smoking_partialRSquared_birthweight_bound`,
  `Papers.arxiv_2508_08412.smoking_partialRSquared_smoking_bound`: exact fractional values
  `37 / 97` (`≈ 0.3814`, rounded to `0.38`) and `7 / 19` (`≈ 0.3684`, rounded to `0.37`) of the
  partial determination upper bounds in Eqs. `(\ref{highy})` and `(\ref{highx})`.
- `Papers.arxiv_2508_08412.smoking_confoundingInterval_04_04`,
  `Papers.arxiv_2508_08412.smoking_04_04_not_mem_practicalSignificanceRegion`: numerical
  bracketing at the reported 2-decimal smoking summary inputs (`-65.34 < L < -65.33`,
  `44.77 < U < 44.78`), confirming that $0$ lies strictly inside the confounding interval and
  $(0.4, 0.4)$ lies outside the $\beta^\star = -1$
  practical-significance region.
- `Papers.arxiv_2508_08412.wind_confoundingInterval_060_045`,
  `Papers.arxiv_2508_08412.wind_060_045_mem_practicalSignificanceRegion`: numerical bracketing
  at $(B_x, B_y) = (0.60, 0.45)$ (`-2.91 < L < -2.90`, `-0.44 < U < -0.43`), confirming negative
  sign identification and membership in the $\beta^\star = -0.1$
  practical-significance region.
- `Papers.arxiv_2508_08412.wind_confoundingInterval_025_040`,
  `Papers.arxiv_2508_08412.wind_025_040_mem_practicalSignificanceRegion`,
  `Papers.arxiv_2508_08412.wind_confoundingInterval_subset`: numerical bracketing at
  $(B_x, B_y) = (0.25, 0.40)$ (`-1.17 < L < -1.16`, `-0.63 < U < -0.62`), membership in the
  $\beta^\star = -0.1$ region, and inclusion of the $(0.25, 0.40)$ interval inside the
  $(0.60, 0.45)$ interval.

## Source correspondence

From `main.tex` (`arXiv:2508.08412v1`, Section 3):

- Section 3.1 (`\label{smoking}`, Eqs. `(\ref{app1result})`, `(\ref{highy})`, `(\ref{highx})`,
  `(\ref{contoura})`): `smoking_partialRSquared_birthweight_bound`,
  `smoking_partialRSquared_smoking_bound`, `smoking_confoundingInterval_04_04`,
  `smoking_04_04_not_mem_practicalSignificanceRegion`.
- Section 3.2 (`\label{wind}`, Eqs. `(\ref{app1result2})`, `(\ref{app1result3})`,
  `(\ref{contourb})`): `wind_confoundingInterval_060_045`,
  `wind_060_045_mem_practicalSignificanceRegion`, `wind_confoundingInterval_025_040`,
  `wind_025_040_mem_practicalSignificanceRegion`, `wind_confoundingInterval_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_08412

section SqrtBracketing

private lemma sqrt_lt_of_lt_sq {x b : ℝ} (hb : 0 < b) (h : x < b ^ 2) : √x < b := by
  rcases lt_or_ge x 0 with hx | hx
  · exact lt_of_le_of_lt (Real.sqrt_eq_zero_of_nonpos hx.le).le hb
  · rw [← Real.sqrt_sq hb.le]
    exact Real.sqrt_lt_sqrt hx h

private lemma lt_sqrt_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) : a < √x := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) h

end SqrtBracketing

/-! ### Section 3.1: Smoking and Birth Weight -/

section SmokingApplication

/-- Section 3.1, Eq. `(\ref{highy})`: for $R^2_{w; \mathrm{birthweight}} = 0.03$ and
$B_{\mathrm{birthweight}} = 0.4$, the partial determination upper bound equals $37 / 97 \approx
0.3814$ (reported to two decimal places as $0.38$). -/
theorem smoking_partialRSquared_birthweight_bound :
    partialRSquaredUpperBound (3 / 100) (4 / 10) = 37 / 97 ∧
      (38 / 100 : ℝ) < partialRSquaredUpperBound (3 / 100) (4 / 10) ∧
      partialRSquaredUpperBound (3 / 100) (4 / 10) < 385 / 1000 := by
  rw [partialRSquaredUpperBound_def]
  norm_num

/-- Section 3.1, Eq. `(\ref{highx})`: for $R^2_{w; \mathrm{smoking}} = 0.05$ and
$B_{\mathrm{smoking}} = 0.4$, the partial determination upper bound equals $7 / 19 \approx
0.3684$ (reported to two decimal places as $0.37$). -/
theorem smoking_partialRSquared_smoking_bound :
    partialRSquaredUpperBound (5 / 100) (4 / 10) = 7 / 19 ∧
      (365 / 1000 : ℝ) < partialRSquaredUpperBound (5 / 100) (4 / 10) ∧
      partialRSquaredUpperBound (5 / 100) (4 / 10) < 37 / 100 := by
  rw [partialRSquaredUpperBound_def]
  norm_num

/-- Section 3.1, Eq. `(\ref{app1result})`: evaluated at the reported 2-decimal summary inputs
$s = 92.75$, $\rho = -0.07$, $R^2_{w; x} = 0.05$, $R^2_{w; y} = 0.03$, and
$(B_x, B_y) = (0.4, 0.4)$, the confounding interval bounds satisfy
$-65.34 < L(0.4, 0.4) < -65.33$ and $44.77 < U(0.4, 0.4) < 44.78$, so $0$ lies strictly inside the
confounding interval and the sign of the adjusted slope is not identified. -/
theorem smoking_confoundingInterval_04_04 :
    let s : ℝ := 9275 / 100;
    let ρ : ℝ := -7 / 100;
    let r2Wx : ℝ := 5 / 100;
    let r2Wy : ℝ := 3 / 100;
    let Bx : ℝ := 4 / 10;
    let By : ℝ := 4 / 10;
    -6534 / 100 < ciLowerBound s ρ r2Wx r2Wy Bx By ∧
      ciLowerBound s ρ r2Wx r2Wy Bx By < -6533 / 100 ∧
      4477 / 100 < ciUpperBound s ρ r2Wx r2Wy Bx By ∧
      ciUpperBound s ρ r2Wx r2Wy Bx By < 4478 / 100 ∧
      (0 : ℝ) ∈ confoundingInterval s ρ r2Wx r2Wy Bx By := by
  intro s ρ r2Wx r2Wy Bx By
  have hfx : (Bx - r2Wx) / (1 - r2Wx) = 7 / 19 := by dsimp [Bx, r2Wx]; norm_num
  have hfy : (By - r2Wy) / (1 - r2Wy) = 37 / 97 := by dsimp [By, r2Wy]; norm_num
  have hprod : √(7 / 19 : ℝ) * √(37 / 97 : ℝ) = √(259 / 1843 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq_rx : (√(7 / 19 : ℝ)) ^ 2 = 7 / 19 := Real.sq_sqrt (by norm_num)
  have hry_gt : (61 / 100 : ℝ) < √(37 / 97 : ℝ) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hp_lo : (374875 / 1000000 : ℝ) < √(259 / 1843 : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hp_hi : √(259 / 1843 : ℝ) < 374877 / 1000000 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  have hnot_up : ¬ (ρ < -√(37 / 97 : ℝ) ∧
      (-ρ - √(ρ ^ 2 - (√(37 / 97 : ℝ)) ^ 2)) / √(37 / 97 : ℝ) < √(7 / 19 : ℝ)) := by
    intro h; dsimp [ρ] at h; linarith [h.1, hry_gt]
  have hnot_lo : ¬ (-ρ < -√(37 / 97 : ℝ) ∧
      (-(-ρ) - √((-ρ) ^ 2 - (√(37 / 97 : ℝ)) ^ 2)) / √(37 / 97 : ℝ) < √(7 / 19 : ℝ)) := by
    intro h; dsimp [ρ] at h; linarith [h.1, hry_gt]
  have hL : ciLowerBound s ρ r2Wx r2Wy Bx By =
      -(9275 / 100 : ℝ) * ((7 / 100 + √(259 / 1843 : ℝ)) / (12 / 19)) := by
    rw [ciLowerBound_def, ciLowerCore_def, ciUpperCore_def, hfx, hfy]
    simp only [hnot_lo, ↓reduceIte, hprod, hsq_rx]
    dsimp [s, ρ]; ring
  have hU : ciUpperBound s ρ r2Wx r2Wy Bx By =
      (9275 / 100 : ℝ) * ((-7 / 100 + √(259 / 1843 : ℝ)) / (12 / 19)) := by
    rw [ciUpperBound_def, ciUpperCore_def, hfx, hfy]
    simp only [hnot_up, ↓reduceIte, hprod, hsq_rx]
    dsimp [s, ρ]; ring
  refine ⟨by rw [hL]; linarith, by rw [hL]; linarith,
    by rw [hU]; linarith, by rw [hU]; linarith, ?_⟩
  rw [mem_confoundingInterval_iff]
  exact ⟨by rw [hL]; linarith, by rw [hU]; linarith⟩

/-- Section 3.1, Eq. `(\ref{contoura})`: $(0.4, 0.4)$ lies outside the practical-significance
region for threshold $\beta^\star = -1$ g/(cig/day). -/
theorem smoking_04_04_not_mem_practicalSignificanceRegion :
    ((4 / 10 : ℝ), (4 / 10 : ℝ)) ∉
      practicalSignificanceRegion (9275 / 100) (-7 / 100) (5 / 100) (3 / 100) (-1) := by
  rw [mem_practicalSignificanceRegion_iff]
  obtain ⟨_, hL_hi, hU_lo, _, _⟩ := smoking_confoundingInterval_04_04
  intro h
  rcases h.2.2.2.2 with hU | hL <;> linarith

end SmokingApplication

/-! ### Section 3.2: Wind and Air Quality -/

section WindApplication

/-- Section 3.2, Eq. `(\ref{app1result2})`: evaluated at the reported 2-decimal summary inputs
$s = 1.62$, $\rho = -0.48$, $R^2_{w; x} = 0.14$, $R^2_{w; y} = 0.28$, and
$(B_x, B_y) = (0.60, 0.45)$, the confounding interval bounds satisfy
$-2.91 < L(0.60, 0.45) < -2.90$ and $-0.44 < U(0.60, 0.45) < -0.43$, identifying a strictly
negative slope throughout the interval. -/
theorem wind_confoundingInterval_060_045 :
    let s : ℝ := 162 / 100;
    let ρ : ℝ := -48 / 100;
    let r2Wx : ℝ := 14 / 100;
    let r2Wy : ℝ := 28 / 100;
    let Bx : ℝ := 60 / 100;
    let By : ℝ := 45 / 100;
    -291 / 100 < ciLowerBound s ρ r2Wx r2Wy Bx By ∧
      ciLowerBound s ρ r2Wx r2Wy Bx By < -290 / 100 ∧
      -44 / 100 < ciUpperBound s ρ r2Wx r2Wy Bx By ∧
      ciUpperBound s ρ r2Wx r2Wy Bx By < -43 / 100 ∧
      ciUpperBound s ρ r2Wx r2Wy Bx By < 0 := by
  intro s ρ r2Wx r2Wy Bx By
  have hfx : (Bx - r2Wx) / (1 - r2Wx) = 23 / 43 := by dsimp [Bx, r2Wx]; norm_num
  have hfy : (By - r2Wy) / (1 - r2Wy) = 17 / 72 := by dsimp [By, r2Wy]; norm_num
  have hprod : √(23 / 43 : ℝ) * √(17 / 72 : ℝ) = √(391 / 3096 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq_rx : (√(23 / 43 : ℝ)) ^ 2 = 23 / 43 := Real.sq_sqrt (by norm_num)
  have hry_gt : (485 / 1000 : ℝ) < √(17 / 72 : ℝ) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hp_lo : (35537 / 100000 : ℝ) < √(391 / 3096 : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hp_hi : √(391 / 3096 : ℝ) < 35538 / 100000 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  have hnot_up : ¬ (ρ < -√(17 / 72 : ℝ) ∧
      (-ρ - √(ρ ^ 2 - (√(17 / 72 : ℝ)) ^ 2)) / √(17 / 72 : ℝ) < √(23 / 43 : ℝ)) := by
    intro h; dsimp [ρ] at h; linarith [h.1, hry_gt]
  have hnot_lo : ¬ (-ρ < -√(17 / 72 : ℝ) ∧
      (-(-ρ) - √((-ρ) ^ 2 - (√(17 / 72 : ℝ)) ^ 2)) / √(17 / 72 : ℝ) < √(23 / 43 : ℝ)) := by
    intro h; dsimp [ρ] at h; linarith [h.1, hry_gt]
  have hL : ciLowerBound s ρ r2Wx r2Wy Bx By =
      -(162 / 100 : ℝ) * ((48 / 100 + √(391 / 3096 : ℝ)) / (20 / 43)) := by
    rw [ciLowerBound_def, ciLowerCore_def, ciUpperCore_def, hfx, hfy]
    simp only [hnot_lo, ↓reduceIte, hprod, hsq_rx]
    dsimp [s, ρ]; ring
  have hU : ciUpperBound s ρ r2Wx r2Wy Bx By =
      (162 / 100 : ℝ) * ((-48 / 100 + √(391 / 3096 : ℝ)) / (20 / 43)) := by
    rw [ciUpperBound_def, ciUpperCore_def, hfx, hfy]
    simp only [hnot_up, ↓reduceIte, hprod, hsq_rx]
    dsimp [s, ρ]; ring
  exact ⟨by rw [hL]; linarith, by rw [hL]; linarith,
    by rw [hU]; linarith, by rw [hU]; linarith, by rw [hU]; linarith⟩

/-- Section 3.2, Eq. `(\ref{contourb})`: $(0.60, 0.45)$ lies inside the practical-significance
region for threshold $\beta^\star = -0.1$ lc/kt. -/
theorem wind_060_045_mem_practicalSignificanceRegion :
    ((60 / 100 : ℝ), (45 / 100 : ℝ)) ∈
      practicalSignificanceRegion (162 / 100) (-48 / 100) (14 / 100) (28 / 100) (-1 / 10) := by
  rw [mem_practicalSignificanceRegion_iff]
  obtain ⟨_, _, _, hU_hi, _⟩ := wind_confoundingInterval_060_045
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by linarith)⟩

/-- Section 3.2, Eq. `(\ref{app1result3})`: lowering $(B_x, B_y)$ to $(0.25, 0.40)$ narrows the
confounding interval to $-1.17 < L(0.25, 0.40) < -1.16$ and $-0.63 < U(0.25, 0.40) < -0.62$. -/
theorem wind_confoundingInterval_025_040 :
    let s : ℝ := 162 / 100;
    let ρ : ℝ := -48 / 100;
    let r2Wx : ℝ := 14 / 100;
    let r2Wy : ℝ := 28 / 100;
    let Bx : ℝ := 25 / 100;
    let By : ℝ := 40 / 100;
    -117 / 100 < ciLowerBound s ρ r2Wx r2Wy Bx By ∧
      ciLowerBound s ρ r2Wx r2Wy Bx By < -116 / 100 ∧
      -63 / 100 < ciUpperBound s ρ r2Wx r2Wy Bx By ∧
      ciUpperBound s ρ r2Wx r2Wy Bx By < -62 / 100 := by
  intro s ρ r2Wx r2Wy Bx By
  have hfx : (Bx - r2Wx) / (1 - r2Wx) = 11 / 86 := by dsimp [Bx, r2Wx]; norm_num
  have hfy : (By - r2Wy) / (1 - r2Wy) = 1 / 6 := by dsimp [By, r2Wy]; norm_num
  have hprod : √(11 / 86 : ℝ) * √(1 / 6 : ℝ) = √(11 / 516 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq_rx : (√(11 / 86 : ℝ)) ^ 2 = 11 / 86 := Real.sq_sqrt (by norm_num)
  have hsq_ry : (√(1 / 6 : ℝ)) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
  have hry_pos : 0 < √(1 / 6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hdisc_eq : ρ ^ 2 - (√(1 / 6 : ℝ)) ^ 2 = 239 / 3750 := by
    rw [hsq_ry]; dsimp [ρ]; norm_num
  have hd_hi : √(239 / 3750 : ℝ) < 25246 / 100000 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  have hp_lo : (14600 / 100000 : ℝ) < √(11 / 516 : ℝ) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hp_hi : √(11 / 516 : ℝ) < 14601 / 100000 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  have hnot_up : ¬ (ρ < -√(1 / 6 : ℝ) ∧
      (-ρ - √(ρ ^ 2 - (√(1 / 6 : ℝ)) ^ 2)) / √(1 / 6 : ℝ) < √(11 / 86 : ℝ)) := by
    rintro ⟨_, h2⟩
    rw [hdisc_eq, div_lt_iff₀ hry_pos, hprod] at h2
    dsimp [ρ] at h2
    linarith
  have hnot_lo : ¬ (-ρ < -√(1 / 6 : ℝ) ∧
      (-(-ρ) - √((-ρ) ^ 2 - (√(1 / 6 : ℝ)) ^ 2)) / √(1 / 6 : ℝ) < √(11 / 86 : ℝ)) := by
    intro h
    dsimp [ρ] at h; linarith [h.1]
  have hL : ciLowerBound s ρ r2Wx r2Wy Bx By =
      -(162 / 100 : ℝ) * ((48 / 100 + √(11 / 516 : ℝ)) / (75 / 86)) := by
    rw [ciLowerBound_def, ciLowerCore_def, ciUpperCore_def, hfx, hfy]
    simp only [hnot_lo, ↓reduceIte, hprod, hsq_rx]
    dsimp [s, ρ]; ring
  have hU : ciUpperBound s ρ r2Wx r2Wy Bx By =
      (162 / 100 : ℝ) * ((-48 / 100 + √(11 / 516 : ℝ)) / (75 / 86)) := by
    rw [ciUpperBound_def, ciUpperCore_def, hfx, hfy]
    simp only [hnot_up, ↓reduceIte, hprod, hsq_rx]
    dsimp [s, ρ]; ring
  exact ⟨by rw [hL]; linarith, by rw [hL]; linarith,
    by rw [hU]; linarith, by rw [hU]; linarith⟩

/-- Section 3.2, Eq. `(\ref{contourb})`: $(0.25, 0.40)$ also lies inside the practical-significance
region for threshold $\beta^\star = -0.1$ lc/kt. -/
theorem wind_025_040_mem_practicalSignificanceRegion :
    ((25 / 100 : ℝ), (40 / 100 : ℝ)) ∈
      practicalSignificanceRegion (162 / 100) (-48 / 100) (14 / 100) (28 / 100) (-1 / 10) := by
  rw [mem_practicalSignificanceRegion_iff]
  obtain ⟨_, _, _, hU_hi⟩ := wind_confoundingInterval_025_040
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by linarith)⟩

/-- Section 3.2, Eqs. `(\ref{app1result2})`–`(\ref{app1result3})`: lowering the wind/PM2.5 upper
bounds from $(0.60, 0.45)$ to $(0.25, 0.40)$ shrinks the confounding interval by monotonicity. -/
theorem wind_confoundingInterval_subset :
    confoundingInterval (162 / 100) (-48 / 100) (14 / 100) (28 / 100) (25 / 100) (40 / 100) ⊆
      confoundingInterval (162 / 100) (-48 / 100) (14 / 100) (28 / 100) (60 / 100) (45 / 100) := by
  intro β hβ
  rw [mem_confoundingInterval_iff] at hβ ⊢
  exact ⟨(ciLowerBound_anti (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).trans hβ.1,
    hβ.2.trans (ciUpperBound_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))⟩

end WindApplication

end Papers.arxiv_2508_08412

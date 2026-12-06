module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Eglė Matulevičiūtė,
   Mindaugas Venckevičius, "Several facts about Theodor Wittstein, Gaetano Balducci, and some
   expressions of the net single premiums under their mortality assumption", arXiv:2501.03794
   (v1), https://arxiv.org/abs/2501.03794, DOI: https://doi.org/10.1007/s13385-025-00433-8.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03794.Defs

/-!
# Auxiliary Actuarial Integrals, Fractional-Age Differences, and Balducci–UDD Dominance

Auxiliary analytic and probabilistic lemmas for the formalization of
Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius,
*Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the net single
premiums under their mortality assumption* (`arXiv:2501.03794v1`).

We establish:
- closed-form Cauchy principal-value exponential-integral evaluations for sub-annual and annual
  discounted Balducci integrals, together with their squared-denominator integration-by-parts
  identities;
- the sub-annual conditional survival decrement identity under Balducci fractional-age
  interpolation;
- piecewise and whole-life expectation comparisons showing that Balducci interpolation dominates
  the uniform distribution of deaths (UDD) assumption for piecewise antitone (and differentiable
  non-increasing) payoffs, and is dominated by UDD for piecewise monotone (and differentiable
  non-decreasing) payoffs, with the nonnegative-interest net single premium corollary.

## Main declarations

- `Papers.arxiv_2501_03794.integral_discountFactor_pow_div_balducci`,
  `Papers.arxiv_2501_03794.integral_discountFactor_pow_div_balducci_unit`,
  `Papers.arxiv_2501_03794.oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq`,
  `Papers.arxiv_2501_03794.integral_discountFactor_pow_div_balducci_sq`,
  `Papers.arxiv_2501_03794.oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_unit`,
  `Papers.arxiv_2501_03794.integral_discountFactor_pow_div_balducci_sq_unit`: discounted reciprocal
  and squared-reciprocal Balducci integrals over sub-annual and annual intervals.
- `Papers.arxiv_2501_03794.condSurvival_sub_add_div_of_isBalducciInterpolated`: sub-annual
  conditional survival decrement ${}_{a + d/j} p_x - {}_{a + (d+1)/j} p_x$ under
  `IsBalducciInterpolated`.
- `Papers.arxiv_2501_03794.balducciYearDensity`, `Papers.arxiv_2501_03794.uddYearDensity`: yearly
  conditional densities on $[k, k + 1)$ under Balducci and UDD assumptions.
- `Papers.arxiv_2501_03794.integral_balducci_ge_udd_of_antitoneOn`,
  `Papers.arxiv_2501_03794.integral_balducci_le_udd_of_monotoneOn`,
  `Papers.arxiv_2501_03794.integral_balducci_ge_udd_of_deriv_nonpos`,
  `Papers.arxiv_2501_03794.integral_balducci_le_udd_of_deriv_nonneg`: single-year Balducci–UDD
  expectation inequalities.
- `Papers.arxiv_2501_03794.sum_integral_balducci_ge_udd_of_antitoneOn`,
  `Papers.arxiv_2501_03794.sum_integral_balducci_le_udd_of_monotoneOn`,
  `Papers.arxiv_2501_03794.setIntegral_Ioi_balducci_ge_udd_of_antitoneOn`,
  `Papers.arxiv_2501_03794.setIntegral_Ioi_balducci_le_udd_of_monotoneOn`,
  `Papers.arxiv_2501_03794.setIntegral_Ioi_balducci_ge_udd_of_deriv_nonpos`,
  `Papers.arxiv_2501_03794.setIntegral_Ioi_balducci_le_udd_of_deriv_nonneg`: finite-sum and
  whole-life (`Ioi 0`) Balducci–UDD expectation inequalities.
- `Papers.arxiv_2501_03794.intervalIntegral_discountFactor_balducci_ge_udd`,
  `Papers.arxiv_2501_03794.sum_integral_discountFactor_balducci_ge_udd`,
  `Papers.arxiv_2501_03794.integral_discountFactor_balducci_ge_udd`: net single premium dominance
  for the discount multiplier $\nu^t = (1 + i)^{-t}$ with $i \ge 0$.

## Source correspondence

Cited from `sn-article.tex` (`arXiv:2501.03794v1`):
- Lemma 1 (Section 4, `sn-article.tex:561-588`):
  `integral_discountFactor_pow_div_balducci`,
  `integral_discountFactor_pow_div_balducci_unit`,
  `oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq`,
  `integral_discountFactor_pow_div_balducci_sq`,
  `oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_unit`,
  `integral_discountFactor_pow_div_balducci_sq_unit`.
- Lemma 2 (Section 4, `sn-article.tex:590-607`):
  `condSurvival_sub_add_div_of_isBalducciInterpolated`.
- Lemma 3 (Section 4, `sn-article.tex:609-646`): `balducciYearDensity`, `uddYearDensity`,
  `integral_balducci_ge_udd_of_antitoneOn`, `integral_balducci_le_udd_of_monotoneOn`,
  `integral_balducci_ge_udd_of_deriv_nonpos`, `integral_balducci_le_udd_of_deriv_nonneg`,
  `sum_integral_balducci_ge_udd_of_antitoneOn`, `sum_integral_balducci_le_udd_of_monotoneOn`,
  `setIntegral_Ioi_balducci_ge_udd_of_antitoneOn`, `setIntegral_Ioi_balducci_le_udd_of_monotoneOn`,
  `setIntegral_Ioi_balducci_ge_udd_of_deriv_nonpos`,
  `setIntegral_Ioi_balducci_le_udd_of_deriv_nonneg`.
- Section 1 (`sn-article.tex:153`): net single premium comparison:
  `intervalIntegral_discountFactor_balducci_ge_udd`,
  `sum_integral_discountFactor_balducci_ge_udd`,
  `integral_discountFactor_balducci_ge_udd`.
-/

public section

open Filter Function MeasureTheory Set ProbabilityTheory

namespace Papers.arxiv_2501_03794

section SpecInt

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sub_div_mem_Icc {d j : ℕ} (hj : 1 ≤ j) (hd : d < j) :
    (d : ℝ) / (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ((d : ℝ) + 1) / (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hd_le : (d : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hd
  refine ⟨⟨div_nonneg (Nat.cast_nonneg d) hj_pos.le,
      (div_le_one hj_pos).mpr (by exact_mod_cast hd.le)⟩,
    ⟨div_nonneg (by positivity) hj_pos.le, (div_le_one hj_pos).mpr hd_le⟩⟩

private lemma sub_uIcc_subset_Icc {k d j : ℕ} (hj : 1 ≤ j) (hd : d < j) :
    Set.uIcc ((k : ℝ) + (d : ℝ) / (j : ℝ)) ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) ⊆
      Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
  have hmem := sub_div_mem_Icc hj hd
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hle : (k : ℝ) + (d : ℝ) / (j : ℝ) ≤ (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ) := by
    gcongr; linarith
  rw [Set.uIcc_of_le hle]
  intro t ht
  exact ⟨by linarith [ht.1, hmem.1.1], by linarith [ht.2, hmem.2.2]⟩

private lemma balducciDen_pos_of_mem_Icc {P : Measure Ω} {X : Ω → ℝ} {x : ℝ} {k : ℕ}
    (hp : 0 < oneYrSurv P X (x + k)) {t : ℝ} (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    0 < 1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k) := by
  have hs : t - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos := pos_one_sub_mul_oneYrMort_of_oneYrSurv_pos hp hs
  convert hpos using 2
  ring

/-- Evaluation of $\int_{k + d/j}^{k + (d+1)/j} \frac{\nu^{m t}}{1 - (1 + k - t) q_{x+k}}\,dt$
in terms of `balducciSubEiDiff`. -/
theorem integral_discountFactor_pow_div_balducci {P : Measure Ω} {X : Ω → ℝ} {i x : ℝ}
    {k m d j : ℕ} (hi : -1 < i) (hi0 : i ≠ 0) (hm : 1 ≤ m) (hj : 1 ≤ j) (hd : d < j)
    (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) :
    ∫ t in ((k : ℝ) + (d : ℝ) / (j : ℝ))..((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
        discountFactor i ^ ((m : ℝ) * t) /
          (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) =
      discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
          oneYrMort P X (x + k) *
        balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j := by
  set p := oneYrSurv P X (x + k)
  set q := oneYrMort P X (x + k)
  set δ := forceOfInterest i
  set α := (m : ℝ) * δ
  set a := (k : ℝ) + (d : ℝ) / (j : ℝ)
  set b := (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ0 : δ ≠ 0 := (forceOfInterest_eq_zero_iff hi).not.mpr hi0
  have hα0 : α ≠ 0 := mul_ne_zero hm0 hδ0
  have hpq : p + q = 1 := oneYrSurv_add_oneYrMort P X (x + k)
  have hsub := sub_uIcc_subset_Icc (k := k) hj hd
  let z : ℝ → ℝ := fun t ↦ -α * (p / q + t - k)
  let C : ℝ := discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / q)) / q
  have hz_ne : ∀ t ∈ Set.uIcc a b, z t ≠ 0 := by
    intro t ht
    have ht' := hsub ht
    have hpos : 0 < p / q + t - k := by
      have h1 : 0 < p / q := div_pos hp hq
      linarith [ht'.1]
    exact mul_ne_zero (neg_ne_zero.mpr hα0) hpos.ne'
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ C * Real.cauchyExpIntegral (z u))
        (discountFactor i ^ ((m : ℝ) * t) / (1 - (1 + (k : ℝ) - t) * q)) t := by
    intro t ht
    have hz_deriv : HasDerivAt z (-α) t := by
      have hlin := (((hasDerivAt_id' t).const_add (p / q)).sub_const (k : ℝ)).const_mul (-α)
      simpa only [mul_one] using hlin.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [z])
    have hEi := (Real.hasDerivAt_cauchyExpIntegral (hz_ne t ht)).comp t hz_deriv
    refine (hEi.const_mul C).congr_deriv ?_
    have hexp_mul :
        discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / q)) * Real.exp (z t) =
          discountFactor i ^ ((m : ℝ) * t) := by
      rw [discountFactor_rpow_eq_exp_neg hi, discountFactor_rpow_eq_exp_neg hi, ← Real.exp_add]
      congr 1
      have h1 : p / q = 1 / q - 1 := by field_simp [hq.ne']; linarith
      dsimp [z, α, δ]; rw [h1]; ring
    have hden_eq : q * (p / q + t - k) = 1 - (1 + (k : ℝ) - t) * q := by
      field_simp [hq.ne']; linarith
    have hzt : z t ≠ 0 := hz_ne t ht
    calc
      C * (Real.exp (z t) / z t * -α)
          = (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / q)) * Real.exp (z t)) *
              (-α / (q * z t)) := by dsimp [C]; field_simp [hq.ne', hzt]
      _ = discountFactor i ^ ((m : ℝ) * t) * (1 / (q * (p / q + t - k))) := by
            rw [hexp_mul]; congr 1; dsimp [z]; field_simp [hq.ne', hα0]
      _ = discountFactor i ^ ((m : ℝ) * t) / (1 - (1 + (k : ℝ) - t) * q) := by
            rw [hden_eq, mul_one_div]
  have hint :
      IntervalIntegrable
        (fun t ↦ discountFactor i ^ ((m : ℝ) * t) / (1 - (1 + (k : ℝ) - t) * q))
        volume a b :=
    (ContinuousOn.div
      ((continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ ↦ Or.inl (discountFactor_pos hi).ne'))).continuousOn
      (continuous_const.sub
        ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
      fun t ht ↦ (balducciDen_pos_of_mem_Icc hp (hsub ht)).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub]
  congr 1
  rw [balducciSubEiDiff_def,
    show z b = -α * (p / q + ((d : ℝ) + 1) / (j : ℝ)) by dsimp [z, b]; ring,
    show z a = -α * (p / q + (d : ℝ) / (j : ℝ)) by dsimp [z, a]; ring]

/-- Unit-interval ($j = 1$, $d = 0$) specialization of
`integral_discountFactor_pow_div_balducci`, expressed in terms of `balducciEiDiff`. -/
theorem integral_discountFactor_pow_div_balducci_unit {P : Measure Ω} {X : Ω → ℝ} {i x : ℝ}
    {k m : ℕ} (hi : -1 < i) (hi0 : i ≠ 0) (hm : 1 ≤ m)
    (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1),
        discountFactor i ^ ((m : ℝ) * t) /
          (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) =
      discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
          oneYrMort P X (x + k) *
        (-balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i)) := by
  have h := integral_discountFactor_pow_div_balducci (P := P) (X := X) (i := i) (x := x)
    (k := k) (m := m) (d := 0) (j := 1) hi hi0 hm le_rfl zero_lt_one hp hq
  simp only [Nat.cast_zero, zero_add, add_zero, Nat.cast_one, div_one] at h
  rw [h, balducciSubEiDiff_zero_one hq.ne']

private lemma oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_ibp
    {P : Measure Ω} {X : Ω → ℝ} {i x : ℝ} {k m d j : ℕ} (hi : -1 < i) (hj : 1 ≤ j)
    (hd : d < j) (hp : 0 < oneYrSurv P X (x + k)) :
    oneYrMort P X (x + k) *
        ∫ t in ((k : ℝ) + (d : ℝ) / (j : ℝ))..((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
          discountFactor i ^ ((m : ℝ) * t) /
            (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2 =
      discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) /
          (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
        discountFactor i ^ ((m : ℝ) * ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) /
          (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)) -
        (m : ℝ) * forceOfInterest i *
          ∫ t in ((k : ℝ) + (d : ℝ) / (j : ℝ))..((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
            discountFactor i ^ ((m : ℝ) * t) /
              (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) := by
  set q := oneYrMort P X (x + k)
  set δ := forceOfInterest i
  set a := (k : ℝ) + (d : ℝ) / (j : ℝ)
  set b := (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)
  have hsub := sub_uIcc_subset_Icc (k := k) hj hd
  let u : ℝ → ℝ := fun t ↦ discountFactor i ^ ((m : ℝ) * t)
  let u' : ℝ → ℝ := fun t ↦ -((m : ℝ) * δ) * discountFactor i ^ ((m : ℝ) * t)
  let v : ℝ → ℝ := fun t ↦ -(1 - (1 + (k : ℝ) - t) * q)⁻¹
  let v' : ℝ → ℝ := fun t ↦ q / (1 - (1 + (k : ℝ) - t) * q) ^ 2
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).const_mul (-((m : ℝ) * δ))).exp
    have heq : (fun s : ℝ ↦ Real.exp (-((m : ℝ) * δ) * s)) = u := by
      ext s
      dsimp [u, δ]
      rw [discountFactor_rpow_eq_exp_neg hi]
      congr 1; ring
    rw [← heq]
    refine h1.congr_deriv ?_
    dsimp [u', δ]
    rw [discountFactor_rpow_eq_exp_neg hi, mul_one, mul_comm (Real.exp _)]
    congr 2; ring
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := by
    intro t ht
    have hden_pos := balducciDen_pos_of_mem_Icc hp (hsub ht)
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ 1 - (1 + (k : ℝ) - s) * q) q t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ 1 + (k : ℝ) - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 + (k : ℝ))
      simpa using (h0.mul_const q).const_sub (1 : ℝ)
    refine ((hden_deriv.inv hden_pos.ne').neg).congr_deriv ?_
    dsimp [v']
    ring
  have hu' : IntervalIntegrable u' volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
      (fun _ ↦ Or.inl (discountFactor_pos hi).ne'))
  have hv' : IntervalIntegrable v' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div ?_ ?_
    · exact ((continuous_const.sub
        ((continuous_const.sub continuous_id).mul continuous_const))).pow 2 |>.continuousOn
    · intro t ht
      exact pow_ne_zero 2 (balducciDen_pos_of_mem_Icc hp (hsub ht)).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : q * ∫ t in a..b, discountFactor i ^ ((m : ℝ) * t) / (1 - (1 + (k : ℝ) - t) * q) ^ 2 =
      ∫ t in a..b, u t * v' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u, v']; ring
  have hrhs1 : u b * v b - u a * v a =
      discountFactor i ^ ((m : ℝ) * a) / (1 - (1 - (d : ℝ) / (j : ℝ)) * q) -
        discountFactor i ^ ((m : ℝ) * b) / (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * q) := by
    dsimp [u, v]
    have ha_eq : 1 + (k : ℝ) - a = 1 - (d : ℝ) / (j : ℝ) := by dsimp [a]; ring
    have hb_eq : 1 + (k : ℝ) - b = 1 - ((d : ℝ) + 1) / (j : ℝ) := by dsimp [b]; ring
    rw [ha_eq, hb_eq]
    ring
  have hrhs2 : ∫ t in a..b, u' t * v t =
      (m : ℝ) * δ *
        ∫ t in a..b, discountFactor i ^ ((m : ℝ) * t) / (1 - (1 + (k : ℝ) - t) * q) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u', v]; ring
  linarith [hlhs, hibp, hrhs1, hrhs2]

/-- Integration-by-parts evaluation of
$q_{x+k} \int_{k+d/j}^{k+(d+1)/j} \frac{\nu^{m t}}{(1 - (1 + k - t) q_{x+k})^2}\,dt$. -/
theorem oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq {P : Measure Ω} {X : Ω → ℝ}
    {i x : ℝ} {k m d j : ℕ} (hi : -1 < i) (hj : 1 ≤ j) (hd : d < j)
    (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) :
    oneYrMort P X (x + k) *
        ∫ t in ((k : ℝ) + (d : ℝ) / (j : ℝ))..((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
          discountFactor i ^ ((m : ℝ) * t) /
            (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2 =
      discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) /
          (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
        discountFactor i ^ ((m : ℝ) * ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) /
          (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)) -
        (m : ℝ) * forceOfInterest i *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j) := by
  rw [oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_ibp hi hj hd hp]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [integral_discountFactor_pow_div_balducci hi hi0 (Nat.one_le_iff_ne_zero.mpr hm0)
        hj hd hp hq]

/-- Integration-by-parts evaluation of
$\int_{k+d/j}^{k+(d+1)/j} \frac{\nu^{m t}}{(1 - (1 + k - t) q_{x+k})^2}\,dt$. -/
theorem integral_discountFactor_pow_div_balducci_sq {P : Measure Ω} {X : Ω → ℝ}
    {i x : ℝ} {k m d j : ℕ} (hi : -1 < i) (hj : 1 ≤ j) (hd : d < j)
    (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) :
    ∫ t in ((k : ℝ) + (d : ℝ) / (j : ℝ))..((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)),
        discountFactor i ^ ((m : ℝ) * t) /
          (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2 =
      (discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) /
          (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
        discountFactor i ^ ((m : ℝ) * ((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) /
          (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)) -
        (m : ℝ) * forceOfInterest i *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j)) /
        oneYrMort P X (x + k) :=
  eq_div_of_mul_eq hq.ne'
    (by
      rw [mul_comm]
      exact oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq hi hj hd hp hq)

/-- Unit-interval ($j = 1$, $d = 0$) specialization of
`oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq`, expressed with `balducciEiDiff`. -/
theorem oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_unit {P : Measure Ω} {X : Ω → ℝ}
    {i x : ℝ} {k m : ℕ} (hi : -1 < i)
    (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) :
    oneYrMort P X (x + k) *
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          discountFactor i ^ ((m : ℝ) * t) /
            (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2 =
      discountFactor i ^ ((m : ℝ) * (k : ℝ)) / oneYrSurv P X (x + k) -
        discountFactor i ^ ((m : ℝ) * ((k : ℝ) + 1)) +
        (m : ℝ) * forceOfInterest i *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i)) := by
  have h := oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq (P := P) (X := X)
    (i := i) (x := x) (k := k) (m := m) (d := 0) (j := 1) hi le_rfl zero_lt_one hp hq
  simp only [Nat.cast_zero, zero_add, add_zero, Nat.cast_one, div_one, sub_zero, one_mul,
    sub_self, zero_mul] at h
  rw [h, balducciSubEiDiff_zero_one hq.ne', oneYrMort_def]
  ring

/-- Unit-interval ($j = 1$, $d = 0$) specialization of
`integral_discountFactor_pow_div_balducci_sq`, expressed with `balducciEiDiff`. -/
theorem integral_discountFactor_pow_div_balducci_sq_unit {P : Measure Ω} {X : Ω → ℝ}
    {i x : ℝ} {k m : ℕ} (hi : -1 < i)
    (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1),
        discountFactor i ^ ((m : ℝ) * t) /
          (1 - (1 + (k : ℝ) - t) * oneYrMort P X (x + k)) ^ 2 =
      (discountFactor i ^ ((m : ℝ) * (k : ℝ)) / oneYrSurv P X (x + k) -
        discountFactor i ^ ((m : ℝ) * ((k : ℝ) + 1)) +
        (m : ℝ) * forceOfInterest i *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciEiDiff P X x k ((m : ℝ) * forceOfInterest i))) /
        oneYrMort P X (x + k) :=
  eq_div_of_mul_eq hq.ne'
    (by
      rw [mul_comm]
      exact oneYrMort_mul_integral_discountFactor_pow_div_balducci_sq_unit hi hp hq)

end SpecInt

section SubannualDiff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sub-annual conditional survival decrement under Balducci's mortality assumption:
${}_{a+d/j} p_x - {}_{a+(d+1)/j} p_x = {}_{a+1} p_x \cdot q_{x+a} \cdot \frac{1}{j} \cdot
\frac{1}{p_{x+a} + \frac{d}{j} q_{x+a}} \cdot \frac{1}{p_{x+a} + \frac{d+1}{j} q_{x+a}}$. -/
theorem condSurvival_sub_add_div_of_isBalducciInterpolated {P : Measure Ω} {X : Ω → ℝ}
    (hBal : IsBalducciInterpolated P X) {x a : ℕ} (hp : 0 < oneYrSurv P X (x + a))
    {d j : ℕ} (hj : 1 ≤ j) (hd : d < j) :
    condSurvival P X x (a + (d : ℝ) / (j : ℝ)) -
        condSurvival P X x (a + ((d : ℝ) + 1) / (j : ℝ)) =
      condSurvival P X x ((a : ℝ) + 1) * oneYrMort P X (x + a) * (1 / (j : ℝ)) *
        (1 / (oneYrSurv P X (x + a) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + a))) *
        (1 / (oneYrSurv P X (x + a) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + a))) := by
  have hmem := sub_div_mem_Icc hj hd
  have hden1 : 0 < oneYrSurv P X (x + a) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + a) :=
    pos_oneYrSurv_add_mul_oneYrMort hp hmem.1
  have hden2 : 0 < oneYrSurv P X (x + a) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + a) :=
    pos_oneYrSurv_add_mul_oneYrMort hp hmem.2
  rw [condSurvival_add_of_isBalducciInterpolated' hBal hp hmem.1,
    condSurvival_add_of_isBalducciInterpolated' hBal hp hmem.2,
    div_sub_div _ _ hden1.ne' hden2.ne']
  have hnum :
      condSurvival P X x ((a : ℝ) + 1) *
          (oneYrSurv P X (x + a) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + a)) -
        (oneYrSurv P X (x + a) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + a)) *
          condSurvival P X x ((a : ℝ) + 1) =
      condSurvival P X x ((a : ℝ) + 1) * oneYrMort P X (x + a) * (1 / (j : ℝ)) := by
    ring
  rw [hnum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SubannualDiff

section BalducciVsUDD

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional density of future lifetime on year $[k, k + 1)$ under Balducci's mortality
assumption: $f_x(t) = \frac{{}_{k+1} p_x \cdot q_{x+k}}{(1 - (k + 1 - t) q_{x+k})^2}$. -/
@[nolint defsWithUnderscore]
noncomputable def balducciYearDensity (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ)
    (t : ℝ) : ℝ :=
  condSurvival P X x (k + 1) * oneYrMort P X (x + k) /
    (1 - (k + 1 - t) * oneYrMort P X (x + k)) ^ 2

/-- Definitional expansion of `balducciYearDensity`. -/
theorem balducciYearDensity_def (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) (t : ℝ) :
    balducciYearDensity P X x k t =
      condSurvival P X x (k + 1) * oneYrMort P X (x + k) /
        (1 - (k + 1 - t) * oneYrMort P X (x + k)) ^ 2 := by rfl

/-- Constant conditional density of future lifetime on year $[k, k + 1)$ under the uniform
distribution of deaths (UDD) assumption: $f_x(t) = {}_{k|1} q_x$. -/
@[nolint defsWithUnderscore]
noncomputable def uddYearDensity (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  deferredOneYrMort P X x k

/-- Definitional expansion of `uddYearDensity`. -/
theorem uddYearDensity_def (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) :
    uddYearDensity P X x k = deferredOneYrMort P X x k := by rfl

/-- Nonnegativity of `balducciYearDensity` under a finite measure. -/
theorem balducciYearDensity_nonneg (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x : ℝ)
    (k : ℕ) (t : ℝ) : 0 ≤ balducciYearDensity P X x k t := by
  rw [balducciYearDensity_def]
  exact div_nonneg
    (mul_nonneg (condSurvival_nonneg P X x _) (oneYrMort_nonneg P X (x + k))) (sq_nonneg _)

/-- Nonnegativity of `uddYearDensity` under a finite measure. -/
theorem uddYearDensity_nonneg (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (x : ℝ)
    (k : ℕ) : 0 ≤ uddYearDensity P X x k := by
  rw [uddYearDensity_def]
  exact deferredOneYrMort_nonneg P X x k

private lemma balducciYearDen_pos_of_mem_Icc {P : Measure Ω} {X : Ω → ℝ} {x : ℝ} {k : ℕ}
    (hp : 0 < oneYrSurv P X (x + k)) {t : ℝ} (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    0 < 1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k) := by
  have h := balducciDen_pos_of_mem_Icc hp ht
  rwa [add_comm 1 (k : ℝ)] at h

/-- Continuity of `balducciYearDensity P X x k` on $[k, k + 1]$ when $p_{x+k} > 0$. -/
theorem continuousOn_balducciYearDensity {P : Measure Ω} {X : Ω → ℝ} {x : ℝ} {k : ℕ}
    (hp : 0 < oneYrSurv P X (x + k)) :
    ContinuousOn (balducciYearDensity P X x k) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  have heq : balducciYearDensity P X x k = fun t ↦
      condSurvival P X x (k + 1) * oneYrMort P X (x + k) /
        (1 - ((k : ℝ) + 1 - t) * oneYrMort P X (x + k)) ^ 2 := by
    ext t; exact balducciYearDensity_def P X x k t
  rw [heq]
  refine continuousOn_const.div ?_ ?_
  · exact ((continuous_const.sub
      ((continuous_const.sub continuous_id).mul continuous_const))).pow 2 |>.continuousOn
  · intro t ht
    exact pow_ne_zero 2 (balducciYearDen_pos_of_mem_Icc hp ht).ne'

/-- Interval integrability of `balducciYearDensity P X x k` on $[k, k + 1]$ when $p_{x+k} > 0$. -/
theorem intervalIntegrable_balducciYearDensity {P : Measure Ω} {X : Ω → ℝ} {x : ℝ} {k : ℕ}
    (hp : 0 < oneYrSurv P X (x + k)) :
    IntervalIntegrable (balducciYearDensity P X x k) volume k (k + 1) := by
  refine (continuousOn_balducciYearDensity hp).intervalIntegrable_of_Icc (by linarith)

/-- Total mass of `balducciYearDensity` on $[k, k + 1]$ equals ${}_{k|1} q_x$ when $P$ is finite
and $p_{x+k} > 0$. -/
theorem integral_balducciYearDensity {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    {x : ℝ} {k : ℕ} (hp : 0 < oneYrSurv P X (x + k)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t = deferredOneYrMort P X x k := by
  set p := oneYrSurv P X (x + k)
  set q := oneYrMort P X (x + k)
  let C : ℝ := condSurvival P X x ((k : ℝ) + 1)
  have hv_deriv : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun s : ℝ ↦ C * (-(1 - ((k : ℝ) + 1 - s) * q)⁻¹))
        (balducciYearDensity P X x k t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hden_pos := balducciYearDen_pos_of_mem_Icc hp ht
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ 1 - ((k : ℝ) + 1 - s) * q) q t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) + 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub ((k : ℝ) + 1)
      simpa using (h0.mul_const q).const_sub (1 : ℝ)
    refine ((hden_deriv.inv hden_pos.ne').neg.const_mul C).congr_deriv ?_
    rw [balducciYearDensity_def]
    dsimp [C]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv
    (intervalIntegrable_balducciYearDensity hp)]
  have h1 : 1 - ((k : ℝ) + 1 - ((k : ℝ) + 1)) * q = 1 := by ring
  have h0 : 1 - ((k : ℝ) + 1 - (k : ℝ)) * q = p := by
    dsimp [p, q]; rw [oneYrMort_def]; ring
  dsimp [C]
  rw [h1, h0, condSurvival_add_one_eq_mul, deferredOneYrMort_eq_mul]
  have hpq : p + q = 1 := oneYrSurv_add_oneYrMort P X (x + k)
  change (condSurvival P X x k * p) * (-1⁻¹) - (condSurvival P X x k * p) * (-p⁻¹) =
    condSurvival P X x k * q
  field_simp [hp.ne']
  rw [show q = 1 - p by linarith]
  ring

/-- Total mass of `uddYearDensity` on $[k, k + 1]$ equals ${}_{k|1} q_x$. -/
theorem integral_uddYearDensity (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) (k : ℕ) :
    ∫ _ in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k = deferredOneYrMort P X x k := by
  simp [uddYearDensity_def]

private lemma integral_balducciYearDensity_sub_uddYearDensity {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {k : ℕ} (hp : 0 < oneYrSurv P X (x + k)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1),
        (balducciYearDensity P X x k t - uddYearDensity P X x k) = 0 := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_balducciYearDensity hp)
    intervalIntegrable_const, integral_balducciYearDensity hp, integral_uddYearDensity, sub_self]

private lemma balducci_sub_udd_crossing_nonneg {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    {x : ℝ} {k : ℕ} (hp : 0 < oneYrSurv P X (x + k)) (hq : 0 < oneYrMort P X (x + k)) :
    let t₀ : ℝ := (k : ℝ) + 1 - (1 - Real.sqrt (oneYrSurv P X (x + k))) / oneYrMort P X (x + k)
    t₀ ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∧
      (∀ t ∈ Set.Ico (k : ℝ) t₀, 0 ≤ balducciYearDensity P X x k t - uddYearDensity P X x k) ∧
      (∀ t ∈ Set.Ico t₀ ((k : ℝ) + 1),
        balducciYearDensity P X x k t - uddYearDensity P X x k ≤ 0) := by
  set p := oneYrSurv P X (x + k)
  set q := oneYrMort P X (x + k)
  have hp_lt_one : p < 1 := oneYrSurv_lt_one_iff.mpr hq
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsqrt_lt_one : Real.sqrt p < 1 := Real.sqrt_lt' one_pos |>.mpr (by linarith)
  have hp_eq_sq : p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp.le).symm
  have hpq : p + q = 1 := oneYrSurv_add_oneYrMort P X (x + k)
  set t₀ : ℝ := (k : ℝ) + 1 - (1 - Real.sqrt p) / q
  have ht₀_lt : t₀ < (k : ℝ) + 1 := by
    have hpos : 0 < (1 - Real.sqrt p) / q := div_pos (sub_pos.mpr hsqrt_lt_one) hq
    dsimp [t₀]; linarith
  have hk_lt_t₀ : (k : ℝ) < t₀ := by
    have hlt : (1 - Real.sqrt p) / q < 1 := by
      rw [div_lt_one hq]
      have hsub : q - (1 - Real.sqrt p) = Real.sqrt p * (1 - Real.sqrt p) := by
        calc q - (1 - Real.sqrt p) = (1 - p) - (1 - Real.sqrt p) := by linarith
          _ = Real.sqrt p - Real.sqrt p ^ 2 := by rw [← hp_eq_sq]; ring
          _ = Real.sqrt p * (1 - Real.sqrt p) := by ring
      linarith [mul_pos hsqrt_pos (sub_pos.mpr hsqrt_lt_one)]
    dsimp [t₀]; linarith
  have hden_t₀ : 1 - ((k : ℝ) + 1 - t₀) * q = Real.sqrt p := by
    dsimp [t₀]
    field_simp [hq.ne']
    ring
  have hdiff_eq : ∀ t : ℝ,
      balducciYearDensity P X x k t - uddYearDensity P X x k =
        condSurvival P X x k * q * (p / (1 - ((k : ℝ) + 1 - t) * q) ^ 2 - 1) := by
    intro t
    rw [balducciYearDensity_def, uddYearDensity_def, deferredOneYrMort_eq_mul,
      condSurvival_add_one_eq_mul]
    ring
  have hSq_nonneg : 0 ≤ condSurvival P X x k * q :=
    mul_nonneg (condSurvival_nonneg P X x k) hq.le
  refine ⟨⟨hk_lt_t₀, ht₀_lt⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hdiff_eq]
    refine mul_nonneg hSq_nonneg ?_
    have hden_pos : 0 < 1 - ((k : ℝ) + 1 - t) * q :=
      balducciYearDen_pos_of_mem_Icc hp ⟨ht.1, ht.2.le.trans ht₀_lt.le⟩
    have hden_le : 1 - ((k : ℝ) + 1 - t) * q ≤ Real.sqrt p := by
      rw [← hden_t₀]
      have hle : t ≤ t₀ := ht.2.le
      nlinarith [hq.le]
    have hsq_le : (1 - ((k : ℝ) + 1 - t) * q) ^ 2 ≤ p := by
      rw [hp_eq_sq]
      exact sq_le_sq' (by linarith [hden_pos, hsqrt_pos]) hden_le
    exact sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hden_pos)).mpr hsq_le)
  · rw [hdiff_eq]
    refine mul_nonpos_of_nonneg_of_nonpos hSq_nonneg ?_
    have hden_ge : Real.sqrt p ≤ 1 - ((k : ℝ) + 1 - t) * q := by
      rw [← hden_t₀]
      have hle : t₀ ≤ t := ht.1
      nlinarith [hq.le]
    have hp_le_sq : p ≤ (1 - ((k : ℝ) + 1 - t) * q) ^ 2 := by
      rw [hp_eq_sq]
      exact sq_le_sq' (by linarith [hsqrt_pos, hden_ge]) hden_ge
    exact sub_nonpos.mpr ((div_le_one (sq_pos_of_pos (hsqrt_pos.trans_le hden_ge))).mpr hp_le_sq)

/-- Per-year expectation dominance under Balducci vs. UDD for an antitone payoff on
$[k, k + 1)$. -/
theorem integral_balducci_ge_udd_of_antitoneOn {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {k : ℕ} {g : ℝ → ℝ} (hp : 0 < oneYrSurv P X (x + k))
    (hg_anti : AntitoneOn g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_bal : IntervalIntegrable (fun t ↦ balducciYearDensity P X x k t * g t)
      volume k (k + 1))
    (hg_udd : IntervalIntegrable (fun t ↦ uddYearDensity P X x k * g t) volume k (k + 1)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * g t ≤
      ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * g t := by
  rcases (oneYrMort_nonneg P X (x + k)).eq_or_lt with hq0 | hq
  · have hq0' : oneYrMort P X (x + k) = 0 := hq0.symm
    have hbal0 : ∀ t, balducciYearDensity P X x k t * g t = 0 := fun t ↦ by
      rw [balducciYearDensity_def, hq0', mul_zero, zero_div, zero_mul]
    have hudd0 : ∀ t, uddYearDensity P X x k * g t = 0 := fun t ↦ by
      rw [uddYearDensity_def, deferredOneYrMort_eq_mul, hq0', mul_zero, zero_mul]
    simp [hbal0, hudd0]
  · obtain ⟨ht₀_mem, hge, hle⟩ := balducci_sub_udd_crossing_nonneg hp hq
    set t₀ := (k : ℝ) + 1 - (1 - Real.sqrt (oneYrSurv P X (x + k))) / oneYrMort P X (x + k)
    have ht₀_Ico : t₀ ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) := ⟨ht₀_mem.1.le, ht₀_mem.2⟩
    have hdiff_nonneg : ∀ t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1),
        0 ≤ (balducciYearDensity P X x k t - uddYearDensity P X x k) * (g t - g t₀) := by
      intro t ht
      rcases lt_or_ge t t₀ with htt₀ | ht₀t
      · exact mul_nonneg (hge t ⟨ht.1, htt₀⟩) (sub_nonneg.mpr (hg_anti ht ht₀_Ico htt₀.le))
      · exact mul_nonneg_of_nonpos_of_nonpos (hle t ⟨ht₀t, ht.2⟩)
          (sub_nonpos.mpr (hg_anti ht₀_Ico ht ht₀t))
    have hdiff_bal_udd : IntervalIntegrable
        (fun t ↦ (balducciYearDensity P X x k t - uddYearDensity P X x k) * g t)
        volume k (k + 1) := by
      simpa [sub_mul] using hg_bal.sub hg_udd
    have hconst_int : IntervalIntegrable
        (fun t ↦ (balducciYearDensity P X x k t - uddYearDensity P X x k) * g t₀)
        volume k (k + 1) :=
      ((intervalIntegrable_balducciYearDensity hp).sub intervalIntegrable_const).mul_const (g t₀)
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1)),
        0 ≤ (balducciYearDensity P X x k t - uddYearDensity P X x k) * (g t - g t₀) := by
      have hae_Ioo : ∀ᵐ t ∂volume.restrict (Set.Ioo (k : ℝ) ((k : ℝ) + 1)),
          0 ≤ (balducciYearDensity P X x k t - uddYearDensity P X x k) * (g t - g t₀) :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          hdiff_nonneg t ⟨ht.1.le, ht.2⟩
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint_nonneg : 0 ≤ ∫ t in (k : ℝ)..((k : ℝ) + 1),
        (balducciYearDensity P X x k t - uddYearDensity P X x k) * (g t - g t₀) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact integral_nonneg_of_ae hae
    have hdecomp :
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
            (balducciYearDensity P X x k t - uddYearDensity P X x k) * (g t - g t₀) =
          (∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * g t) -
            ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * g t := by
      have h1 :
          (fun t ↦ (balducciYearDensity P X x k t - uddYearDensity P X x k) * (g t - g t₀)) =
            fun t ↦ (balducciYearDensity P X x k t - uddYearDensity P X x k) * g t -
              (balducciYearDensity P X x k t - uddYearDensity P X x k) * g t₀ := by
        ext t; ring
      have h2 :
          (fun t ↦ (balducciYearDensity P X x k t - uddYearDensity P X x k) * g t) =
            fun t ↦ balducciYearDensity P X x k t * g t - uddYearDensity P X x k * g t := by
        ext t; ring
      rw [h1, intervalIntegral.integral_sub hdiff_bal_udd hconst_int,
        intervalIntegral.integral_mul_const, integral_balducciYearDensity_sub_uddYearDensity hp,
        zero_mul, sub_zero, h2, intervalIntegral.integral_sub hg_bal hg_udd]
    linarith

/-- Per-year expectation dominance under UDD vs. Balducci for a monotone payoff on
$[k, k + 1)$. -/
theorem integral_balducci_le_udd_of_monotoneOn {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {k : ℕ} {g : ℝ → ℝ} (hp : 0 < oneYrSurv P X (x + k))
    (hg_mono : MonotoneOn g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_bal : IntervalIntegrable (fun t ↦ balducciYearDensity P X x k t * g t)
      volume k (k + 1))
    (hg_udd : IntervalIntegrable (fun t ↦ uddYearDensity P X x k * g t) volume k (k + 1)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * g t ≤
      ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * g t := by
  have h := integral_balducci_ge_udd_of_antitoneOn hp hg_mono.neg
    (by convert hg_bal.neg using 1; ext t; simp)
    (by convert hg_udd.neg using 1; ext t; simp)
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  linarith

/-- Per-year expectation dominance under Balducci vs. UDD for a differentiable payoff with
nonpositive derivative on $[k, k + 1)$. -/
theorem integral_balducci_ge_udd_of_deriv_nonpos {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {k : ℕ} {g : ℝ → ℝ} (hp : 0 < oneYrSurv P X (x + k))
    (hg_diff : DifferentiableOn ℝ g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_deriv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), deriv g t ≤ 0)
    (hg_bal : IntervalIntegrable (fun t ↦ balducciYearDensity P X x k t * g t)
      volume k (k + 1))
    (hg_udd : IntervalIntegrable (fun t ↦ uddYearDensity P X x k * g t) volume k (k + 1)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * g t ≤
      ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * g t :=
  integral_balducci_ge_udd_of_antitoneOn hp
    (antitoneOn_of_deriv_nonpos (convex_Ico _ _) hg_diff.continuousOn
      (by rw [interior_Ico]; exact hg_diff.mono Set.Ioo_subset_Ico_self)
      (by simpa [interior_Ico] using hg_deriv))
    hg_bal hg_udd

/-- Per-year expectation dominance under UDD vs. Balducci for a differentiable payoff with
nonnegative derivative on $[k, k + 1)$. -/
theorem integral_balducci_le_udd_of_deriv_nonneg {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {k : ℕ} {g : ℝ → ℝ} (hp : 0 < oneYrSurv P X (x + k))
    (hg_diff : DifferentiableOn ℝ g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_deriv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), 0 ≤ deriv g t)
    (hg_bal : IntervalIntegrable (fun t ↦ balducciYearDensity P X x k t * g t)
      volume k (k + 1))
    (hg_udd : IntervalIntegrable (fun t ↦ uddYearDensity P X x k * g t) volume k (k + 1)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * g t ≤
      ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * g t :=
  integral_balducci_le_udd_of_monotoneOn hp
    (monotoneOn_of_deriv_nonneg (convex_Ico _ _) hg_diff.continuousOn
      (by rw [interior_Ico]; exact hg_diff.mono Set.Ioo_subset_Ico_self)
      (by simpa [interior_Ico] using hg_deriv))
    hg_bal hg_udd

/-- Finite-sum expectation dominance under Balducci vs. UDD for piecewise antitone payoffs on
yearly intervals $[k, k + 1)$. -/
theorem sum_integral_balducci_ge_udd_of_antitoneOn {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {s : Finset ℕ} {g : ℝ → ℝ}
    (hp : ∀ k ∈ s, 0 < oneYrSurv P X (x + k))
    (hg_anti : ∀ k ∈ s, AntitoneOn g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_bal : ∀ k ∈ s, IntervalIntegrable (fun t ↦ balducciYearDensity P X x k t * g t)
      volume k (k + 1))
    (hg_udd : ∀ k ∈ s, IntervalIntegrable (fun t ↦ uddYearDensity P X x k * g t)
      volume k (k + 1)) :
    ∑ k ∈ s, ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * g t ≤
      ∑ k ∈ s, ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * g t :=
  Finset.sum_le_sum fun k hk ↦
    integral_balducci_ge_udd_of_antitoneOn (hp k hk) (hg_anti k hk) (hg_bal k hk) (hg_udd k hk)

/-- Finite-sum expectation dominance under UDD vs. Balducci for piecewise monotone payoffs on
yearly intervals $[k, k + 1)$. -/
theorem sum_integral_balducci_le_udd_of_monotoneOn {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {s : Finset ℕ} {g : ℝ → ℝ}
    (hp : ∀ k ∈ s, 0 < oneYrSurv P X (x + k))
    (hg_mono : ∀ k ∈ s, MonotoneOn g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_bal : ∀ k ∈ s, IntervalIntegrable (fun t ↦ balducciYearDensity P X x k t * g t)
      volume k (k + 1))
    (hg_udd : ∀ k ∈ s, IntervalIntegrable (fun t ↦ uddYearDensity P X x k * g t)
      volume k (k + 1)) :
    ∑ k ∈ s, ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * g t ≤
      ∑ k ∈ s, ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * g t :=
  Finset.sum_le_sum fun k hk ↦
    integral_balducci_le_udd_of_monotoneOn (hp k hk) (hg_mono k hk) (hg_bal k hk) (hg_udd k hk)

private lemma yearIntervals_pairwiseDisjoint :
    Pairwise (Disjoint on fun k : ℕ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro m n hne
  wlog hmn : m < n with H
  · exact (H hne.symm (hne.lt_or_gt.resolve_left hmn)).symm
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro t hm hn
  have hm_lt : t < (m : ℝ) + 1 := hm.2
  have hn_ge : (n : ℝ) ≤ t := hn.1
  have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmn
  linarith

private lemma iUnion_yearIntervals_eq_Ici :
    (⋃ k : ℕ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.Ici (0 : ℝ) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨k, hk, _⟩
    exact (Nat.cast_nonneg k).trans hk
  · intro ht
    exact ⟨⌊t⌋₊, Nat.floor_le ht, Nat.lt_floor_add_one t⟩

private lemma hasSum_setIntegral_yearIntervals {f : ℕ → ℝ → ℝ}
    (hf : IntegrableOn (fun t ↦ f ⌊t⌋₊ t) (Set.Ioi 0)) :
    HasSum (fun k : ℕ ↦ ∫ t in (k : ℝ)..((k : ℝ) + 1), f k t)
      (∫ t in Set.Ioi (0 : ℝ), f ⌊t⌋₊ t) ∧
      (∀ k : ℕ, IntervalIntegrable (f k) volume k (k + 1)) := by
  have hf_Ici : IntegrableOn (fun t ↦ f ⌊t⌋₊ t) (Set.Ici 0) :=
    hf.congr_set_ae Ioi_ae_eq_Ici.symm
  have hf_union : IntegrableOn (fun t ↦ f ⌊t⌋₊ t) (⋃ k : ℕ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    rwa [iUnion_yearIntervals_eq_Ici]
  have hsum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) yearIntervals_pairwiseDisjoint
    hf_union
  have hIci_int : ∫ t in Set.Ioi (0 : ℝ), f ⌊t⌋₊ t =
      ∫ t in ⋃ k : ℕ, Set.Ico (k : ℝ) ((k : ℝ) + 1), f ⌊t⌋₊ t := by
    rw [iUnion_yearIntervals_eq_Ici]
    exact setIntegral_congr_set Ioi_ae_eq_Ici
  have hcongr : ∀ k : ℕ,
      ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), f ⌊t⌋₊ t =
        ∫ t in (k : ℝ)..((k : ℝ) + 1), f k t := by
    intro k
    have h1 : ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), f ⌊t⌋₊ t =
        ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), f k t := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1) |>.mpr ht]
    rw [h1, setIntegral_congr_set Ico_ae_eq_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hint_k : ∀ k : ℕ, IntervalIntegrable (f k) volume k (k + 1) := by
    intro k
    have hIco : IntegrableOn (fun t ↦ f ⌊t⌋₊ t) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) :=
      hf_Ici.mono_set fun t ht ↦ (Nat.cast_nonneg k).trans ht.1
    have hIco_k : IntegrableOn (f k) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) :=
      hIco.congr_fun (fun t ht ↦ by
        dsimp only
        rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1) |>.mpr ht]) measurableSet_Ico
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hIco_k.congr_set_ae Ico_ae_eq_Ioc.symm
  refine ⟨?_, hint_k⟩
  rw [hIci_int]
  exact hsum.congr_fun (fun k ↦ (hcongr k).symm)

/-- Whole-life (`Ioi 0`) expectation dominance under Balducci vs. UDD for piecewise antitone
payoffs. -/
theorem setIntegral_Ioi_balducci_ge_udd_of_antitoneOn {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {g : ℝ → ℝ}
    (hp : ∀ k : ℕ, 0 < oneYrSurv P X (x + k))
    (hg_anti : ∀ k : ℕ, AntitoneOn g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_bal : IntegrableOn (fun t ↦ balducciYearDensity P X x ⌊t⌋₊ t * g t) (Set.Ioi 0))
    (hg_udd : IntegrableOn (fun t ↦ uddYearDensity P X x ⌊t⌋₊ * g t) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), uddYearDensity P X x ⌊t⌋₊ * g t ≤
      ∫ t in Set.Ioi (0 : ℝ), balducciYearDensity P X x ⌊t⌋₊ t * g t := by
  obtain ⟨hsum_bal, hint_bal⟩ :=
    hasSum_setIntegral_yearIntervals (f := fun k t ↦ balducciYearDensity P X x k t * g t) hg_bal
  obtain ⟨hsum_udd, hint_udd⟩ :=
    hasSum_setIntegral_yearIntervals (f := fun k t ↦ uddYearDensity P X x k * g t) hg_udd
  rw [← hsum_udd.tsum_eq, ← hsum_bal.tsum_eq]
  exact hsum_udd.summable.tsum_le_tsum
    (fun k ↦ integral_balducci_ge_udd_of_antitoneOn (hp k) (hg_anti k) (hint_bal k) (hint_udd k))
    hsum_bal.summable

/-- Whole-life (`Ioi 0`) expectation dominance under UDD vs. Balducci for piecewise monotone
payoffs. -/
theorem setIntegral_Ioi_balducci_le_udd_of_monotoneOn {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {g : ℝ → ℝ}
    (hp : ∀ k : ℕ, 0 < oneYrSurv P X (x + k))
    (hg_mono : ∀ k : ℕ, MonotoneOn g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_bal : IntegrableOn (fun t ↦ balducciYearDensity P X x ⌊t⌋₊ t * g t) (Set.Ioi 0))
    (hg_udd : IntegrableOn (fun t ↦ uddYearDensity P X x ⌊t⌋₊ * g t) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), balducciYearDensity P X x ⌊t⌋₊ t * g t ≤
      ∫ t in Set.Ioi (0 : ℝ), uddYearDensity P X x ⌊t⌋₊ * g t := by
  obtain ⟨hsum_bal, hint_bal⟩ :=
    hasSum_setIntegral_yearIntervals (f := fun k t ↦ balducciYearDensity P X x k t * g t) hg_bal
  obtain ⟨hsum_udd, hint_udd⟩ :=
    hasSum_setIntegral_yearIntervals (f := fun k t ↦ uddYearDensity P X x k * g t) hg_udd
  rw [← hsum_udd.tsum_eq, ← hsum_bal.tsum_eq]
  exact hsum_bal.summable.tsum_le_tsum
    (fun k ↦ integral_balducci_le_udd_of_monotoneOn (hp k) (hg_mono k) (hint_bal k) (hint_udd k))
    hsum_udd.summable

/-- Whole-life (`Ioi 0`) expectation dominance under Balducci vs. UDD for piecewise differentiable
payoffs with nonpositive derivative on each $[k, k + 1)$. -/
theorem setIntegral_Ioi_balducci_ge_udd_of_deriv_nonpos {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {g : ℝ → ℝ}
    (hp : ∀ k : ℕ, 0 < oneYrSurv P X (x + k))
    (hg_diff : ∀ k : ℕ, DifferentiableOn ℝ g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_deriv : ∀ k : ℕ, ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), deriv g t ≤ 0)
    (hg_bal : IntegrableOn (fun t ↦ balducciYearDensity P X x ⌊t⌋₊ t * g t) (Set.Ioi 0))
    (hg_udd : IntegrableOn (fun t ↦ uddYearDensity P X x ⌊t⌋₊ * g t) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), uddYearDensity P X x ⌊t⌋₊ * g t ≤
      ∫ t in Set.Ioi (0 : ℝ), balducciYearDensity P X x ⌊t⌋₊ t * g t :=
  setIntegral_Ioi_balducci_ge_udd_of_antitoneOn hp
    (fun k ↦ antitoneOn_of_deriv_nonpos (convex_Ico _ _) (hg_diff k).continuousOn
      (by rw [interior_Ico]; exact (hg_diff k).mono Set.Ioo_subset_Ico_self)
      (by simpa [interior_Ico] using hg_deriv k))
    hg_bal hg_udd

/-- Whole-life (`Ioi 0`) expectation dominance under UDD vs. Balducci for piecewise differentiable
payoffs with nonnegative derivative on each $[k, k + 1)$. -/
theorem setIntegral_Ioi_balducci_le_udd_of_deriv_nonneg {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {x : ℝ} {g : ℝ → ℝ}
    (hp : ∀ k : ℕ, 0 < oneYrSurv P X (x + k))
    (hg_diff : ∀ k : ℕ, DifferentiableOn ℝ g (Set.Ico (k : ℝ) ((k : ℝ) + 1)))
    (hg_deriv : ∀ k : ℕ, ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), 0 ≤ deriv g t)
    (hg_bal : IntegrableOn (fun t ↦ balducciYearDensity P X x ⌊t⌋₊ t * g t) (Set.Ioi 0))
    (hg_udd : IntegrableOn (fun t ↦ uddYearDensity P X x ⌊t⌋₊ * g t) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), balducciYearDensity P X x ⌊t⌋₊ t * g t ≤
      ∫ t in Set.Ioi (0 : ℝ), uddYearDensity P X x ⌊t⌋₊ * g t :=
  setIntegral_Ioi_balducci_le_udd_of_monotoneOn hp
    (fun k ↦ monotoneOn_of_deriv_nonneg (convex_Ico _ _) (hg_diff k).continuousOn
      (by rw [interior_Ico]; exact (hg_diff k).mono Set.Ioo_subset_Ico_self)
      (by simpa [interior_Ico] using hg_deriv k))
    hg_bal hg_udd

private lemma antitone_discountFactor_rpow {i : ℝ} (hi : 0 ≤ i) :
    Antitone (fun t : ℝ ↦ discountFactor i ^ t) := by
  have hpos : 0 < discountFactor i := discountFactor_pos (by linarith)
  have hle : discountFactor i ≤ 1 := by
    rw [discountFactor_def]
    exact inv_le_one_of_one_le₀ (by linarith)
  exact Real.antitone_rpow_of_base_le_one hpos hle

private lemma continuous_discountFactor_rpow {i : ℝ} (hi : -1 < i) :
    Continuous (fun t : ℝ ↦ discountFactor i ^ t) :=
  continuous_const.rpow continuous_id (fun _ ↦ Or.inl (discountFactor_pos hi).ne')

/-- Single-year net single premium dominance under Balducci vs. UDD for the discount multiplier
$\nu^t = (1 + i)^{-t}$ with $i \ge 0$. -/
theorem intervalIntegral_discountFactor_balducci_ge_udd {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {i x : ℝ} {k : ℕ} (hi : 0 ≤ i) (hp : 0 < oneYrSurv P X (x + k)) :
    ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * discountFactor i ^ t ≤
      ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * discountFactor i ^ t := by
  have hi' : -1 < i := by linarith
  have hc := continuous_discountFactor_rpow hi'
  refine integral_balducci_ge_udd_of_antitoneOn hp
    ((antitone_discountFactor_rpow hi).antitoneOn _) ?_ ?_
  · exact ((continuousOn_balducciYearDensity hp).mul hc.continuousOn).intervalIntegrable_of_Icc
      (by linarith)
  · exact (continuous_const.mul hc).intervalIntegrable k ((k : ℝ) + 1)

/-- Finite-sum net single premium dominance under Balducci vs. UDD for the discount multiplier
$\nu^t = (1 + i)^{-t}$ with $i \ge 0$. -/
theorem sum_integral_discountFactor_balducci_ge_udd {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {i x : ℝ} {s : Finset ℕ} (hi : 0 ≤ i)
    (hp : ∀ k ∈ s, 0 < oneYrSurv P X (x + k)) :
    ∑ k ∈ s, ∫ t in (k : ℝ)..((k : ℝ) + 1), uddYearDensity P X x k * discountFactor i ^ t ≤
      ∑ k ∈ s,
        ∫ t in (k : ℝ)..((k : ℝ) + 1), balducciYearDensity P X x k t * discountFactor i ^ t :=
  Finset.sum_le_sum fun k hk ↦ intervalIntegral_discountFactor_balducci_ge_udd hi (hp k hk)

private lemma summable_deferredOneYrMort (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ)
    (x : ℝ) : Summable (fun k : ℕ ↦ deferredOneYrMort P X x k) := by
  refine summable_of_sum_range_le (fun k ↦ deferredOneYrMort_nonneg P X x k)
    (c := condSurvival P X x 0) fun n ↦ ?_
  have hsum : ∑ k ∈ Finset.range n, deferredOneYrMort P X x k =
      condSurvival P X x 0 - condSurvival P X x n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, deferredOneYrMort_def]
      push_cast
      ring
  rw [hsum]
  exact sub_le_self _ (condSurvival_nonneg P X x n)

private lemma integrableOn_piecewise_mul_discountFactor {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {i x : ℝ} (hi : 0 ≤ i) {f : ℕ → ℝ → ℝ}
    (hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Set.Icc (k : ℝ) ((k : ℝ) + 1)))
    (hf_nonneg : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ f k t)
    (hf_int : ∀ k : ℕ, ∫ t in (k : ℝ)..((k : ℝ) + 1), f k t = deferredOneYrMort P X x k) :
    IntegrableOn (fun t ↦ f ⌊t⌋₊ t * discountFactor i ^ t) (Set.Ioi 0) := by
  have hi' : -1 < i := by linarith
  have hc := continuous_discountFactor_rpow hi'
  have hrpow_le : ∀ t : ℝ, 0 ≤ t → discountFactor i ^ t ≤ 1 := fun t ht ↦ by
    simpa using antitone_discountFactor_rpow hi ht
  have hrpow_nonneg : ∀ t : ℝ, 0 ≤ discountFactor i ^ t := fun t ↦
    Real.rpow_nonneg (discountFactor_nonneg (by linarith)) t
  have hint_k : ∀ k : ℕ, IntegrableOn (fun t ↦ f k t * discountFactor i ^ t)
      (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := fun k ↦
    (((hf_cont k).mul hc.continuousOn).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  refine IntegrableOn.mono_set ?_ Set.Ioi_subset_Ici_self
  rw [← iUnion_yearIntervals_eq_Ici]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k ↦ ?_) ?_
  · exact (hint_k k).congr_fun (fun t ht ↦ by
      dsimp only
      rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1) |>.mpr ht]) measurableSet_Ico
  · refine (summable_deferredOneYrMort P X x).of_nonneg_of_le
      (fun k ↦ setIntegral_nonneg (s := Set.Ico (k : ℝ) ((k : ℝ) + 1))
        measurableSet_Ico fun t _ ↦ norm_nonneg _) fun k ↦ ?_
    have hf_Ico : IntegrableOn (f k) (Set.Ico (k : ℝ) ((k : ℝ) + 1)) :=
      ((hf_cont k).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    calc
      ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖f ⌊t⌋₊ t * discountFactor i ^ t‖
          = ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), f k t * discountFactor i ^ t := by
            refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
            rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1) |>.mpr ht,
              Real.norm_of_nonneg (mul_nonneg (hf_nonneg k t) (hrpow_nonneg t))]
      _ ≤ ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), f k t := by
            refine setIntegral_mono_on (hint_k k) hf_Ico measurableSet_Ico fun t ht ↦ ?_
            exact mul_le_of_le_one_right (hf_nonneg k t)
              (hrpow_le t ((Nat.cast_nonneg k).trans ht.1))
      _ = deferredOneYrMort P X x k := by
            rw [setIntegral_congr_set Ico_ae_eq_Ioc,
              ← intervalIntegral.integral_of_le (by linarith), hf_int k]

/-- Whole-life net single premium dominance under Balducci vs. UDD for nonnegative interest rate
$i \ge 0$ and discount multiplier $\nu^t = (1 + i)^{-t}$. -/
theorem integral_discountFactor_balducci_ge_udd {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {i x : ℝ} (hi : 0 ≤ i) (hp : ∀ k : ℕ, 0 < oneYrSurv P X (x + k)) :
    ∫ t in Set.Ioi (0 : ℝ), uddYearDensity P X x ⌊t⌋₊ * discountFactor i ^ t ≤
      ∫ t in Set.Ioi (0 : ℝ), balducciYearDensity P X x ⌊t⌋₊ t * discountFactor i ^ t := by
  have hbal_int :
      IntegrableOn (fun t : ℝ ↦ balducciYearDensity P X x ⌊t⌋₊ t * discountFactor i ^ t)
        (Set.Ioi (0 : ℝ)) :=
    integrableOn_piecewise_mul_discountFactor (f := balducciYearDensity P X x) hi
      (fun k ↦ continuousOn_balducciYearDensity (hp k))
      (fun k t ↦ balducciYearDensity_nonneg P X x k t)
      (fun k ↦ integral_balducciYearDensity (hp k))
  have hudd_int :
      IntegrableOn (fun t : ℝ ↦ uddYearDensity P X x ⌊t⌋₊ * discountFactor i ^ t)
        (Set.Ioi (0 : ℝ)) :=
    integrableOn_piecewise_mul_discountFactor (f := fun k _ ↦ uddYearDensity P X x k) hi
      (fun _ ↦ continuousOn_const)
      (fun k _ ↦ uddYearDensity_nonneg P X x k)
      (fun k ↦ integral_uddYearDensity P X x k)
  exact setIntegral_Ioi_balducci_ge_udd_of_antitoneOn hp
    (fun _ ↦ (antitone_discountFactor_rpow hi).antitoneOn _) hbal_int hudd_int

end BalducciVsUDD

end Papers.arxiv_2501_03794

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Rupture in Aperiodic
   Nonlinear Oscillators: Theory and Simulation", arXiv:2512.00121,
   https://arxiv.org/abs/2512.00121v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2512_00121.RuptureOptimization

/-!
# Invariant Tube Cross-Section Geometry, Closedness Before Rupture, and Horseshoe Opening

Formalization of the geometric structure of the sampled $(z, p)$ tube cross-sections
$I_s(z, p, n) = K$ before and after the critical rupture index $n_{\mathrm{crit}}$ from
Section 2 and Section 3 of Johannes Hagel,
*Tube Rupture in Aperiodic Nonlinear Oscillators: Theory and Simulation* (`arXiv:2512.00121`).

## Main declarations

* `radialCubic_pos_no_doubleRoot_of_cos_nonneg` and `existsUnique_radialCubic_root_of_cos_nonneg`:
  for all sampling indices $n \in \mathbb{R}$, the right half-plane $\cos\varphi \ge 0$ ($z \ge 0$)
  admits a unique positive radial crossing and never develops a double root.
* `signedCbrt_mul_cos_sq_lt_cubicCoeffB`, `radialCubic_eval_ruptureRadius_pos`,
  `radialCubic_no_doubleRoot_before_rupture`, `existsUnique_inner_root_before_rupture`, and
  `tube_closed_before_rupture`: for every $0 \le n < n_{\mathrm{crit}}$ in the sub-separatrix
  regime $0 < C < y_0^3$, the radial cubic satisfies $B(\varphi, n) > C^{1/3}\cos^2\varphi$,
  possesses a unique inner root in $(0, r^*(\varphi))$ in every left-half-plane direction, avoids
  all nonzero double roots, and admits a uniform positive radius bound enclosing the entire closed
  inner cross-section across all angles $\varphi \in \mathbb{R}$.
* `horseshoe_opening_critAngleQ3` and `horseshoe_opening_sector`: for every
  $n > n_{\mathrm{crit}}$, the radial cubic becomes strictly negative for all $r \ge 0$ along
  $\varphi = \varphi_{\mathrm{Q3}}$ and throughout an entire open angular sector around
  $\varphi_{\mathrm{Q3}}$, establishing the horseshoe opening on the $z < 0, p < 0$ side.
* `unperturbed_negative_crossing`: for any positive sub-separatrix initial condition
  $0 < z_0 < \frac{1}{2} y_0^{5/2}$, the closed unperturbed oval $I_0(z, p) = K$ around the origin
  passes continuously across $p = 0$ at a negative displacement $z_1 \in (-y_0^{5/2}, -z_0)$.

## Source correspondence

* Subsection 2.1 (`paper3.tex`, lines 490–528, 575–609): connection between positive-$z_0$
  initial data and negative-$z$ rupture direction, absence of right-half-plane double roots.
* Subsection 2.3 and Section 3 (`paper3.tex`, lines 752–831, Fig. 4): closed invariant tube
  sections for $0 \le n < n_{\mathrm{crit}}$ and horseshoe opening for $n > n_{\mathrm{crit}}$.

## Formalization Notes

* Subsection 2.1 (`paper3.tex`, lines 496–500): Criterion 2 claims that for $z_0 > 0$, branches
  with $z < 0$ are ruled out by consistency with $(z_0, 0)$. The theorem
  `unperturbed_negative_crossing` proves that the closed invariant curve around the origin
  continuously crosses $p = 0$ in $(-y_0^{5/2}, 0)$, connecting $(z_0, 0)$ to the negative-$z$
  flank (see `ValidityAndBenchmarks` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### Right Half-Plane Uniqueness and Non-Rupture for All Sampling Indices -/

private lemma cubicCoeffB_cos_zero (y₀ ε φ n : ℝ) (hcos : Real.cos φ = 0) :
    cubicCoeffB y₀ ε φ n = y₀ := by
  rw [cubicCoeffB_def, Real.sin_two_mul, hcos]
  ring

/-- In the right half-plane $\cos\varphi \ge 0$ ($z \ge 0$), the radial depressed cubic never
develops a positive double root for any sampling index $n \in \mathbb{R}$. -/
theorem radialCubic_pos_no_doubleRoot_of_cos_nonneg {y₀ ε z₀ φ n r : ℝ}
    (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0) (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hcos : 0 ≤ Real.cos φ) (hr : 0 < r)
    (heval : (radialCubic y₀ ε z₀ φ n).toPoly.eval r = 0)
    (hderiv : depressedCubicDeriv (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) r = 0) :
    False := by
  rcases hcos.eq_or_lt with hcos0 | hcos_pos
  · have hA0 : cubicCoeffA y₀ φ = 0 := by rw [cubicCoeffA_def, ← hcos0]; ring
    have hBy : cubicCoeffB y₀ ε φ n = y₀ := cubicCoeffB_cos_zero y₀ ε φ n hcos0.symm
    rw [depressedCubicDeriv_def, hA0, hBy] at hderiv
    nlinarith
  · have hA_pos : 0 < cubicCoeffA y₀ φ := by
      rw [cubicCoeffA_def]
      have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
      positivity
    have hD_neg : cubicCoeffD y₀ z₀ < 0 := cubicCoeffD_neg hy₀ hz₀ hwell
    rcases (depressedCubicDeriv_eq_zero_iff hA_pos.ne' r).mp hderiv with rfl | rfl
    · exact lt_irrefl 0 hr
    · have hB_neg : cubicCoeffB y₀ ε φ n < 0 := by
        rw [ruptureRadius_def] at hr
        have h3A : 0 < 3 * cubicCoeffA y₀ φ := by positivity
        rw [div_pos_iff] at hr
        rcases hr with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
      rw [radialCubic_def, depressedCubic_toPoly_eval, depressedCubicEval_ruptureRadius hA_pos.ne']
        at heval
      have hB3_neg : cubicCoeffB y₀ ε φ n ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hB_neg
      have hA2_pos : 0 < cubicCoeffA y₀ φ ^ 2 := sq_pos_of_pos hA_pos
      have hterm_neg :
          4 / 27 * (cubicCoeffB y₀ ε φ n ^ 3 / cubicCoeffA y₀ φ ^ 2) < 0 := by
        exact mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos hB3_neg hA2_pos)
      linarith

private lemma radialCubic_eval_diff_identity (A B D r₁ r₂ : ℝ) :
    r₂ ^ 2 * depressedCubicEval A B D r₁ - r₁ ^ 2 * depressedCubicEval A B D r₂ =
      (r₂ - r₁) * (D * (r₁ + r₂) - A * r₁ ^ 2 * r₂ ^ 2) := by
  rw [depressedCubicEval_def, depressedCubicEval_def]
  ring

/-- Uniqueness and existence of a positive radial crossing in every right-half-plane direction
$\cos\varphi \ge 0$ ($z \ge 0$) for any sampling index $n \in \mathbb{R}$. -/
theorem existsUnique_radialCubic_root_of_cos_nonneg {y₀ ε z₀ φ n : ℝ}
    (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0) (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hcos : 0 ≤ Real.cos φ) :
    ∃! r : ℝ, 0 < r ∧ (radialCubic y₀ ε z₀ φ n).toPoly.eval r = 0 := by
  set A := cubicCoeffA y₀ φ
  set B := cubicCoeffB y₀ ε φ n
  set D := cubicCoeffD y₀ z₀
  have hD_neg : D < 0 := cubicCoeffD_neg hy₀ hz₀ hwell
  have hA_nonneg : 0 ≤ A := by
    change 0 ≤ cubicCoeffA y₀ φ
    rw [cubicCoeffA_def]
    have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
    positivity
  have hex : ∃ r : ℝ, 0 < r ∧ (radialCubic y₀ ε z₀ φ n).toPoly.eval r = 0 := by
    have hcont : Continuous (fun r : ℝ ↦ depressedCubicEval A B D r) := by
      simp only [depressedCubicEval_def]
      fun_prop
    rcases hcos.eq_or_lt with hcos0 | hcos_pos
    · have hA0 : A = 0 := by
        change cubicCoeffA y₀ φ = 0
        rw [cubicCoeffA_def, ← hcos0]
        ring
      have hBy : B = y₀ := cubicCoeffB_cos_zero y₀ ε φ n hcos0.symm
      set R := Real.sqrt ((-D + 1) / y₀) + 1
      have hR_pos : 0 < R := by positivity
      have hR_sq : (-D + 1) / y₀ ≤ R ^ 2 := by
        have h1 : 0 ≤ (-D + 1) / y₀ := div_nonneg (by linarith) hy₀.le
        have h2 : Real.sqrt ((-D + 1) / y₀) ≤ R := by linarith
        calc
          (-D + 1) / y₀ = Real.sqrt ((-D + 1) / y₀) ^ 2 := (Real.sq_sqrt h1).symm
          _ ≤ R ^ 2 := by nlinarith [Real.sqrt_nonneg ((-D + 1) / y₀)]
      have hFR : 0 ≤ depressedCubicEval A B D R := by
        rw [depressedCubicEval_def, hA0, hBy, zero_mul, zero_add]
        have hmul : -D + 1 ≤ y₀ * R ^ 2 := by
          rwa [div_le_iff₀ hy₀, mul_comm] at hR_sq
        linarith
      have hF0 : depressedCubicEval A B D 0 ≤ 0 := by rw [depressedCubicEval_zero]; exact hD_neg.le
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hR_pos.le hcont.continuousOn
        ⟨hF0, hFR⟩
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
        · dsimp only at hr_eq
          rw [depressedCubicEval_zero] at hr_eq
          linarith
        · exact hlt
      refine ⟨r, hr_pos, ?_⟩
      simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr_eq
    · have hA_pos : 0 < A := by
        change 0 < cubicCoeffA y₀ φ
        rw [cubicCoeffA_def]
        have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
        positivity
      set R := max 1 ((|B| + |D| + 1) / A)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hR2 : (|B| + |D| + 1) / A ≤ R := le_max_right _ _
      have hAR : |B| + |D| + 1 ≤ A * R := (div_le_iff₀' hA_pos).mp hR2
      have hFR : 0 ≤ depressedCubicEval A B D R := by
        rw [depressedCubicEval_def]
        have hR2_ge : 1 ≤ R ^ 2 := by nlinarith
        have hBR : -|B| ≤ B := neg_abs_le B
        have hDR : -|D| ≤ D := neg_abs_le D
        have hstep1 : |D| + 1 ≤ A * R + B := by linarith
        nlinarith
      have hF0 : depressedCubicEval A B D 0 ≤ 0 := by rw [depressedCubicEval_zero]; exact hD_neg.le
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc (by linarith) hcont.continuousOn ⟨hF0, hFR⟩
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
        · dsimp only at hr_eq
          rw [depressedCubicEval_zero] at hr_eq
          linarith
        · exact hlt
      refine ⟨r, hr_pos, ?_⟩
      simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr_eq
  obtain ⟨r, hr_pos, hr_eq⟩ := hex
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  by_contra hne
  have h1 : depressedCubicEval A B D r = 0 := by
    simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr_eq
  have h2 : depressedCubicEval A B D r' = 0 := by
    simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr'_eq
  have hid := radialCubic_eval_diff_identity A B D r r'
  rw [h1, h2, mul_zero, mul_zero, sub_zero] at hid
  have hsub_ne : r' - r ≠ 0 := sub_ne_zero.mpr hne
  have hfac : D * (r + r') - A * r ^ 2 * r' ^ 2 = 0 :=
    (mul_eq_zero.mp hid.symm).resolve_left hsub_ne
  have hterm1 : D * (r + r') < 0 := mul_neg_of_neg_of_pos hD_neg (by linarith)
  have hterm2 : 0 ≤ A * r ^ 2 * r' ^ 2 := by positivity
  linarith

/-! ### Left Half-Plane Bounded Inner Root and Closed Tube for $0 \le n < n_{\mathrm{crit}}$ -/

private lemma signedCbrt_ruptureParamC_lt_of {y₀ z₀ : ℝ} (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := by
  calc
    Real.signedCbrt (ruptureParamC y₀ z₀) < Real.signedCbrt (y₀ ^ 3) :=
      Real.strictMono_signedCbrt hCy
    _ = y₀ := Real.signedCbrt_cube y₀

/-- Global lower bound on $y_0 - C^{1/3}\cos^2\varphi$: for $y_0 > 0$ and $C < y_0^3$,
$$\sqrt{y_0(y_0 - C^{1/3})} \, \sin(2\varphi) \le y_0 - C^{1/3}\cos^2\varphi$$
for every angle $\varphi \in \mathbb{R}$. -/
theorem sqrt_mul_sin_two_mul_le {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) (φ : ℝ) :
    Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) * Real.sin (2 * φ) ≤
      y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 := by
  have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ :=
    signedCbrt_ruptureParamC_lt_of hCy
  have hnum : 0 < y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 := by
    by_cases hc : 0 ≤ Real.signedCbrt (ruptureParamC y₀ z₀)
    · have hle : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤
          Real.signedCbrt (ruptureParamC y₀ z₀) := by nlinarith [Real.cos_sq_le_one φ]
      linarith
    · push Not at hc
      have hnp : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
      linarith
  rcases le_or_gt (Real.sin (2 * φ)) 0 with hsin | hsin
  · have hle0 :
        Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) * Real.sin (2 * φ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hsin
    linarith
  · have hge := reducedRuptureFn_ge_sqrt hy₀ hCy hsin
    rw [reducedRuptureFn_def, le_div_iff₀ hsin] at hge
    exact hge

/-- Strict gap $y_0 - \sqrt{y_0(y_0 - C^{1/3})} > 0$ whenever $y_0 > 0$ and $0 < C < y_0^3$. -/
theorem sub_sqrt_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hC0 : 0 < ruptureParamC y₀ z₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3) :
    0 < y₀ - Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) := by
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hlt : y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)) < y₀ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) < y₀ := by
    calc
      Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) < Real.sqrt (y₀ ^ 2) :=
        Real.sqrt_lt_sqrt (mul_nonneg hy₀.le (by linarith [signedCbrt_ruptureParamC_lt_of hCy])) hlt
      _ = y₀ := Real.sqrt_sq hy₀.le
  linarith

/-- Uniform lower bound on the quadratic coefficient $B(\varphi, n)$ and strict separation above
$C^{1/3}\cos^2\varphi$ for all sampling indices $0 \le n < n_{\mathrm{crit}}$. -/
theorem signedCbrt_mul_cos_sq_lt_cubicCoeffB {y₀ ε z₀ φ n : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (hn0 : 0 ≤ n) (hn : n < criticalRuptureIndex y₀ ε z₀) :
    Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 < cubicCoeffB y₀ ε φ n ∧
      y₀ - Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) <
        cubicCoeffB y₀ ε φ n := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hy6 : 0 < y₀ ^ 6 := pow_pos hy₀ 6
  have hpref : 0 < 5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) := by positivity
  have hbound : 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) <
      Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) := by
    rw [criticalRuptureIndex_def] at hn
    have hmul :
        (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * n <
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) *
            (96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) *
              Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)))) :=
      mul_lt_mul_of_pos_left hn hpref
    have hcancel :
        (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) *
            (96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) *
              Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)))) =
          Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) := by
      field_simp
    have hmatch :
        5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) =
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * n := by ring
    linarith
  have hc0_nonneg : 0 ≤ 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) := by positivity
  refine ⟨?_, ?_⟩
  · have hle := sqrt_mul_sin_two_mul_le hy₀ hCy φ
    rw [cubicCoeffB_def]
    rcases le_or_gt (Real.sin (2 * φ)) 0 with hsin | hsin
    · have hnonpos : 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * Real.sin (2 * φ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc0_nonneg hsin
      have hcy : Real.signedCbrt (ruptureParamC y₀ z₀) < y₀ := signedCbrt_ruptureParamC_lt_of hCy
      have hle_cos :
          Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 < y₀ := by
        by_cases hc : 0 ≤ Real.signedCbrt (ruptureParamC y₀ z₀)
        · have : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤
              Real.signedCbrt (ruptureParamC y₀ z₀) := by nlinarith [Real.cos_sq_le_one φ]
          linarith
        · push Not at hc
          have : Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
          linarith
      linarith
    · have hstrict : 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * Real.sin (2 * φ) <
          Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀))) * Real.sin (2 * φ) :=
        mul_lt_mul_of_pos_right hbound hsin
      linarith
  · rw [cubicCoeffB_def]
    have hsin1 : Real.sin (2 * φ) ≤ 1 := Real.sin_le_one (2 * φ)
    have hprod : 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * Real.sin (2 * φ) ≤
        5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) := by
      nlinarith
    linarith

private lemma cubicCoeffA_neg_of_cos_neg {y₀ φ : ℝ} (hy₀ : 0 < y₀) (hcos : Real.cos φ < 0) :
    cubicCoeffA y₀ φ < 0 := by
  rw [cubicCoeffA_def]
  have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) (Odd.pow_neg (by decide : Odd 3) hcos))
    (by positivity)

/-- Strict positivity of the radial cubic at its critical radius $r^*(\varphi)$ in every
left-half-plane angle $\cos\varphi < 0$ prior to rupture ($0 \le n < n_{\mathrm{crit}}$). -/
theorem radialCubic_eval_ruptureRadius_pos {y₀ ε z₀ φ n : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (hn0 : 0 ≤ n) (hn : n < criticalRuptureIndex y₀ ε z₀) (hcos : Real.cos φ < 0) :
    0 < ruptureRadius (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) ∧
      0 < (radialCubic y₀ ε z₀ φ n).toPoly.eval
        (ruptureRadius (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n)) := by
  have hC0 : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
  have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
  have hA_neg : cubicCoeffA y₀ φ < 0 := cubicCoeffA_neg_of_cos_neg hy₀ hcos
  obtain ⟨hB_gt, _⟩ := signedCbrt_mul_cos_sq_lt_cubicCoeffB hy₀ hε hCy hn0 hn
  have hB_pos : 0 < cubicCoeffB y₀ ε φ n := by
    have : 0 ≤ Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 :=
      mul_nonneg hc0.le (sq_nonneg _)
    linarith
  have hr_pos : 0 < ruptureRadius (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) := by
    rw [ruptureRadius_def]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hB3 :
      (Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) ^ 3 <
        cubicCoeffB y₀ ε φ n ^ 3 :=
    pow_lt_pow_left₀ hB_gt (mul_nonneg hc0.le (sq_nonneg _)) (by norm_num)
  have hCcos6 :
      (Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) ^ 3 =
        ruptureParamC y₀ z₀ * Real.cos φ ^ 6 := by
    rw [mul_pow, Real.signedCbrt_pow_three]
    ring
  have h27DA :
      -(27 / 4) * cubicCoeffD y₀ z₀ * cubicCoeffA y₀ φ ^ 2 =
        ruptureParamC y₀ z₀ * Real.cos φ ^ 6 := by
    rw [cubicCoeffD_def, cubicCoeffA_def,
      ← neg_twentySeven_div_four_polar_coeff_eq (y₀ := y₀) (z₀ := z₀) (c := Real.cos φ) hy₀]
    ring
  have heval_pos :
      0 < (radialCubic y₀ ε z₀ φ n).toPoly.eval
        (ruptureRadius (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n)) := by
    rw [radialCubic_def, depressedCubic_toPoly_eval, depressedCubicEval_ruptureRadius hA_neg.ne]
    have hA2_pos : 0 < cubicCoeffA y₀ φ ^ 2 := sq_pos_of_neg hA_neg
    have hnum : 0 < 27 * cubicCoeffA y₀ φ ^ 2 * cubicCoeffD y₀ z₀ +
        4 * cubicCoeffB y₀ ε φ n ^ 3 := by
      have h4 : 4 * (-(27 / 4) * cubicCoeffD y₀ z₀ * cubicCoeffA y₀ φ ^ 2) =
          -(27 * cubicCoeffA y₀ φ ^ 2 * cubicCoeffD y₀ z₀) := by ring
      linarith
    have hden : 0 < 27 * cubicCoeffA y₀ φ ^ 2 := by positivity
    have hfrac : 0 < (27 * cubicCoeffA y₀ φ ^ 2 * cubicCoeffD y₀ z₀ +
        4 * cubicCoeffB y₀ ε φ n ^ 3) / (27 * cubicCoeffA y₀ φ ^ 2) := div_pos hnum hden
    convert hfrac using 1
    field_simp [hA_neg.ne]
  exact ⟨hr_pos, heval_pos⟩

/-- Complete absence of nonzero double real roots anywhere on the cross-section prior to rupture
($0 \le n < n_{\mathrm{crit}}$). -/
theorem radialCubic_no_doubleRoot_before_rupture {y₀ ε z₀ φ n : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (hn0 : 0 ≤ n) (hn : n < criticalRuptureIndex y₀ ε z₀) :
    ¬ ∃ r ≠ 0, (radialCubic y₀ ε z₀ φ n).toPoly.eval r = 0 ∧
        depressedCubicDeriv (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) r = 0 := by
  rintro ⟨r, hr0, heval, hderiv⟩
  by_cases hcos : Real.cos φ = 0
  · have hA0 : cubicCoeffA y₀ φ = 0 := by rw [cubicCoeffA_def, hcos]; ring
    have hBy : cubicCoeffB y₀ ε φ n = y₀ := cubicCoeffB_cos_zero y₀ ε φ n hcos
    rw [depressedCubicDeriv_def, hA0, hBy] at hderiv
    have hy2 : 2 * y₀ ≠ 0 := by linarith
    have : r = 0 := by
      have hmul : 2 * y₀ * r = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hy2
    exact hr0 this
  · have hD : cubicCoeffD y₀ z₀ ≠ 0 := (cubicCoeffD_neg hy₀ hz₀ hwell).ne
    have hB := (radialCubic_doubleRoot_iff hy₀ hcos hD).mp ⟨r, hr0, heval, hderiv⟩
    obtain ⟨hB_gt, _⟩ := signedCbrt_mul_cos_sq_lt_cubicCoeffB hy₀ hε hCy hn0 hn
    linarith

private lemma depressedCubic_strictMono_le_ruptureRadius {A B D r₁ r₂ : ℝ}
    (hA : A < 0) (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (h2 : r₂ ≤ ruptureRadius A B) :
    depressedCubicEval A B D r₁ < depressedCubicEval A B D r₂ := by
  set x := 2 * B + 3 * A * r₁
  set y := 2 * B + 3 * A * r₂
  have hx_pos : 0 < x := by
    have : r₁ < -(2 * B) / (3 * A) :=
      lt_of_lt_of_le h12 (by simpa only [ruptureRadius_def] using h2)
    have h3A_neg : 3 * A < 0 := by linarith
    linarith [(lt_div_iff_of_neg h3A_neg).mp this]
  have hy_nonneg : 0 ≤ y := by
    have h3A_neg : 3 * A < 0 := by linarith
    linarith [(le_div_iff_of_neg h3A_neg).mp (by simpa only [ruptureRadius_def] using h2)]
  have hx_lt : x < 2 * B := by nlinarith
  have hy_lt : y < 2 * B := by nlinarith
  have hpoly_pos : 0 < 3 * B * (x + y) - (x ^ 2 + x * y + y ^ 2) := by
    have hid : 3 * B * (x + y) - (x ^ 2 + x * y + y ^ 2) =
        x * (2 * B - x) + y * (2 * B - y) + (1 / 2) * x * (2 * B - y) +
          (1 / 2) * y * (2 * B - x) := by ring
    rw [hid]
    have t1 : 0 < x * (2 * B - x) := mul_pos hx_pos (by linarith)
    have t2 : 0 ≤ y * (2 * B - y) := mul_nonneg hy_nonneg (by linarith)
    have t3 : 0 < (1 / 2) * x * (2 * B - y) := by positivity
    have t4 : 0 ≤ (1 / 2) * y * (2 * B - x) := by positivity
    linarith
  have hdiff_id :
      (-9 * A) * (A * (r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2) + B * (r₂ + r₁)) =
        3 * B * (x + y) - (x ^ 2 + x * y + y ^ 2) := by
    dsimp [x, y]
    ring
  have hfac_pos : 0 < A * (r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2) + B * (r₂ + r₁) := by
    have h9A : 0 < -9 * A := by linarith
    nlinarith
  have hdiff_eq :
      depressedCubicEval A B D r₂ - depressedCubicEval A B D r₁ =
        (r₂ - r₁) * (A * (r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2) + B * (r₂ + r₁)) := by
    rw [depressedCubicEval_def, depressedCubicEval_def]
    ring
  have hpos : 0 < depressedCubicEval A B D r₂ - depressedCubicEval A B D r₁ := by
    rw [hdiff_eq]
    exact mul_pos (by linarith) hfac_pos
  linarith

/-- Unique bounded inner root in $(0, r^*(\varphi))$ for every left-half-plane direction
$\cos\varphi < 0$ prior to rupture ($0 \le n < n_{\mathrm{crit}}$). -/
theorem existsUnique_inner_root_before_rupture {y₀ ε z₀ φ n : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (hn0 : 0 ≤ n) (hn : n < criticalRuptureIndex y₀ ε z₀) (hcos : Real.cos φ < 0) :
    ∃! r : ℝ, 0 < r ∧ r < ruptureRadius (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) ∧
      (radialCubic y₀ ε z₀ φ n).toPoly.eval r = 0 := by
  set A := cubicCoeffA y₀ φ
  set B := cubicCoeffB y₀ ε φ n
  set D := cubicCoeffD y₀ z₀
  have hD_neg : D < 0 := cubicCoeffD_neg hy₀ hz₀ hwell
  have hA_neg : A < 0 := cubicCoeffA_neg_of_cos_neg hy₀ hcos
  obtain ⟨hrstar_pos, hrstar_eval⟩ :=
    radialCubic_eval_ruptureRadius_pos hy₀ hε hz₀ hwell hCy hn0 hn hcos
  have hrstar_eval' : 0 < depressedCubicEval A B D (ruptureRadius A B) := by
    simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hrstar_eval
  have hcont : Continuous (fun r : ℝ ↦ depressedCubicEval A B D r) := by
    simp only [depressedCubicEval_def]
    fun_prop
  have hF0 : depressedCubicEval A B D 0 ≤ 0 := by rw [depressedCubicEval_zero]; exact hD_neg.le
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc hrstar_pos.le hcont.continuousOn ⟨hF0, hrstar_eval'.le⟩
  dsimp only at hr_eq
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
    · rw [depressedCubicEval_zero] at hr_eq
      linarith
    · exact hlt
  have hr_lt : r < ruptureRadius A B := by
    rcases eq_or_lt_of_le hr_mem.2 with heq | hlt
    · rw [heq] at hr_eq
      linarith
    · exact hlt
  refine ⟨r, ⟨hr_pos, hr_lt,
      by simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr_eq⟩,
    fun r' ⟨hr'_pos, hr'_lt, hr'_eq⟩ ↦ ?_⟩
  have hr'_eval : depressedCubicEval A B D r' = 0 := by
    simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr'_eq
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · have hstrict := depressedCubic_strictMono_le_ruptureRadius (D := D) hA_neg hr_pos hlt
      hr'_lt.le
    linarith
  · exact heq.symm
  · have hstrict := depressedCubic_strictMono_le_ruptureRadius (D := D) hA_neg hr'_pos hgt
      hr_lt.le
    linarith

/-- Uniform closedness and boundedness of the inner invariant tube cross-section for
$0 \le n < n_{\mathrm{crit}}$: there exists a finite positive radius bound $R > 0$ (independent
of angle $\varphi$) such that every ray $\varphi \in \mathbb{R}$ meets the sampled invariant
level set $I_s(r\cos\varphi, r\sin\varphi, n) = K$ at a positive radius $r \in (0, R)$. -/
theorem tube_closed_before_rupture {y₀ ε z₀ n : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (hn0 : 0 ≤ n) (hn : n < criticalRuptureIndex y₀ ε z₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ φ : ℝ, ∃ r : ℝ, r ∈ Set.Ioo 0 R ∧
      sampledInvariant y₀ ε (r * Real.cos φ) (r * Real.sin φ) n =
        initialInvariantConst y₀ z₀ := by
  have hC0 : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
  set Bmin := y₀ - Real.sqrt (y₀ * (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀)))
  have hBmin_pos : 0 < Bmin := sub_sqrt_pos hy₀ hC0 hCy
  set D := cubicCoeffD y₀ z₀
  have hD_neg : D < 0 := cubicCoeffD_neg hy₀ hz₀ hwell
  set R := Real.sqrt (-3 * D / Bmin) + 1
  have hR_pos : 0 < R := by positivity
  have hR_sq : -3 * D / Bmin < R ^ 2 := by
    have hnonneg : 0 ≤ -3 * D / Bmin := div_nonneg (by linarith) hBmin_pos.le
    calc
      -3 * D / Bmin = Real.sqrt (-3 * D / Bmin) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ < R ^ 2 := by nlinarith [Real.sqrt_nonneg (-3 * D / Bmin)]
  have hquad_pos : 0 < Bmin / 3 * R ^ 2 + D := by
    have h1 : -3 * D < R ^ 2 * Bmin := by rwa [div_lt_iff₀ hBmin_pos] at hR_sq
    linarith
  refine ⟨R, hR_pos, fun φ ↦ ?_⟩
  set A := cubicCoeffA y₀ φ
  set B := cubicCoeffB y₀ ε φ n
  have hB_gt : Bmin < B := (signedCbrt_mul_cos_sq_lt_cubicCoeffB hy₀ hε hCy hn0 hn).2
  have hcont : Continuous (fun r : ℝ ↦ depressedCubicEval A B D r) := by
    simp only [depressedCubicEval_def]
    fun_prop
  have hF0 : depressedCubicEval A B D 0 ≤ 0 := by rw [depressedCubicEval_zero]; exact hD_neg.le
  rcases le_or_gt 0 (Real.cos φ) with hcos | hcos
  · have hA_nonneg : 0 ≤ A := by
      change 0 ≤ cubicCoeffA y₀ φ
      rw [cubicCoeffA_def]
      have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
      positivity
    have hFR_pos : 0 < depressedCubicEval A B D R := by
      rw [depressedCubicEval_def]
      have h1 : Bmin / 3 * R ^ 2 ≤ B * R ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
      have h2 : 0 ≤ A * R ^ 3 := by positivity
      linarith
    obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_Icc hR_pos.le hcont.continuousOn ⟨hF0, hFR_pos.le⟩
    dsimp only at hr_eq
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
      · rw [depressedCubicEval_zero] at hr_eq
        linarith
      · exact hlt
    have hr_lt : r < R := by
      rcases eq_or_lt_of_le hr_mem.2 with heq | hlt
      · rw [heq] at hr_eq
        linarith
      · exact hlt
    refine ⟨r, ⟨hr_pos, hr_lt⟩, (radialCubic_eval_eq_zero_iff y₀ ε z₀ r φ n).mp ?_⟩
    simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr_eq
  · have hA_neg : A < 0 := cubicCoeffA_neg_of_cos_neg hy₀ hcos
    rcases le_or_gt (ruptureRadius A B) R with hrstar_le | hrstar_gt
    · obtain ⟨r, ⟨hr_pos, hr_lt, hr_eq⟩, _⟩ :=
        existsUnique_inner_root_before_rupture hy₀ hε hz₀ hwell hCy hn0 hn hcos
      refine ⟨r, ⟨hr_pos, lt_of_lt_of_le hr_lt hrstar_le⟩,
        (radialCubic_eval_eq_zero_iff y₀ ε z₀ r φ n).mp hr_eq⟩
    · have hlin_ge : B / 3 ≤ A * R + B := by
        have h3A_neg : 3 * A < 0 := by linarith
        have hlt : R < -(2 * B) / (3 * A) := by simpa only [ruptureRadius_def] using hrstar_gt
        linarith [(lt_div_iff_of_neg h3A_neg).mp hlt]
      have hFR_pos : 0 < depressedCubicEval A B D R := by
        rw [depressedCubicEval_def]
        have heq : A * R ^ 3 + B * R ^ 2 + D = (A * R + B) * R ^ 2 + D := by ring
        rw [heq]
        have h1 : Bmin / 3 * R ^ 2 ≤ (A * R + B) * R ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
        linarith
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc hR_pos.le hcont.continuousOn ⟨hF0, hFR_pos.le⟩
      dsimp only at hr_eq
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
        · rw [depressedCubicEval_zero] at hr_eq
          linarith
        · exact hlt
      have hr_lt : r < R := by
        rcases eq_or_lt_of_le hr_mem.2 with heq | hlt
        · rw [heq] at hr_eq
          linarith
        · exact hlt
      refine ⟨r, ⟨hr_pos, hr_lt⟩, (radialCubic_eval_eq_zero_iff y₀ ε z₀ r φ n).mp ?_⟩
      simpa only [radialCubic_def, depressedCubic_toPoly_eval] using hr_eq

/-! ### Horseshoe Opening After Rupture ($n > n_{\mathrm{crit}}$) -/

private lemma depressedCubicEval_le_ruptureRadius_of_neg {A B D r : ℝ}
    (hA : A < 0) (hB : 0 < B) (hr : 0 ≤ r) :
    depressedCubicEval A B D r ≤ depressedCubicEval A B D (ruptureRadius A B) := by
  have hA_ne : A ≠ 0 := hA.ne
  have hdiff :
      depressedCubicEval A B D (ruptureRadius A B) - depressedCubicEval A B D r =
        -A * (r - ruptureRadius A B) ^ 2 * (r + ruptureRadius A B / 2) := by
    rw [depressedCubicEval_def, depressedCubicEval_def, ruptureRadius_def]
    field_simp [hA_ne]
    ring
  have hrstar : 0 < ruptureRadius A B := by
    rw [ruptureRadius_def]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hnonneg : 0 ≤ -A * (r - ruptureRadius A B) ^ 2 * (r + ruptureRadius A B / 2) := by
    have h1 : 0 < -A := by linarith
    have h2 : 0 ≤ (r - ruptureRadius A B) ^ 2 := sq_nonneg _
    have h3 : 0 < r + ruptureRadius A B / 2 := by linarith
    positivity
  linarith

private lemma radialCubic_neg_for_all_nonneg_of_lt {y₀ ε z₀ φ n : ℝ}
    (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0) (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hcos : Real.cos φ < 0)
    (hB_lt : cubicCoeffB y₀ ε φ n < Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    (radialCubic y₀ ε z₀ φ n).toPoly.eval r < 0 := by
  set A := cubicCoeffA y₀ φ
  set B := cubicCoeffB y₀ ε φ n
  set D := cubicCoeffD y₀ z₀
  have hD_neg : D < 0 := cubicCoeffD_neg hy₀ hz₀ hwell
  have hA_neg : A < 0 := cubicCoeffA_neg_of_cos_neg hy₀ hcos
  rw [radialCubic_def, depressedCubic_toPoly_eval]
  rcases le_or_gt B 0 with hB_le | hB_pos
  · rw [depressedCubicEval_def]
    have h1 : A * r ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA_neg.le (pow_nonneg hr 3)
    have h2 : B * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB_le (sq_nonneg r)
    linarith
  · have hle := depressedCubicEval_le_ruptureRadius_of_neg (D := D) hA_neg hB_pos hr
    have hC0 : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
    have hc0 : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC0
    have hB3 : B ^ 3 < (Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hB_lt hB_pos.le (by norm_num)
    have hCcos6 : (Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) ^ 3 =
        ruptureParamC y₀ z₀ * Real.cos φ ^ 6 := by
      rw [mul_pow, Real.signedCbrt_pow_three]
      ring
    have h27DA : -(27 / 4) * D * A ^ 2 = ruptureParamC y₀ z₀ * Real.cos φ ^ 6 := by
      change -(27 / 4) * cubicCoeffD y₀ z₀ * cubicCoeffA y₀ φ ^ 2 =
        ruptureParamC y₀ z₀ * Real.cos φ ^ 6
      rw [cubicCoeffD_def, cubicCoeffA_def,
        ← neg_twentySeven_div_four_polar_coeff_eq (y₀ := y₀) (z₀ := z₀) (c := Real.cos φ) hy₀]
      ring
    have hstar_neg : depressedCubicEval A B D (ruptureRadius A B) < 0 := by
      rw [depressedCubicEval_ruptureRadius hA_neg.ne]
      have hA2_pos : 0 < A ^ 2 := sq_pos_of_neg hA_neg
      have hnum : 27 * A ^ 2 * D + 4 * B ^ 3 < 0 := by
        have h4 : 4 * (-(27 / 4) * D * A ^ 2) = -(27 * A ^ 2 * D) := by ring
        linarith
      have hden : 0 < 27 * A ^ 2 := by positivity
      have hfrac : (27 * A ^ 2 * D + 4 * B ^ 3) / (27 * A ^ 2) < 0 :=
        div_neg_of_neg_of_pos hnum hden
      convert hfrac using 1
      field_simp [hA_neg.ne]
    linarith

/-- Horseshoe opening along the physical third-quadrant rupture ray $\varphi_{\mathrm{Q3}}$:
for any $n > n_{\mathrm{crit}}$, the sampled invariant $I_s(r\cos\varphi, r\sin\varphi, n)$ stays
strictly below $K$ for all $r \ge 0$, so the level curve has ruptured open in the third quadrant.
-/
theorem horseshoe_opening_critAngleQ3 {y₀ ε z₀ n : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (hn : criticalRuptureIndex y₀ ε z₀ < n) (r : ℝ) (hr : 0 ≤ r) :
    sampledInvariant y₀ ε (r * Real.cos (critAngleQ3 y₀ z₀))
        (r * Real.sin (critAngleQ3 y₀ z₀)) n <
      initialInvariantConst y₀ z₀ := by
  have hC0 : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
  obtain ⟨hmem_pi, hmem_3pi2⟩ := critAngleQ3_mem_Ioo hy₀ hC0 hCy
  have hcos : Real.cos (critAngleQ3 y₀ z₀) < 0 := by
    have hcos_shift : critAngleQ3 y₀ z₀ - Real.pi ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have heq : Real.cos (critAngleQ3 y₀ z₀) = -Real.cos (critAngleQ3 y₀ z₀ - Real.pi) := by
      rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
      ring
    rw [heq, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hcos_shift.2⟩
  have hsin : Real.sin (critAngleQ3 y₀ z₀) < 0 := by
    have hpos : 0 < Real.sin (critAngleQ3 y₀ z₀ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have heq : Real.sin (critAngleQ3 y₀ z₀) = -Real.sin (critAngleQ3 y₀ z₀ - Real.pi) := by
      rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]
      ring
    linarith
  have hsin2 : 0 < Real.sin (2 * critAngleQ3 y₀ z₀) := by
    rw [Real.sin_two_mul]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hsin) hcos
  obtain ⟨hidx, _, _⟩ := critAngleQ3_branch_signs hy₀ hε hC0 hCy
  have hpi : 0 < Real.pi := Real.pi_pos
  have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hy6 : 0 < y₀ ^ 6 := pow_pos hy₀ 6
  have hpref : 0 < 5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) := by positivity
  have hB_eq := cubicCoeffB_ruptureIndexFn (z₀ := z₀) hy₀ hε hsin2.ne'
  have hB_lt : cubicCoeffB y₀ ε (critAngleQ3 y₀ z₀) n <
      Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos (critAngleQ3 y₀ z₀) ^ 2 := by
    rw [← hB_eq, cubicCoeffB_def, cubicCoeffB_def, hidx]
    have hmul :
        (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * criticalRuptureIndex y₀ ε z₀ *
            Real.sin (2 * critAngleQ3 y₀ z₀) <
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * n *
            Real.sin (2 * critAngleQ3 y₀ z₀) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hn hpref) hsin2
    have hL :
        5 * criticalRuptureIndex y₀ ε z₀ * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) *
            Real.sin (2 * critAngleQ3 y₀ z₀) =
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * criticalRuptureIndex y₀ ε z₀ *
            Real.sin (2 * critAngleQ3 y₀ z₀) := by ring
    have hR :
        5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * Real.sin (2 * critAngleQ3 y₀ z₀) =
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * n *
            Real.sin (2 * critAngleQ3 y₀ z₀) := by ring
    linarith
  rw [← sub_neg, sampledInvariant_polar_sub_initial_eq]
  simpa only [radialCubic_def, depressedCubic_toPoly_eval] using
    radialCubic_neg_for_all_nonneg_of_lt hy₀ hz₀ hwell hcos hB_lt hr

/-- Open angular horseshoe gap for every $n > n_{\mathrm{crit}}$: there exists $\delta > 0$ such
that for every angle $\varphi \in (\varphi_{\mathrm{Q3}} - \delta, \varphi_{\mathrm{Q3}} + \delta)$
and every $r \ge 0$, the sampled invariant stays strictly below $K$. -/
theorem horseshoe_opening_sector {y₀ ε z₀ n : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hCy : ruptureParamC y₀ z₀ < y₀ ^ 3)
    (hn : criticalRuptureIndex y₀ ε z₀ < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ℝ, |φ - critAngleQ3 y₀ z₀| < δ → ∀ r : ℝ, 0 ≤ r →
      sampledInvariant y₀ ε (r * Real.cos φ) (r * Real.sin φ) n <
        initialInvariantConst y₀ z₀ := by
  have hC0 : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
  set φ₀ := critAngleQ3 y₀ z₀
  obtain ⟨hmem_pi, hmem_3pi2⟩ := critAngleQ3_mem_Ioo hy₀ hC0 hCy
  have hcos0 : Real.cos φ₀ < 0 := by
    have heq : Real.cos φ₀ = -Real.cos (φ₀ - Real.pi) := by
      rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
      ring
    rw [heq, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin0 : Real.sin φ₀ < 0 := by
    have heq : Real.sin φ₀ = -Real.sin (φ₀ - Real.pi) := by
      rw [Real.sin_sub, Real.cos_pi, Real.sin_pi]
      ring
    rw [heq, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin2_0 : 0 < Real.sin (2 * φ₀) := by
    rw [Real.sin_two_mul]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hsin0) hcos0
  have hcont_cos : Continuous (fun φ : ℝ ↦ Real.cos φ) := Real.continuous_cos
  have hcont_sin2 : Continuous (fun φ : ℝ ↦ Real.sin (2 * φ)) := by fun_prop
  have hcont_B : Continuous (fun φ : ℝ ↦
      cubicCoeffB y₀ ε φ n - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) := by
    simp only [cubicCoeffB_def]
    fun_prop
  have hB0_neg :
      cubicCoeffB y₀ ε φ₀ n - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ₀ ^ 2 < 0 := by
    have hidx := (critAngleQ3_branch_signs hy₀ hε hC0 hCy).1
    have hB_eq := cubicCoeffB_ruptureIndexFn (z₀ := z₀) hy₀ hε hsin2_0.ne'
    have hpi : 0 < Real.pi := Real.pi_pos
    have he2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    have hy6 : 0 < y₀ ^ 6 := pow_pos hy₀ 6
    have hpref : 0 < 5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) := by positivity
    rw [← hB_eq, cubicCoeffB_def, cubicCoeffB_def, hidx]
    have hmul :
        (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * criticalRuptureIndex y₀ ε z₀ *
            Real.sin (2 * φ₀) <
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * n * Real.sin (2 * φ₀) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hn hpref) hsin2_0
    have hL :
        5 * criticalRuptureIndex y₀ ε z₀ * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) *
            Real.sin (2 * φ₀) =
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * criticalRuptureIndex y₀ ε z₀ *
            Real.sin (2 * φ₀) := by ring
    have hR :
        5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * Real.sin (2 * φ₀) =
          (5 * Real.pi * ε ^ 2 / (96 * y₀ ^ 6)) * n * Real.sin (2 * φ₀) := by ring
    linarith
  have hnhd1 : ∀ᶠ φ in nhds φ₀, Real.cos φ < 0 :=
    hcont_cos.continuousAt.eventually (gt_mem_nhds hcos0)
  have hnhd2 : ∀ᶠ φ in nhds φ₀,
      cubicCoeffB y₀ ε φ n - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 < 0 :=
    hcont_B.continuousAt.eventually (gt_mem_nhds hB0_neg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hnhd1.and hnhd2)
  refine ⟨δ, hδ_pos, fun φ hφ r hr ↦ ?_⟩
  have hmem : φ ∈ Metric.ball φ₀ δ := by simpa [Metric.mem_ball, Real.dist_eq] using hφ
  obtain ⟨hcos, hB⟩ := hδ hmem
  rw [← sub_neg, sampledInvariant_polar_sub_initial_eq]
  simpa only [radialCubic_def, depressedCubic_toPoly_eval] using
    radialCubic_neg_for_all_nonneg_of_lt hy₀ hz₀ hwell hcos (sub_neg.mp hB) hr

/-! ### Unperturbed Invariant Crossing in the Negative-$z$ Half-Plane -/

/-- For any positive sub-separatrix initial condition $0 < z_0 < \frac{1}{2} y_0^{5/2}$ with
$y_0 > 0$, the closed unperturbed invariant curve $I_0(z, p) = K$ around the origin continuously
crosses the $p = 0$ axis at a negative displacement $z_1 \in (-y_0^{5/2}, -z_0)$, and for all
$z \in [z_1, z_0]$ satisfies $I_0(z, 0) \le K$. -/
theorem unperturbed_negative_crossing {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hz₀ : 0 < z₀)
    (hsub : z₀ < y₀ ^ ((5 : ℝ) / 2) / 2) :
    ∃ z₁ : ℝ, z₁ ∈ Set.Ioo (-y₀ ^ ((5 : ℝ) / 2)) (-z₀) ∧
      unperturbedInvariant y₀ z₁ 0 = initialInvariantConst y₀ z₀ ∧
      ∀ z : ℝ, z ∈ Set.Icc z₁ z₀ →
        unperturbedInvariant y₀ z 0 ≤ initialInvariantConst y₀ z₀ := by
  set K := initialInvariantConst y₀ z₀
  set S := y₀ ^ ((5 : ℝ) / 2)
  have hS_pos : 0 < S := Real.rpow_pos_of_pos hy₀ _
  have hy32_pos : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  have hK_saddle : K < unperturbedInvariant y₀ (-S) 0 := by
    rw [unperturbedInvariant_saddle hy₀]
    have hK_eq : K = y₀ * z₀ ^ 2 + 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) :=
      initialInvariantConst_eq y₀ z₀
    have hy6_eq : y₀ ^ 6 = y₀ * S ^ 2 := by
      have : S ^ 2 = y₀ ^ 5 := by
        calc
          S ^ 2 = (y₀ ^ ((5 : ℝ) / 2)) ^ (2 : ℝ) := by norm_cast
          _ = y₀ ^ (((5 : ℝ) / 2) * 2) := (Real.rpow_mul hy₀.le _ _).symm
          _ = y₀ ^ (5 : ℕ) := by
            rw [show ((5 : ℝ) / 2) * 2 = (5 : ℕ) by norm_num, Real.rpow_natCast]
      rw [this]
      ring
    have hy52_id : S = y₀ * y₀ ^ ((3 : ℝ) / 2) := by
      dsimp [S]
      rw [show ((5 : ℝ) / 2) = 1 + 3 / 2 by norm_num, Real.rpow_add hy₀, Real.rpow_one]
    have hfact : y₀ ^ 6 / 3 - K =
        (S + z₀) ^ 2 * (S - 2 * z₀) / (3 * y₀ ^ ((3 : ℝ) / 2)) := by
      rw [hK_eq, hy6_eq]
      field_simp
      rw [hy52_id]
      ring
    have hnum_pos : 0 < (S + z₀) ^ 2 * (S - 2 * z₀) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith [div_pos hnum_pos (by positivity : 0 < 3 * y₀ ^ ((3 : ℝ) / 2))]
  have hneg_z0 : unperturbedInvariant y₀ (-z₀) 0 < K := by
    dsimp [K]
    rw [initialInvariantConst_def, unperturbedInvariant_def, unperturbedInvariant_def]
    have hz3 : 0 < 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) := by positivity
    have heq :
        y₀ * 0 ^ 2 + y₀ * (-z₀) ^ 2 + 2 * (-z₀) ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) =
          y₀ * 0 ^ 2 + y₀ * z₀ ^ 2 - 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) := by ring
    linarith
  have hcont : Continuous (fun z : ℝ ↦ unperturbedInvariant y₀ z 0) := by
    simp only [unperturbedInvariant_def]
    fun_prop
  have hle_end : -S ≤ -z₀ := by linarith
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ :=
    intermediate_value_Icc' hle_end hcont.continuousOn ⟨hneg_z0.le, hK_saddle.le⟩
  dsimp only at hz₁_eq
  have hz₁_Ioo : z₁ ∈ Set.Ioo (-S) (-z₀) := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hz₁_mem.1 with heq | hlt
      · rw [← heq] at hz₁_eq
        linarith
      · exact hlt
    · rcases eq_or_lt_of_le hz₁_mem.2 with heq | hlt
      · rw [heq] at hz₁_eq
        linarith
      · exact hlt
  refine ⟨z₁, hz₁_Ioo, hz₁_eq, fun z hz_mem ↦ ?_⟩
  have hpoly_le : unperturbedInvariant y₀ z 0 ≤ K := by
    by_cases hz0 : z ≤ 0
    · have hmono : ∀ u v : ℝ, -S ≤ u → u ≤ v → v ≤ 0 →
          unperturbedInvariant y₀ v 0 ≤ unperturbedInvariant y₀ u 0 := by
        intro u v hu huv hv
        have hy52_id : S = y₀ * y₀ ^ ((3 : ℝ) / 2) := by
          dsimp [S]
          rw [show ((5 : ℝ) / 2) = 1 + 3 / 2 by norm_num, Real.rpow_add hy₀, Real.rpow_one]
        have hdiff :
            unperturbedInvariant y₀ u 0 - unperturbedInvariant y₀ v 0 =
              (v - u) * (-3 * S * (u + v) - 2 * (u ^ 2 + u * v + v ^ 2)) /
                (3 * y₀ ^ ((3 : ℝ) / 2)) := by
          rw [unperturbedInvariant_def, unperturbedInvariant_def]
          field_simp
          rw [hy52_id]
          ring
        have hnonneg : 0 ≤ -3 * S * (u + v) - 2 * (u ^ 2 + u * v + v ^ 2) := by
          set a := -u
          set b := -v
          have hid : -3 * S * (u + v) - 2 * (u ^ 2 + u * v + v ^ 2) =
              2 * a * (S - a) + 2 * b * (S - b) + a * (S - b) + b * (S - a) := by
            dsimp [a, b]
            ring
          rw [hid]
          have ha0 : 0 ≤ a := by dsimp [a]; linarith
          have hb0 : 0 ≤ b := by dsimp [b]; linarith
          have haS : 0 ≤ S - a := by dsimp [a]; linarith
          have hbS : 0 ≤ S - b := by dsimp [b]; linarith
          positivity
        have hnum_nonneg :
            0 ≤ (v - u) * (-3 * S * (u + v) - 2 * (u ^ 2 + u * v + v ^ 2)) :=
          mul_nonneg (by linarith) hnonneg
        have hden_pos : 0 < 3 * y₀ ^ ((3 : ℝ) / 2) := by positivity
        linarith [div_nonneg hnum_nonneg hden_pos.le]
      rw [← hz₁_eq]
      exact hmono z₁ z hz₁_Ioo.1.le hz_mem.1 hz0
    · push Not at hz0
      dsimp [K]
      rw [initialInvariantConst_def, unperturbedInvariant_def, unperturbedInvariant_def]
      have hz_le : z ≤ z₀ := hz_mem.2
      have hsq : z ^ 2 ≤ z₀ ^ 2 := by nlinarith
      have hcube : z ^ 3 ≤ z₀ ^ 3 := pow_le_pow_left₀ hz0.le hz_le 3
      have h1 : y₀ * z ^ 2 ≤ y₀ * z₀ ^ 2 := mul_le_mul_of_nonneg_left hsq hy₀.le
      have h2 : 2 * z ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) ≤ 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
  exact hpoly_le

end Papers.arxiv_2512_00121

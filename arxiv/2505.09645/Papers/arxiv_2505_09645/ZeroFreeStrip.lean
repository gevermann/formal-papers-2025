module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09645.ContourLogDeriv

/-!
# Zero-Free Strip `0 < Re(z) ≤ 1` and Half-Plane `Re(z) ≤ 1` for `D_∞(z)` and `g^*(z)`

Formalizes Section 3.5 of Benoit Cloitre's *On the Orthorecursive
Expansion of Unity* (`arXiv:2505.09645`) within `namespace Papers.arxiv_2505_09645`, exporting
`integral_vert_one_logDeriv`, `integral_vert_pos_wall_logDeriv`,
`integral_vert_neg_wall_logDeriv`, `log_two_mul_altDigamma_one_add_mul_I`,
`log_orthorecursiveMellin_one_add_mul_I`, `log_neg_orthorecursiveMellin_of_pos_real_neg`,
`log_three_halves_add_mul_I_neg`, `log_three_halves_sub_mul_I_neg`,
`altDigammaSeries_wall_ne_zero`, `altDigammaSeries_ne_zero_of_re_pos_le_one`,
`orthorecursiveMellin_ne_zero_of_re_le_one`, and `notMem_orthorecursiveZeroSet_of_re_le_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology intervalIntegral
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2505_09645

/-! ### 1. Vertical-wall logarithmic-derivative integrals and branch identities -/

private lemma segPath_vert_eq (x y₁ y₂ t : ℝ) :
    orthorecursiveSegPath ((x : ℂ) + (y₁ : ℂ) * I) ((x : ℂ) + (y₂ : ℂ) * I) t =
      (x : ℂ) + (((1 - t) * y₁ + t * y₂ : ℝ) : ℂ) * I :=
  Complex.ext (by rw [orthorecursiveSegPath_re]; simp; ring)
    (by rw [orthorecursiveSegPath_im]; simp)

private lemma vert_hnat {x : ℝ} (y₁ y₂ : ℝ) (hx_nat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, orthorecursiveSegPath ((x : ℂ) + (y₁ : ℂ) * I)
      ((x : ℂ) + (y₂ : ℂ) * I) t ≠ (n : ℂ) := fun t _ n hn ↦
  hx_nat n (by rw [segPath_vert_eq x y₁ y₂ t] at hn; simpa using congrArg Complex.re hn)

private lemma vert_2_slit {x : ℝ} (y₁ y₂ : ℝ) (hx : 0 < x) :
    ∀ t ∈ Icc (0 : ℝ) 1, 2 * orthorecursiveSegPath ((x : ℂ) + (y₁ : ℂ) * I)
      ((x : ℂ) + (y₂ : ℂ) * I) t ∈ slitPlane := fun t _ ↦ by
  rw [segPath_vert_eq x y₁ y₂ t, mem_slitPlane_iff]; left; simp [hx]

private lemma altDigammaSeries_conj_im_pos {x y : ℝ} (hy : y < 0)
    (hpos : ∀ t : ℝ, 0 < t → (altDigammaSeries ((x : ℂ) + (t : ℂ) * I)).im < 0) :
    0 < (altDigammaSeries ((x : ℂ) + (y : ℂ) * I)).im := by
  rw [show (x : ℂ) + (y : ℂ) * I = conj ((x : ℂ) + ((-y : ℝ) : ℂ) * I) from
    Complex.ext (by simp) (by simp), altDigammaSeries_conj, conj_im]
  linarith [hpos (-y) (by linarith)]

private lemma log_mul_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log z + Complex.log w = Complex.log (z * w) := by
  have h1 := abs_lt.mp (log_im_abs_lt_pi_div_two_of_re_pos hz)
  have h2 := abs_lt.mp (log_im_abs_lt_pi_div_two_of_re_pos hw)
  exact log_add_log_eq_log_mul (fun h ↦ by simp [h] at hz) (fun h ↦ by simp [h] at hw)
    (by simp only [add_im]; linarith) (by simp only [add_im]; linarith)

private lemma log_mul_of_im_pos_neg {z w : ℂ} (hz : 0 < z.im) (hw : w.im < 0) :
    Complex.log z + Complex.log w = Complex.log (z * w) := by
  have h1 := log_im_mem_Ioo_of_im_pos hz; have h2 := log_im_mem_Ioo_of_im_neg hw
  exact log_add_log_eq_log_mul (fun h ↦ by simp [h] at hz) (fun h ↦ by simp [h] at hw)
    (by simp only [add_im]; linarith [h1.1, h2.1]) (by simp only [add_im]; linarith [h1.2, h2.2])

private lemma integral_segPath_logDeriv_mellin_split {a b : ℂ}
    (hnat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, orthorecursiveSegPath a b t ≠ (n : ℂ))
    (h2_slit : ∀ t ∈ Icc (0 : ℝ) 1, 2 * orthorecursiveSegPath a b t ∈ slitPlane)
    (hd_ne : ∀ t ∈ Icc (0 : ℝ) 1, altDigammaSeries (orthorecursiveSegPath a b t) ≠ 0) :
    (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath a b) t •
      logDeriv orthorecursiveMellin (orthorecursiveSegPath a b t)) =
      (Complex.log (2 * b) - Complex.log (2 * a)) +
        ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath a b) t •
          logDeriv altDigammaSeries (orthorecursiveSegPath a b t) := by
  have hcongr : (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath a b) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath a b t)) =
      ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath a b) t •
        logDeriv (fun w : ℂ ↦ (2 * w) * altDigammaSeries w) (orthorecursiveSegPath a b t) := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_; rw [uIoo_of_le zero_le_one] at ht
    have hev : orthorecursiveMellin =ᶠ[𝓝 (orthorecursiveSegPath a b t)]
        fun w : ℂ ↦ (2 * w) * altDigammaSeries w := by
      filter_upwards [isOpen_forall_ne_natCast.mem_nhds (hnat t (Ioo_subset_Icc_self ht))]
        with w hw using orthorecursiveMellin_eq_two_mul_altDigammaSeries hw
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.self_of_nhds]
  rw [hcongr, integral_segPath_logDeriv_mul (f₁ := fun w : ℂ ↦ 2 * w) (f₂ := altDigammaSeries)
      (fun _ _ ↦ analyticAt_const.mul analyticAt_id)
      (fun t ht ↦ analyticAt_altDigammaSeries (hnat t ht))
      (fun t ht ↦ slitPlane_ne_zero (h2_slit t ht)) hd_ne,
    integral_segPath_logDeriv_of_mem_slitPlane
      (f := fun w : ℂ ↦ 2 * w) (fun _ _ ↦ analyticAt_const.mul analyticAt_id) h2_slit]

/-- Segment `logDeriv` integral of `g^*` along `Re(z) = 1` between positive `y₁, y₂`. -/
theorem integral_vert_one_logDeriv {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (1 + (y₁ : ℂ) * I) (1 + (y₂ : ℂ) * I)) t •
      logDeriv orthorecursiveMellin
        (orthorecursiveSegPath (1 + (y₁ : ℂ) * I) (1 + (y₂ : ℂ) * I) t)) =
      (Complex.log (2 * (1 + (y₂ : ℂ) * I)) - Complex.log (2 * (1 + (y₁ : ℂ) * I))) +
      (Complex.log (altDigammaSeries (1 + (y₂ : ℂ) * I)) -
        Complex.log (altDigammaSeries (1 + (y₁ : ℂ) * I))) := by
  have hy_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * y₁ + t * y₂ := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [hy₁]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hy₁.le) (mul_pos ht0 hy₂)
  have hseg (t : ℝ) : orthorecursiveSegPath (1 + (y₁ : ℂ) * I) (1 + (y₂ : ℂ) * I) t =
      1 + (((1 - t) * y₁ + t * y₂ : ℝ) : ℂ) * I := by simpa using segPath_vert_eq 1 y₁ y₂ t
  have hnat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, orthorecursiveSegPath (1 + (y₁ : ℂ) * I)
      (1 + (y₂ : ℂ) * I) t ≠ (n : ℂ) := fun t ht ↦
    not_mem_natCast_of_im_ne_zero (by rw [hseg t]; simp; linarith [hy_pos ht])
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, altDigammaSeries (orthorecursiveSegPath
      (1 + (y₁ : ℂ) * I) (1 + (y₂ : ℂ) * I) t) ∈ slitPlane := fun t ht ↦ by
    rw [hseg t, mem_slitPlane_iff]
    by_cases him0 : (altDigammaSeries (1 + (((1 - t) * y₁ + t * y₂ : ℝ) : ℂ) * I)).im = 0
    · left; by_contra! hle
      exact (altDigammaSeries_one_add_mul_I_ne_zero (hy_pos ht)).2 ⟨him0, hle⟩
    · exact Or.inr him0
  rw [integral_segPath_logDeriv_mellin_split hnat (by simpa using vert_2_slit y₁ y₂ zero_lt_one)
      (fun t ht ↦ slitPlane_ne_zero (hslit t ht)),
    integral_segPath_logDeriv_of_mem_slitPlane
      (fun t ht ↦ analyticAt_altDigammaSeries (hnat t ht)) hslit]

/-- Segment `logDeriv` integral of `g^*` along `Re(z) = x ∉ ℕ` (`x > 0`, `Re D_∞(x) > 0`,
`Im D_∞(x + iy) < 0` for `y > 0`). -/
theorem integral_vert_pos_wall_logDeriv {x : ℝ} (y₁ y₂ : ℝ) (hx : 0 < x)
    (hx_nat : ∀ n : ℕ, x ≠ (n : ℝ)) (h0 : 0 < (altDigammaSeries (x : ℂ)).re)
    (hpos : ∀ y : ℝ, 0 < y → (altDigammaSeries ((x : ℂ) + (y : ℂ) * I)).im < 0) :
    (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath ((x : ℂ) + (y₁ : ℂ) * I)
        ((x : ℂ) + (y₂ : ℂ) * I)) t • logDeriv orthorecursiveMellin
        (orthorecursiveSegPath ((x : ℂ) + (y₁ : ℂ) * I) ((x : ℂ) + (y₂ : ℂ) * I) t)) =
      Complex.log (orthorecursiveMellin ((x : ℂ) + (y₂ : ℂ) * I)) -
        Complex.log (orthorecursiveMellin ((x : ℂ) + (y₁ : ℂ) * I)) := by
  have hnat := vert_hnat y₁ y₂ hx_nat
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, altDigammaSeries (orthorecursiveSegPath
      ((x : ℂ) + (y₁ : ℂ) * I) ((x : ℂ) + (y₂ : ℂ) * I) t) ∈ slitPlane := fun t _ ↦ by
    rw [segPath_vert_eq x y₁ y₂ t, mem_slitPlane_iff]
    rcases lt_trichotomy ((1 - t) * y₁ + t * y₂) 0 with hy_neg | hy0 | hy_pos
    · exact Or.inr (altDigammaSeries_conj_im_pos hy_neg hpos).ne'
    · left; rw [hy0]; simpa using h0
    · exact Or.inr (hpos _ hy_pos).ne
  have hadd (y : ℝ) : Complex.log (2 * ((x : ℂ) + (y : ℂ) * I)) +
      Complex.log (altDigammaSeries ((x : ℂ) + (y : ℂ) * I)) =
      Complex.log (orthorecursiveMellin ((x : ℂ) + (y : ℂ) * I)) := by
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries fun n hn ↦
      hx_nat n (by simpa using congrArg Complex.re hn)]
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · rw [add_comm, mul_comm (2 * ((x : ℂ) + (y : ℂ) * I))]
      exact log_mul_of_im_pos_neg (altDigammaSeries_conj_im_pos hy_neg hpos) (by simp; linarith)
    · simp only [ofReal_zero, zero_mul, add_zero]; exact log_mul_of_re_pos (by simp [hx]) h0
    · exact log_mul_of_im_pos_neg (by simp [hy_pos]) (hpos y hy_pos)
  rw [integral_segPath_logDeriv_mellin_split hnat (vert_2_slit y₁ y₂ hx)
      (fun t ht ↦ slitPlane_ne_zero (hslit t ht)),
    integral_segPath_logDeriv_of_mem_slitPlane
      (fun t ht ↦ analyticAt_altDigammaSeries (hnat t ht)) hslit,
    ← hadd y₁, ← hadd y₂]; ring

/-- Segment `logDeriv` integral of `g^*` along `Re(z) = x ∉ ℕ` (`x > 0`, `Re D_∞(x) < 0`,
`Im D_∞(x + iy) < 0` for `y > 0`). -/
theorem integral_vert_neg_wall_logDeriv {x : ℝ} (y₁ y₂ : ℝ) (hx : 0 < x)
    (hx_nat : ∀ n : ℕ, x ≠ (n : ℝ)) (h0 : (altDigammaSeries (x : ℂ)).re < 0)
    (hpos : ∀ y : ℝ, 0 < y → (altDigammaSeries ((x : ℂ) + (y : ℂ) * I)).im < 0) :
    (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath ((x : ℂ) + (y₁ : ℂ) * I)
        ((x : ℂ) + (y₂ : ℂ) * I)) t • logDeriv orthorecursiveMellin
        (orthorecursiveSegPath ((x : ℂ) + (y₁ : ℂ) * I) ((x : ℂ) + (y₂ : ℂ) * I) t)) =
      (Complex.log (2 * ((x : ℂ) + (y₂ : ℂ) * I)) - Complex.log (2 * ((x : ℂ) + (y₁ : ℂ) * I))) +
      (Complex.log (-altDigammaSeries ((x : ℂ) + (y₂ : ℂ) * I)) -
        Complex.log (-altDigammaSeries ((x : ℂ) + (y₁ : ℂ) * I))) := by
  have hnat := vert_hnat y₁ y₂ hx_nat
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, -altDigammaSeries (orthorecursiveSegPath
      ((x : ℂ) + (y₁ : ℂ) * I) ((x : ℂ) + (y₂ : ℂ) * I) t) ∈ slitPlane := fun t _ ↦ by
    rw [segPath_vert_eq x y₁ y₂ t, mem_slitPlane_iff]
    rcases lt_trichotomy ((1 - t) * y₁ + t * y₂) 0 with hy_neg | hy0 | hy_pos
    · right; have h := altDigammaSeries_conj_im_pos hy_neg hpos; rw [neg_im]; linarith
    · left; rw [hy0]; simpa using h0
    · right; have h := hpos _ hy_pos; rw [neg_im]; linarith
  rw [integral_segPath_logDeriv_mellin_split hnat (vert_2_slit y₁ y₂ hx)
      (fun t ht ↦ neg_ne_zero.mp (slitPlane_ne_zero (hslit t ht))),
    integral_segPath_logDeriv_of_neg_mem_slitPlane
      (fun t ht ↦ analyticAt_altDigammaSeries (hnat t ht)) hslit]

/-- Principal log additivity `log (2(1 + iy)) + log D_∞(1 + iy) = log g^*(1 + iy)`. -/
theorem log_two_mul_altDigamma_one_add_mul_I {y : ℝ} (hy : 0 < y)
    (h : y ≤ 1 ∨ Real.sqrt 2 < y) :
    Complex.log (2 * (1 + (y : ℂ) * I)) + Complex.log (altDigammaSeries (1 + (y : ℂ) * I)) =
      Complex.log (orthorecursiveMellin (1 + (y : ℂ) * I)) := by
  rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries
    (not_mem_natCast_of_im_ne_zero (by simp [hy.ne']))]
  rcases h with hle | hgt
  · exact log_mul_of_re_pos (by simp) (altDigammaSeries_one_add_mul_I_re_pos hy (by linarith))
  · exact log_mul_of_im_pos_neg (by simp [hy]) (altDigammaSeries_one_add_mul_I_im_neg hgt)

/-- Principal logarithm evaluation of `g^*(1 + ε i)` via `g^*(z) = (-2 / (z - 1)) u(z)`. -/
theorem log_orthorecursiveMellin_one_add_mul_I {u : ℂ → ℂ} {ε₀ ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < ε₀) (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z) :
    Complex.log (orthorecursiveMellin (1 + (ε : ℂ) * I)) =
      ((Real.pi / 2 : ℝ) : ℂ) * I + Complex.log ((2 / ε : ℝ) : ℂ) +
        Complex.log (u (1 + (ε : ℂ) * I)) := by
  have hball : (1 + (ε : ℂ) * I) ∈ Metric.ball (1 : ℂ) (2 * ε₀) := by
    rw [Metric.mem_ball, dist_eq_norm, show (1 + (ε : ℂ) * I) - 1 = (ε : ℂ) * I by ring,
      norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hε.le]; linarith
  rw [hfac _ hball (fun h ↦ by have := congrArg Complex.im h; simp at this; linarith),
    show (-2 / ((1 + (ε : ℂ) * I) - 1)) * u (1 + (ε : ℂ) * I) =
      I * (((2 / ε : ℝ) : ℂ) * u (1 + (ε : ℂ) * I)) by
      push_cast; field_simp [hε.ne', I_ne_zero]; ring_nf; rw [I_sq]; ring]
  have hre_u : 0 < (u (1 + (ε : ℂ) * I)).re := by
    have h := (abs_re_le_norm (u (1 + (ε : ℂ) * I) - 1)).trans_lt (hu _ hball).2.1
    simp only [sub_re, one_re, abs_lt] at h; linarith
  rw [log_I_mul_eq_of_re_pos (by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact mul_pos (div_pos two_pos hε) hre_u),
    log_ofReal_mul_eq_add_of_pos (div_pos two_pos hε) (slitPlane_ne_zero (hu _ hball).2.2)]; ring

/-- Principal log identity `log (2x) + log (-D_∞(x)) = log (-g^*(x))` for `x > 0`, `x ∉ ℕ`,
`Re D_∞(x) < 0`. -/
theorem log_neg_orthorecursiveMellin_of_pos_real_neg {x : ℝ} (hx : 0 < x)
    (hnat : ∀ n : ℕ, (x : ℂ) ≠ (n : ℂ)) (h0 : (altDigammaSeries (x : ℂ)).re < 0) :
    Complex.log (2 * (x : ℂ)) + Complex.log (-altDigammaSeries (x : ℂ)) =
      Complex.log (-orthorecursiveMellin (x : ℂ)) := by
  rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat,
    show -(2 * (x : ℂ) * altDigammaSeries (x : ℂ)) = (2 * (x : ℂ)) * (-altDigammaSeries (x : ℂ))
      by ring]
  exact log_mul_of_re_pos (by simp [hx]) (by simpa using h0)

/-- Principal log shift `log (2(3/2 + iy)) + log (-D_∞(3/2 + iy)) = πi + log (g^*(3/2 + iy))`. -/
theorem log_three_halves_add_mul_I_neg {y : ℝ} (hy : 0 < y) :
    Complex.log (2 * (3 / 2 + (y : ℂ) * I)) +
      Complex.log (-altDigammaSeries (3 / 2 + (y : ℂ) * I)) =
      (Real.pi : ℂ) * I + Complex.log (orthorecursiveMellin (3 / 2 + (y : ℂ) * I)) := by
  have him := altDigammaSeries_three_halves_add_mul_I_im_neg hy
  have h1 := log_mul_of_im_pos_neg (z := 2 * (3 / 2 + (y : ℂ) * I))
    (w := altDigammaSeries (3 / 2 + (y : ℂ) * I)) (by simp [hy]) him
  rw [← orthorecursiveMellin_eq_two_mul_altDigammaSeries
    (not_mem_natCast_of_im_ne_zero (by simp [hy.ne']))] at h1
  rw [log_neg_of_im_neg him]; linear_combination h1

/-- Principal log shift `log (2(3/2 - iy)) + log (-D_∞(3/2 - iy)) = -πi + log (g^*(3/2 - iy))`. -/
theorem log_three_halves_sub_mul_I_neg {y : ℝ} (hy : 0 < y) :
    Complex.log (2 * (3 / 2 + ((-y : ℝ) : ℂ) * I)) +
      Complex.log (-altDigammaSeries (3 / 2 + ((-y : ℝ) : ℂ) * I)) =
      -(Real.pi : ℂ) * I + Complex.log (orthorecursiveMellin (3 / 2 + ((-y : ℝ) : ℂ) * I)) := by
  have hpos_b : 0 < (altDigammaSeries (3 / 2 + ((-y : ℝ) : ℂ) * I)).im := by
    simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using altDigammaSeries_conj_im_pos
      (x := 3 / 2) (by linarith : -y < 0) fun t ht ↦ by
        simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using
          altDigammaSeries_three_halves_add_mul_I_im_neg ht
  have hneg_log := log_neg_of_im_neg (w := -altDigammaSeries (3 / 2 + ((-y : ℝ) : ℂ) * I))
    (by rw [neg_im]; linarith)
  rw [neg_neg] at hneg_log
  have hprod_b := log_mul_of_im_pos_neg (z := altDigammaSeries (3 / 2 + ((-y : ℝ) : ℂ) * I))
    hpos_b (w := 2 * (3 / 2 + ((-y : ℝ) : ℂ) * I)) (by simp; linarith)
  rw [mul_comm _ (2 * _), ← orthorecursiveMellin_eq_two_mul_altDigammaSeries
    (not_mem_natCast_of_im_ne_zero (by simp [hy.ne']))] at hprod_b
  linear_combination hprod_b - hneg_log

/-- Nonvanishing of `D_∞` along `Re(z) = x` from `Re D_∞(x) ≠ 0` and `Im D_∞(x + it) < 0`. -/
theorem altDigammaSeries_wall_ne_zero {x y : ℝ} (h0 : (altDigammaSeries (x : ℂ)).re ≠ 0)
    (hpos : ∀ t : ℝ, 0 < t → (altDigammaSeries ((x : ℂ) + (t : ℂ) * I)).im < 0) :
    altDigammaSeries ((x : ℂ) + (y : ℂ) * I) ≠ 0 := fun hd0 ↦ by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have him := altDigammaSeries_conj_im_pos hy_neg hpos; rw [hd0, zero_im] at him; linarith
  · simp only [ofReal_zero, zero_mul, add_zero] at hd0; exact h0 (by rw [hd0, zero_re])
  · have him := congrArg Complex.im hd0; rw [zero_im] at him; linarith [hpos y hy_pos]

/-! ### 2. Zero-free strip `0 < Re(z) ≤ 1` and half-plane `Re(z) ≤ 1` -/

private def stripPentagon (ε T : ℝ) : Polygon ℂ 5 :=
  ⟨![0, ((1 - ε : ℝ) : ℂ), 1 + (ε : ℂ) * I, 1 + (T : ℂ) * I, (T : ℂ) * I]⟩

private lemma stripSeg_eq (ε T t : ℝ) :
    orthorecursiveSegPath (stripPentagon ε T 0) (stripPentagon ε T (finRotate 5 0)) t =
      ((t * (1 - ε) : ℝ) : ℂ) ∧
    (orthorecursiveSegPath (stripPentagon ε T 1) (stripPentagon ε T (finRotate 5 1)) t).re =
      1 - (1 - t) * ε ∧
    (orthorecursiveSegPath (stripPentagon ε T 1) (stripPentagon ε T (finRotate 5 1)) t).im =
      t * ε ∧
    orthorecursiveSegPath (stripPentagon ε T 2) (stripPentagon ε T (finRotate 5 2)) t =
      1 + (((1 - t) * ε + t * T : ℝ) : ℂ) * I ∧
    orthorecursiveSegPath (stripPentagon ε T 3) (stripPentagon ε T (finRotate 5 3)) t =
      ((1 - t : ℝ) : ℂ) + (T : ℂ) * I ∧
    orthorecursiveSegPath (stripPentagon ε T 4) (stripPentagon ε T (finRotate 5 4)) t =
      (((1 - t) * T : ℝ) : ℂ) * I := by
  refine ⟨Complex.ext ?_ ?_, ?_, ?_, by simpa [stripPentagon] using segPath_vert_eq 1 ε T t,
    Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp [orthorecursiveSegPath_re, orthorecursiveSegPath_im, stripPentagon] <;> ring

private lemma stripSeg0_slit {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    orthorecursiveMellin ((t * (1 - ε) : ℝ) : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [orthorecursiveMellin_zero]
  · have hx_pos : 0 < t * (1 - ε) := mul_pos ht_pos (by linarith)
    have hx_lt1 : t * (1 - ε) < 1 := by nlinarith [ht.2]
    have hnat := not_mem_natCast_of_re_Ioo (w := ((t * (1 - ε) : ℝ) : ℂ)) (k := 0)
      (by simpa using hx_pos) (by simpa using hx_lt1)
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
    have hsign :=
      (altDigammaSeries_real_sign_Ioo 0 ⟨by simpa using hx_pos, by simpa using hx_lt1⟩).1
    simp only [pow_zero, one_mul] at hsign
    simp only [mul_re, mul_im, re_ofNat, ofReal_re, ofReal_im, im_ofNat, mul_zero, zero_mul,
      add_zero, sub_zero]
    exact mul_pos (mul_pos two_pos hx_pos) hsign

private lemma stripSeg4_slit {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) 1) :
    orthorecursiveMellin ((((1 - t) * T : ℝ) : ℂ) * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · simp [orthorecursiveMellin_zero]
  · have hy_pos : 0 < (1 - t) * T := mul_pos (sub_pos.mpr ht_lt1) hT
    have hnat := not_mem_natCast_of_im_ne_zero (w := (((1 - t) * T : ℝ) : ℂ) * I)
      (by simpa using hy_pos.ne')
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
    have him_neg := altDigammaSeries_im_lt_zero_of_re_le_zero
      (z := (((1 - t) * T : ℝ) : ℂ) * I) (by simp) (by simp [hy_pos])
    simp only [mul_re, re_ofNat, im_ofNat, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_sub]; nlinarith

private lemma stripPentagon_data {u : ℂ → ℂ} {ε₀ ε T : ℝ} (hε : 0 < ε) (hε_lt : ε < ε₀)
    (hε1 : ε < 1) (hT : 4 ≤ T)
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z)
    (hceil : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 5 / 2 → T ≤ |z.im| →
      ‖orthorecursiveMellin z - 1‖ < 1 / 2 ∧ orthorecursiveMellin z ∈ slitPlane) :
    (∀ i : Fin 5, 0 ≤ (stripPentagon ε T i).re ∧ (stripPentagon ε T i).re ≤ 1 ∧
      0 ≤ (stripPentagon ε T i).im ∧ (stripPentagon ε T i).im ≤ T) ∧
    (∀ w ∈ (stripPentagon ε T).boundary ℝ, w ≠ 1 ∧ orthorecursiveMellin w ≠ 0) ∧
    (∫ t in (0 : ℝ)..(5 : ℝ), deriv (stripPentagon ε T).boundaryParam t •
      logDeriv orthorecursiveMellin ((stripPentagon ε T).boundaryParam t)) = 0 := by
  let P := stripPentagon ε T
  have hverts : ∀ i : Fin 5, 0 ≤ (P i).re ∧ (P i).re ≤ 1 ∧ 0 ≤ (P i).im ∧ (P i).im ≤ T :=
    fun i ↦ by fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P, stripPentagon] <;> linarith
  have hb1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : orthorecursiveSegPath ((1 - ε : ℝ) : ℂ)
      (1 + (ε : ℂ) * I) t ∈ Metric.ball (1 : ℂ) (2 * ε₀) :=
    orthorecursiveSegPath_mem_ball_one_of_re_im_le hε_lt (by simp [abs_of_nonpos, hε.le])
      (by simp [hε.le]) (by simp [hε.le]) (by simp [abs_of_nonneg, hε.le]) ht
  have hn1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      orthorecursiveSegPath ((1 - ε : ℝ) : ℂ) (1 + (ε : ℂ) * I) t ≠ 1 := fun h1 ↦ by
    by_cases ht1 : t = 1
    · subst ht1; rw [orthorecursiveSegPath_one] at h1
      exact hε.ne' (by simpa using congrArg im h1)
    · have hre := congrArg Complex.re h1; rw [orthorecursiveSegPath_re] at hre; simp at hre
      have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1; nlinarith
  have hbdry_ne : ∀ w ∈ P.boundary ℝ, w ≠ 1 ∧ orthorecursiveMellin w ≠ 0 := by
    intro w hw; obtain ⟨i, t, ht, rfl⟩ := (mem_polygon_boundary_iff P w).mp hw
    have hs := stripSeg_eq ε T t; match i with
    | 0 => rw [hs.1]; exact ⟨fun h1 ↦ by have := congrArg re h1; simp at this; nlinarith [ht.2],
        slitPlane_ne_zero (stripSeg0_slit hε hε1 ht)⟩
    | 1 => exact ⟨hn1 ht, not_zero_in_ball_one hu hfac (hb1 ht) (hn1 ht)⟩
    | 2 =>
      rw [hs.2.2.2.1]; have hy_pos : 0 < (1 - t) * ε + t * T := by nlinarith [ht.1, ht.2]
      have hnat := not_mem_natCast_of_im_ne_zero (w := 1 + (((1 - t) * ε + t * T : ℝ) : ℂ) * I)
        (by simp; linarith)
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
      exact ⟨by simpa using hnat 1, mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
        (altDigammaSeries_one_add_mul_I_ne_zero hy_pos).1⟩
    | 3 => rw [hs.2.2.2.2.1]; exact ⟨fun h1 ↦ by have := congrArg im h1; simp at this; linarith,
        slitPlane_ne_zero (hceil _ (by simp; linarith [ht.2]) (by simp; linarith [ht.1])
          (by simp [abs_of_nonneg (by linarith : 0 ≤ T)])).2⟩
    | 4 => rw [hs.2.2.2.2.2]; exact ⟨fun h1 ↦ by have := congrArg re h1; simp at this,
        slitPlane_ne_zero (stripSeg4_slit (by linarith) ht)⟩
  refine ⟨hverts, hbdry_ne, ?_⟩
  have han (i : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :=
    let hm := (mem_polygon_boundary_iff P _).mpr ⟨i, t, ht, rfl⟩
    analyticAt_orthorecursiveMellin_of_re_lt_two (by
      linarith [(polygon_boundary_subset_box P hverts hm).1.2]) (hbdry_ne _ hm).1
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, integral_polygon_logDeriv P fun w hw ↦
      ⟨analyticAt_orthorecursiveMellin_of_re_lt_two (by
        linarith [(polygon_boundary_subset_box P hverts hw).1.2]) (hbdry_ne w hw).1,
        (hbdry_ne w hw).2⟩, Fin.sum_univ_five]
  have he1 : (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 1) (P (finRotate 5 1))) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 1) (P (finRotate 5 1)) t)) =
      Complex.log (u (1 + (ε : ℂ) * I)) - Complex.log (u ((1 - ε : ℝ) : ℂ)) +
        ((Real.pi / 2 : ℝ) : ℂ) * I := by
    have hlog := log_neg_of_im_neg (w := -(I * (ε : ℂ))) (by simp [hε]); rw [neg_neg] at hlog
    have hsub1 : Complex.log (1 - (1 + (ε : ℂ) * I)) - Complex.log (1 - ((1 - ε : ℝ) : ℂ)) =
        -((Real.pi / 2 : ℝ) : ℂ) * I := by
      rw [show 1 - (1 + (ε : ℂ) * I) = -(I * (ε : ℂ)) by ring,
        show 1 - ((1 - ε : ℝ) : ℂ) = (ε : ℂ) by push_cast; ring,
        show Complex.log (-(I * (ε : ℂ))) = -((Real.pi : ℂ) * I) + Complex.log (I * (ε : ℂ)) by
          linear_combination -hlog, log_I_mul_eq_of_re_pos (by simp [hε])]; push_cast; ring
    have he1' := integral_segPath_logDeriv_pole_one_neg hu hfac
      (fun t ht ↦ hb1 ht) (fun t ht ↦ hn1 ht) fun t ht ↦ by
        rw [mem_slitPlane_iff]; by_cases ht1 : t = 1
        · subst ht1; right; rw [orthorecursiveSegPath_one]; simp [hε.ne']
        · left; have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
          rw [sub_re, orthorecursiveSegPath_re]; simp; nlinarith
    change (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath ((1 - ε : ℝ) : ℂ)
      (1 + (ε : ℂ) * I)) t • logDeriv orthorecursiveMellin (orthorecursiveSegPath
      ((1 - ε : ℝ) : ℂ) (1 + (ε : ℂ) * I) t)) = _; rw [he1', hsub1]; ring
  rw [integral_segPath_logDeriv_of_mem_slitPlane (fun t ht ↦ han 0 ht) (fun t ht ↦ by
      dsimp only [P]; rw [(stripSeg_eq ε T t).1]; exact stripSeg0_slit hε hε1 ht),
    he1, show P 2 = 1 + (ε : ℂ) * I from rfl, show P (finRotate 5 2) = 1 + (T : ℂ) * I from rfl,
    integral_vert_one_logDeriv hε (by linarith : 0 < T),
    integral_segPath_logDeriv_of_mem_slitPlane (fun t ht ↦ han 3 ht) (fun t ht ↦ by
      dsimp only [P]; rw [(stripSeg_eq ε T t).2.2.2.2.1]
      exact (hceil _ (by simp; linarith [ht.2]) (by simp; linarith [ht.1])
        (by simp [abs_of_nonneg (by linarith : 0 ≤ T)])).2),
    integral_segPath_logDeriv_of_mem_slitPlane (fun t ht ↦ han 4 ht) (fun t ht ↦ by
      dsimp only [P]; rw [(stripSeg_eq ε T t).2.2.2.2.2]; exact stripSeg4_slit (by linarith) ht)]
  change (Complex.log (orthorecursiveMellin ((1 - ε : ℝ) : ℂ)) -
      Complex.log (orthorecursiveMellin 0)) + _ + _ + (Complex.log (orthorecursiveMellin
      ((T : ℂ) * I)) - Complex.log (orthorecursiveMellin (1 + (T : ℂ) * I))) +
      (Complex.log (orthorecursiveMellin 0) -
        Complex.log (orthorecursiveMellin ((T : ℂ) * I))) = 0
  have hc_1me : Complex.log (orthorecursiveMellin ((1 - ε : ℝ) : ℂ)) =
      Complex.log ((2 / ε : ℝ) : ℂ) + Complex.log (u ((1 - ε : ℝ) : ℂ)) := by
    have hball : ((1 - ε : ℝ) : ℂ) ∈ Metric.ball (1 : ℂ) (2 * ε₀) := by
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 - ε : ℝ) : ℂ) - 1 = ((-ε : ℝ) : ℂ) by push_cast; ring,
        norm_real, norm_neg, Real.norm_of_nonneg hε.le]; linarith
    rw [hfac _ hball (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith),
      show (-2 / (((1 - ε : ℝ) : ℂ) - 1)) * u ((1 - ε : ℝ) : ℂ) =
        ((2 / ε : ℝ) : ℂ) * u ((1 - ε : ℝ) : ℂ) by push_cast; field_simp [hε.ne']; ring]
    exact log_ofReal_mul_eq_add_of_pos (div_pos two_pos hε) (slitPlane_ne_zero (hu _ hball).2.2)
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linear_combination hc_1me - log_two_mul_altDigamma_one_add_mul_I hε (Or.inl (by linarith)) -
    log_orthorecursiveMellin_one_add_mul_I hε hε_lt hu hfac +
    log_two_mul_altDigamma_one_add_mul_I (y := T) (by linarith) (Or.inr (by linarith))

private lemma stripPentagon_winding {ε T : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hT : 4 ≤ T)
    (hverts : ∀ i : Fin 5, 0 ≤ (stripPentagon ε T i).re ∧ (stripPentagon ε T i).re ≤ 1 ∧
      0 ≤ (stripPentagon ε T i).im ∧ (stripPentagon ε T i).im ≤ T) :
    let P := stripPentagon ε T
    let U := {w : ℂ | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < T ∧ w.re - w.im < 1 - ε}
    Convex ℝ U ∧ Disjoint U (P.boundary ℝ) ∧
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) 1 = 0 ∧ (1 / 2 + 2 * I : ℂ) ∈ U ∧
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) (1 / 2 + 2 * I) = 1 := by
  intro P U
  have hconvU : Convex ℝ U := fun u₁ hu₁ u₂ hu₂ α β hα hβ hαβ ↦ by
    have hb := convex_box_Ioo 0 1 0 T ⟨hu₁.1, hu₁.2.1, hu₁.2.2.1, hu₁.2.2.2.1⟩
      ⟨hu₂.1, hu₂.2.1, hu₂.2.2.1, hu₂.2.2.2.1⟩ hα hβ hαβ
    refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ?_⟩
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [zero_add] at hαβ; subst hαβ; simpa using hu₂.2.2.2.2
    · have := mul_pos hα_pos (sub_pos.mpr hu₁.2.2.2.2)
      have := mul_nonneg hβ (sub_nonneg.mpr hu₂.2.2.2.2.le); nlinarith
  have hdisj : Disjoint U (P.boundary ℝ) := Set.disjoint_left.mpr fun w hwU hwb ↦ by
    obtain ⟨i, t, _, rfl⟩ := (mem_polygon_boundary_iff P w).mp hwb; have hs := stripSeg_eq ε T t
    match i with
    | 0 => have h := hwU.2.2.1; rw [hs.1] at h; simp at h
    | 1 => have h := hwU.2.2.2.2; rw [hs.2.1, hs.2.2.1] at h; linarith
    | 2 => have h := hwU.2.1; rw [hs.2.2.2.1] at h; simp at h
    | 3 => have h := hwU.2.2.2.1; rw [hs.2.2.2.2.1] at h; simp at h
    | 4 => have h := hwU.1; rw [hs.2.2.2.2.2] at h; simp at h
  have hwn1 : TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) 1 = 0 := by
    refine pentagon_windingNumber_one_eq_zero P (polygon_boundary_subset_box P hverts)
      (convex_corner_right (1 - ε) ε) (Set.disjoint_left.mpr fun w hwC hwb ↦ ?_) (z_out := 2)
      (fun h2 ↦ by have := h2.1.2; simp at this) (by refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith)
      (by refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith)
    obtain ⟨i, t, ht, rfl⟩ := (mem_polygon_boundary_iff P w).mp hwb; have hs := stripSeg_eq ε T t
    match i with
    | 0 => have h := hwC.1; rw [hs.1] at h; simp at h; nlinarith [ht.2]
    | 1 => have h := hwC.2.2; rw [hs.2.1, hs.2.2.1] at h; linarith
    | 2 => have h := hwC.2.1; rw [hs.2.2.2.1] at h; simp at h; nlinarith [ht.1]
    | 3 => have h := hwC.2.1; rw [hs.2.2.2.2.1] at h; simp at h; linarith
    | 4 => have h := hwC.1; rw [hs.2.2.2.2.2] at h; simp at h; linarith
  have hw₀U : (1 / 2 + 2 * I : ℂ) ∈ U := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  refine ⟨hconvU, hdisj, hwn1, hw₀U, windingNumber_pentagon_eq_one_of_slit P
    (fun hwb ↦ (Set.disjoint_left.mp hdisj) hw₀U hwb)
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inr (by rw [sub_im, (stripSeg_eq ε T t).1]; simp)))
    (fun t ht ↦ mem_slitPlane_iff.mpr (Or.inl (by
      rw [sub_re, (stripSeg_eq ε T t).2.1]; simp; nlinarith [ht.1])))
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inl (by
      rw [sub_re, (stripSeg_eq ε T t).2.2.2.1]; simp; norm_num)))
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inr (by
      rw [neg_im, sub_im, (stripSeg_eq ε T t).2.2.2.2.1]; simp; linarith)))
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inl (by
      rw [neg_re, sub_re, (stripSeg_eq ε T t).2.2.2.2.2]; simp)))
    (by simp only [P, stripPentagon, Matrix.cons_val_zero]
        rw [log_neg_of_im_neg (by simp)]; ring)
    (by rw [show P 3 = 1 + (T : ℂ) * I from rfl]
        have h1 := log_neg_of_im_neg (w := -(1 + (T : ℂ) * I - (1 / 2 + 2 * I)))
          (by simp; linarith)
        rw [neg_neg] at h1; rw [h1]; ring)⟩

/-- Zero-free strip: `D_∞(z) ≠ 0` on `{0 < Re(z) ≤ 1, Im(z) > 0}`. -/
theorem altDigammaSeries_ne_zero_of_re_pos_le_one {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re ≤ 1)
    (hzim : 0 < z.im) : altDigammaSeries z ≠ 0 := by
  by_cases hre1 : z.re = 1
  · rw [show z = 1 + (z.im : ℂ) * I from Complex.ext (by simp [hre1]) (by simp)]
    exact (altDigammaSeries_one_add_mul_I_ne_zero hzim).1
  have hre_lt : z.re < 1 := lt_of_le_of_ne hz1 hre1
  obtain ⟨u, ε₀, hε₀_pos, _, hu1, hu, hfac⟩ := exists_pole_one_factor
  obtain ⟨g, hg_an, hg_eq, hg1⟩ := pole_one_removable_extension hε₀_pos hu1 hu hfac
  obtain ⟨T₀, hT₀4, hceil⟩ := exists_ceiling_bound
  let ε : ℝ := min (min (ε₀ / 2) (1 / 8)) (min (z.re / 2) (min ((1 - z.re) / 2) (z.im / 2)))
  let T : ℝ := max T₀ (z.im + 2)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by norm_num))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hε_lt_ε₀ : ε < ε₀ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hT4 : 4 ≤ T := le_trans hT₀4 (le_max_left _ _)
  let P := stripPentagon ε T
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < T ∧ w.re - w.im < 1 - ε}
  obtain ⟨hverts, hbdry_ne, hint0⟩ := stripPentagon_data hε_pos hε_lt_ε₀ (by linarith) hT4 hu hfac
    fun w hw0 hw5 hy ↦ hceil w hw0 hw5 (le_trans (le_max_left _ _) hy)
  obtain ⟨hconvU, hdisj, hwn1, hw₀U, hw₀_wn⟩ := stripPentagon_winding hε_pos
    (le_trans (min_le_left _ _) (min_le_right _ _)) hT4 hverts
  have hnot_ball {w : ℂ} (hw1 : w ≠ 1) (hfw : orthorecursiveMellin w = 0)
      (hle : |(w - 1).re| + |(w - 1).im| < 2 * ε₀) : False := not_zero_in_ball_one hu hfac
    (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (norm_le_abs_re_add_abs_im _).trans_lt hle))
    hw1 hfw
  have hzerosU : ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc 0 T, w ≠ 1 → orthorecursiveMellin w = 0 → w ∈ U := by
    intro w hwK hw1 hfw; have hnb : w ∉ P.boundary ℝ := fun hwb ↦ (hbdry_ne w hwb).2 hfw
    have hw_re_pos : 0 < w.re := lt_of_le_of_ne hwK.1.1 fun h0 ↦ hnb
      (segPath_mem_boundary_of_eq P 4 (div_nonneg (sub_nonneg.mpr hwK.2.2) (by linarith : 0 ≤ T))
        ((div_le_one (by linarith : 0 < T)).mpr (by linarith [hwK.2.1]))
        (by dsimp only [P]; rw [(stripSeg_eq ε T _).2.2.2.2.2,
              show (1 - (T - w.im) / T) * T = w.im by field_simp [(by linarith : T ≠ 0)]; ring]
            exact Complex.ext (by simp [← h0]) (by simp)))
    have hw_re_lt1 : w.re < 1 := lt_of_le_of_ne hwK.1.2 fun h1 ↦ hnb <| by
      by_cases hw_im_le : w.im ≤ ε
      · exact False.elim (hnot_ball hw1 hfw (by
          rw [sub_re, one_re, h1, sub_self, abs_zero, zero_add, sub_im, one_im, sub_zero,
            abs_of_nonneg hwK.2.1]; linarith))
      · push Not at hw_im_le; have hTe : 0 < T - ε := by linarith
        exact segPath_mem_boundary_of_eq P 2 (div_nonneg (sub_nonneg.mpr hw_im_le.le) hTe.le)
          ((div_le_one hTe).mpr (sub_le_sub_right hwK.2.2 ε))
          (by dsimp only [P]; rw [(stripSeg_eq ε T _).2.2.2.1,
                show (1 - (w.im - ε) / (T - ε)) * ε + (w.im - ε) / (T - ε) * T = w.im by
                  field_simp [hTe.ne']; ring]
              exact Complex.ext (by simp [h1]) (by simp))
    have hw_im_pos : 0 < w.im := lt_of_le_of_ne hwK.2.1 fun h0 ↦ by
      have hnat := not_mem_natCast_of_re_Ioo (w := (w.re : ℂ)) (k := 0)
        (by simpa using hw_re_pos) (by simpa using hw_re_lt1)
      have hfw' : orthorecursiveMellin (w.re : ℂ) = 0 := by
        convert hfw using 2; exact Complex.ext rfl (by simp [← h0])
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat] at hfw'
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
        (altDigammaSeries_ne_zero_of_im_eq_zero hnat) hfw'
    refine ⟨hw_re_pos, hw_re_lt1, hw_im_pos, lt_of_le_of_ne hwK.2.2 fun hT ↦ hnb
      (segPath_mem_boundary_of_eq P 3 (sub_nonneg.mpr hwK.1.2) (by linarith [hwK.1.1])
        (by dsimp only [P]; rw [(stripSeg_eq ε T _).2.2.2.2.1]
            exact Complex.ext (by simp) (by simp [hT]))), ?_⟩
    by_contra! hle; exact hnot_ball hw1 hfw (by
      rw [sub_re, one_re, abs_of_nonpos (by linarith [hwK.1.2]), sub_im, one_im, sub_zero,
        abs_of_nonneg hwK.2.1]; linarith)
  obtain ⟨S, ord, _, hord_pos, _, hiff_S, harg⟩ := argumentPrinciple_pentagon_boxes P
    (a := 0) (b := 1) (c := 0) (d := T) (δ := 1 / 8) (by norm_num) hverts
    (fun w hw ↦ analyticAt_orthorecursiveMellin_of_re_lt_two (by linarith [hw.1.2.1]) hw.2)
    (hg_an _ fun w hw ↦ by linarith [hw.2.1]) hg_eq hg1
    (meromorphicNFOn_orthorecursiveMellin (Set.mem_univ (1 : ℂ))).meromorphicAt
    (by simpa using meromorphicOrderAt_orthorecursiveMellin_nat_add_one 0)
    hbdry_ne hconvU (fun w hwU ↦ ⟨⟨hwU.1.le, hwU.2.1.le⟩, ⟨hwU.2.2.1.le, hwU.2.2.2.1.le⟩⟩)
    hdisj (fun h ↦ by dsimp [U] at h; simp at h) hwn1 hzerosU hw₀U hw₀_wn
  rw [hint0] at harg; intro hdz0
  have hzS : z ∈ S := (hiff_S z ⟨hz0, hre_lt, hzim, by linarith [le_max_right T₀ (z.im + 2)], by
    have h1 : ε < 1 - z.re := lt_of_le_of_lt
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by linarith)
    linarith⟩).mp (by
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries
        (not_mem_natCast_of_im_ne_zero (by simp [hzim.ne'])), hdz0, mul_zero])
  have hre_sum := congrArg Complex.re ((mul_eq_zero.mp harg.symm).resolve_left two_pi_I_ne_zero)
  simp only [zero_re, re_sum, natCast_re] at hre_sum
  linarith [Finset.single_le_sum (fun w _ ↦ Nat.cast_nonneg (α := ℝ) (ord w)) hzS,
    (by exact_mod_cast hord_pos z hzS : (1 : ℝ) ≤ (ord z : ℝ))]

/-- Zero-free half-plane: `g^*(z) ≠ 0` for all `z ≠ 1` with `Re(z) ≤ 1`.
-/
theorem orthorecursiveMellin_ne_zero_of_re_le_one {z : ℂ} (hzre : z.re ≤ 1) (hz1 : z ≠ 1) :
    orthorecursiveMellin z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [orthorecursiveMellin_zero]
  · have hnat : ∀ n : ℕ, z ≠ (n : ℂ) := fun n hn ↦ match n with
      | 0 => hz0 (by simpa using hn) | 1 => hz1 (by simpa using hn)
      | n + 2 => by have hre := congrArg Complex.re hn; simp at hre; linarith
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
    refine mul_ne_zero (mul_ne_zero two_ne_zero hz0) ?_
    rcases lt_or_ge 0 z.re with hz_pos | hz_nonpos
    · rcases lt_trichotomy z.im 0 with him_neg | him0 | him_pos
      · have hc := altDigammaSeries_ne_zero_of_re_pos_le_one
          (z := conj z) (by simpa using hz_pos) (by simpa using hzre) (by simpa using him_neg)
        rw [altDigammaSeries_conj] at hc; exact fun h0 ↦ hc (by rw [h0, map_zero])
      · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him0])]
        exact altDigammaSeries_ne_zero_of_im_eq_zero fun n hn ↦
          hnat n (Complex.ext (by simpa using congrArg Complex.re hn) (by simp [him0]))
      · exact altDigammaSeries_ne_zero_of_re_pos_le_one hz_pos hzre him_pos
    · exact altDigammaSeries_ne_zero_of_re_le_zero hz_nonpos hz0

/-- No nontrivial zero of `g^*(z)` lies in the closed half-plane `Re(z) ≤ 1`. -/
theorem notMem_orthorecursiveZeroSet_of_re_le_one {z : ℂ} (hzre : z.re ≤ 1) :
    z ∉ orthorecursiveZeroSet := by
  intro hz; rw [mem_orthorecursiveZeroSet_iff] at hz
  exact orthorecursiveMellin_ne_zero_of_re_le_one hzre (by simpa using hz.1 0) hz.2

end Papers.arxiv_2505_09645

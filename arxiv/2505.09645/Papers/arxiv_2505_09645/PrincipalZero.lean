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

public import Papers.arxiv_2505_09645.ZeroFreeStrip

import Papers.arxiv_2505_09645.RoucheDisc

/-!
# Principal Strip Zero `ρ₁`, Abscissa `α₁`, and Zero-Free Half-Plane `Re(z) < α₁`

This module formalizes Section 3.6 of Benoit Cloitre's *On the
Orthorecursive Expansion of Unity* (`arXiv:2505.09645`) entirely within
`namespace Papers.arxiv_2505_09645` under standard Lean axioms:
1. Existence and uniqueness (`existsUnique_zero_altDigammaSeries_strip`) of a zero of `D_∞(z)`
   in the open half-strip `{1 < Re(z) < 3 / 2, Im(z) > 0}` via the indented pentagon argument
   principle avoiding the simple pole at `z = 1`.
2. Bounds `1 < α₁ < 143 / 100 < 3 / 2` on `orthorecursiveAlpha1` (`α₁`) combining the strip
   zero, Rouché disc localization from `RoucheDisc`, zero-freeness on `Re(z) ≤ 1`, and compact
   box attainment `∃ ρ ∈ orthorecursiveZeroSet, ρ.re = α₁ ∧ 0 < ρ.im`.
3. Nonvanishing of `g^*(z)` on `{Re(z) < α₁} \ {1}` and `orthorecursiveZeroSet` disjointness on
   `Re(z) < α₁`.
4. The canonical principal upper-half-plane zero `orthorecursiveRho1` (`ρ₁`), proved equal both
   to the Rouché disc zero and to the `Re = α₁` infimum witness, yielding `ρ₁.re = α₁` and
   quantitative box bounds `128 / 100 < Re(ρ₁) < 143 / 100`, `98 / 100 < Im(ρ₁) < 112 / 100`.

## Main declarations

- `Papers.arxiv_2505_09645.existsUnique_zero_altDigammaSeries_strip`,
  `Papers.arxiv_2505_09645.existsUnique_simple_zero_altDigammaSeries_strip`: unique simple
  zero of `D_∞` in `{1 < Re(z) < 3 / 2, Im(z) > 0}`.
- `Papers.arxiv_2505_09645.existsUnique_zero_altDigammaSeries_lower_strip`,
  `Papers.arxiv_2505_09645.existsUnique_simple_zero_altDigammaSeries_lower_strip`: unique simple
  conjugate zero of `D_∞` in `{1 < Re(z) < 3 / 2, Im(z) < 0}`.
- `Papers.arxiv_2505_09645.one_le_orthorecursiveAlpha1`,
  `Papers.arxiv_2505_09645.orthorecursiveAlpha1_lt_three_halves`,
  `Papers.arxiv_2505_09645.orthorecursiveAlpha1_lt_143_div_100`,
  `Papers.arxiv_2505_09645.one_lt_orthorecursiveAlpha1`: sharp bounds on `α₁`.
- `Papers.arxiv_2505_09645.orthorecursiveMellin_ne_zero_of_re_lt_alpha1`,
  `Papers.arxiv_2505_09645.notMem_orthorecursiveZeroSet_of_re_lt_alpha1`: zero-free half-plane
  `Re(z) < α₁`.
- `Papers.arxiv_2505_09645.exists_mem_orthorecursiveZeroSet_re_eq_alpha1`: attainment of `α₁`.
- `Papers.arxiv_2505_09645.orthorecursiveRho1`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_def`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_re_eq_alpha1`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_mem_zeroSet`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_altDigammaSeries`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_ne_zero`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_re_bounds`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_im_pos`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_im_bounds`,
  `Papers.arxiv_2505_09645.orthorecursiveRho1_meromorphicOrderAt`,
  `Papers.arxiv_2505_09645.altDigammaSeries_orthorecursiveRho1_meromorphicOrderAt`,
  `Papers.arxiv_2505_09645.conj_orthorecursiveRho1_meromorphicOrderAt`,
  `Papers.arxiv_2505_09645.altDigammaSeries_conj_orthorecursiveRho1_meromorphicOrderAt`:
  canonical principal zero `ρ₁`, conjugate zero, simplicity, and API.

## Source correspondence

- Section 3.6: all public declarations in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology intervalIntegral
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2505_09645

/-! ### 1. Indented pentagon contour on `{1 < Re(z) < 3 / 2, Im(z) > 0}` -/

private def oneZeroPentagon (ε T : ℝ) : Polygon ℂ 5 :=
  ⟨![((1 + ε : ℝ) : ℂ), ((3 / 2 : ℝ) : ℂ), 3 / 2 + (T : ℂ) * I,
    1 + (T : ℂ) * I, 1 + (ε : ℂ) * I]⟩

private lemma oneZeroSeg_eq (ε T t : ℝ) :
    orthorecursiveSegPath (oneZeroPentagon ε T 0)
        (oneZeroPentagon ε T (finRotate 5 0)) t =
      (((1 - t) * (1 + ε) + t * (3 / 2) : ℝ) : ℂ) ∧
    orthorecursiveSegPath (oneZeroPentagon ε T 1)
        (oneZeroPentagon ε T (finRotate 5 1)) t =
      3 / 2 + ((t * T : ℝ) : ℂ) * I ∧
    orthorecursiveSegPath (oneZeroPentagon ε T 2)
        (oneZeroPentagon ε T (finRotate 5 2)) t =
      (((1 - t) * (3 / 2) + t : ℝ) : ℂ) + (T : ℂ) * I ∧
    orthorecursiveSegPath (oneZeroPentagon ε T 3)
        (oneZeroPentagon ε T (finRotate 5 3)) t =
      1 + (((1 - t) * T + t * ε : ℝ) : ℂ) * I ∧
    (orthorecursiveSegPath (oneZeroPentagon ε T 4)
        (oneZeroPentagon ε T (finRotate 5 4)) t).re = 1 + t * ε ∧
    (orthorecursiveSegPath (oneZeroPentagon ε T 4)
        (oneZeroPentagon ε T (finRotate 5 4)) t).im = (1 - t) * ε := by
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_, ?_, ?_⟩ <;>
    simp [orthorecursiveSegPath_re, orthorecursiveSegPath_im, oneZeroPentagon] <;> ring

private lemma oneZeroPentagon_data {u : ℂ → ℂ} {ε₀ ε T : ℝ} (hε : 0 < ε) (hε_lt : ε < ε₀)
    (hε8 : ε ≤ 1 / 8) (hT : 4 ≤ T)
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z)
    (hceil : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 5 / 2 → T ≤ |z.im| →
      ‖orthorecursiveMellin z - 1‖ < 1 / 2 ∧ orthorecursiveMellin z ∈ slitPlane) :
    (∀ i : Fin 5, 1 ≤ (oneZeroPentagon ε T i).re ∧ (oneZeroPentagon ε T i).re ≤ 3 / 2 ∧
      0 ≤ (oneZeroPentagon ε T i).im ∧ (oneZeroPentagon ε T i).im ≤ T) ∧
    (∀ w ∈ (oneZeroPentagon ε T).boundary ℝ, w ≠ 1 ∧ orthorecursiveMellin w ≠ 0) ∧
    (∫ t in (0 : ℝ)..(5 : ℝ), deriv (oneZeroPentagon ε T).boundaryParam t •
      logDeriv orthorecursiveMellin ((oneZeroPentagon ε T).boundaryParam t)) =
      2 * (Real.pi : ℂ) * I := by
  let P := oneZeroPentagon ε T
  have hverts : ∀ i : Fin 5, 1 ≤ (P i).re ∧ (P i).re ≤ 3 / 2 ∧
      0 ≤ (P i).im ∧ (P i).im ≤ T := fun i ↦ by
    fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P, oneZeroPentagon] <;> linarith
  have hb4 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : orthorecursiveSegPath (1 + (ε : ℂ) * I)
      ((1 + ε : ℝ) : ℂ) t ∈ Metric.ball (1 : ℂ) (2 * ε₀) :=
    orthorecursiveSegPath_mem_ball_one_of_re_im_le hε_lt (by simp [hε.le])
      (by simp [abs_of_nonneg hε.le]) (by simp [abs_of_nonneg hε.le]) (by simp [hε.le]) ht
  have hn4 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      orthorecursiveSegPath (1 + (ε : ℂ) * I) ((1 + ε : ℝ) : ℂ) t ≠ 1 := fun h1 ↦ by
    by_cases ht0 : t = 0
    · subst ht0; rw [orthorecursiveSegPath_zero] at h1
      exact hε.ne' (by simpa using congrArg im h1)
    · have hre := congrArg Complex.re h1; rw [orthorecursiveSegPath_re] at hre; simp at hre
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); nlinarith
  have h32_nat : ∀ n : ℕ, (3 / 2 : ℝ) ≠ (n : ℝ) := fun n hn ↦ by
    have : 3 = 2 * n := by exact_mod_cast (show (3 : ℝ) = 2 * (n : ℝ) by linarith)
    omega
  have h32_re_neg : (altDigammaSeries (3 / 2 : ℂ)).re < 0 := by
    have hsign := (altDigammaSeries_real_sign_Ioo 1 (x := 3 / 2) ⟨by norm_num, by norm_num⟩).1
    simp only [pow_one, neg_one_mul] at hsign
    norm_num at hsign ⊢; linarith
  have hseg0_neg_slit : ∀ t ∈ Icc (0 : ℝ) 1, -orthorecursiveMellin
      (orthorecursiveSegPath (P 0) (P (finRotate 5 0)) t) ∈ slitPlane := fun t ht ↦ by
    rw [(oneZeroSeg_eq ε T t).1]
    let x : ℝ := (1 - t) * (1 + ε) + t * (3 / 2)
    have hx_gt1 : 1 < x := by dsimp [x]; nlinarith [ht.1, ht.2]
    have hx_lt2 : x < 2 := by dsimp [x]; nlinarith [ht.1, ht.2]
    have hnat := not_mem_natCast_of_re_Ioo (w := (x : ℂ)) (k := 1)
      (by simp; linarith) (by simp; linarith)
    rw [mem_slitPlane_iff]; left; rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
    have hsign := (altDigammaSeries_real_sign_Ioo 1 (x := x)
      ⟨by simp; linarith, by norm_num; linarith⟩).1
    simp only [pow_one, neg_one_mul] at hsign
    rw [show (2 * (x : ℂ) * altDigammaSeries (x : ℂ)) =
      ((2 * x : ℝ) : ℂ) * altDigammaSeries (x : ℂ) by push_cast; ring]
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hbdry_ne : ∀ w ∈ P.boundary ℝ, w ≠ 1 ∧ orthorecursiveMellin w ≠ 0 := by
    intro w hw; obtain ⟨i, t, ht, rfl⟩ := (mem_polygon_boundary_iff P w).mp hw
    have hs := oneZeroSeg_eq ε T t; match i with
    | 0 =>
      have hne := slitPlane_ne_zero (hseg0_neg_slit t ht)
      rw [hs.1] at hne ⊢
      exact ⟨fun h1 ↦ by have := congrArg re h1; simp at this; nlinarith [ht.1, ht.2],
        neg_ne_zero.mp hne⟩
    | 1 =>
      rw [hs.2.1]
      have hnat : ∀ n : ℕ, (3 / 2 + ((t * T : ℝ) : ℂ) * I) ≠ (n : ℂ) := fun n hn ↦
        h32_nat n (by simpa using congrArg Complex.re hn)
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
      refine ⟨by simpa using hnat 1, mul_ne_zero (mul_ne_zero two_ne_zero
        (by simpa using hnat 0)) ?_⟩
      simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using
        altDigammaSeries_wall_ne_zero (x := 3 / 2) (y := t * T)
          (by simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using h32_re_neg.ne)
          fun y hy ↦ by
            simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using
              altDigammaSeries_three_halves_add_mul_I_im_neg hy
    | 2 =>
      rw [hs.2.2.1]; exact ⟨fun h1 ↦ by have := congrArg im h1; simp at this; linarith,
        slitPlane_ne_zero (hceil _ (by simp; nlinarith [ht.1, ht.2])
          (by simp; nlinarith [ht.1, ht.2]) (by simp [abs_of_nonneg (by linarith : 0 ≤ T)])).2⟩
    | 3 =>
      rw [hs.2.2.2.1]
      have hy_pos : 0 < (1 - t) * T + t * ε := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp; linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (by linarith))
            (mul_pos ht0 hε)
      have hnat := not_mem_natCast_of_im_ne_zero (w := 1 + (((1 - t) * T + t * ε : ℝ) : ℂ) * I)
        (by simp; linarith)
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
      exact ⟨by simpa using hnat 1, mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
        (altDigammaSeries_one_add_mul_I_ne_zero hy_pos).1⟩
    | 4 => exact ⟨hn4 ht, not_zero_in_ball_one hu hfac (hb4 ht) (hn4 ht)⟩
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
      (Complex.log (2 * (3 / 2 + (T : ℂ) * I)) - Complex.log (2 * (3 / 2 : ℂ))) +
      (Complex.log (-altDigammaSeries (3 / 2 + (T : ℂ) * I)) -
        Complex.log (-altDigammaSeries (3 / 2 : ℂ))) := by
    have h1 := integral_vert_neg_wall_logDeriv (x := 3 / 2) 0 T (by norm_num) h32_nat
      (by simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using h32_re_neg)
      fun y hy ↦ by
        simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using
          altDigammaSeries_three_halves_add_mul_I_im_neg hy
    simpa [P, oneZeroPentagon] using h1
  have he4 : (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 4) (P (finRotate 5 4))) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 4) (P (finRotate 5 4)) t)) =
      Complex.log (u ((1 + ε : ℝ) : ℂ)) - Complex.log (u (1 + (ε : ℂ) * I)) +
        ((Real.pi / 2 : ℝ) : ℂ) * I := by
    have h1 := integral_segPath_logDeriv_pole_one hu hfac (fun t ht ↦ hb4 ht) (fun t ht ↦ hn4 ht)
      fun t ht ↦ by
        rw [mem_slitPlane_iff]; by_cases ht0 : t = 0
        · subst ht0; right; rw [orthorecursiveSegPath_zero]; simp [hε.ne']
        · left; have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          rw [sub_re, orthorecursiveSegPath_re]; simp; nlinarith
    have hsub : Complex.log (((1 + ε : ℝ) : ℂ) - 1) - Complex.log (1 + (ε : ℂ) * I - 1) =
        -((Real.pi / 2 : ℝ) : ℂ) * I := by
      rw [show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring,
        show 1 + (ε : ℂ) * I - 1 = I * (ε : ℂ) by ring,
        log_I_mul_eq_of_re_pos (by simp [hε])]; push_cast; ring
    change (∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (1 + (ε : ℂ) * I)
      ((1 + ε : ℝ) : ℂ)) t • logDeriv orthorecursiveMellin (orthorecursiveSegPath
      (1 + (ε : ℂ) * I) ((1 + ε : ℝ) : ℂ) t)) = _; rw [h1, hsub]; ring
  rw [integral_segPath_logDeriv_of_neg_mem_slitPlane (fun t ht ↦ han 0 ht) hseg0_neg_slit,
    he1, integral_segPath_logDeriv_of_mem_slitPlane (fun t ht ↦ han 2 ht) (fun t ht ↦ by
      dsimp only [P]; rw [(oneZeroSeg_eq ε T t).2.2.1]
      exact (hceil _ (by simp; nlinarith [ht.1, ht.2]) (by simp; nlinarith [ht.1, ht.2])
        (by simp [abs_of_nonneg (by linarith : 0 ≤ T)])).2),
    show P 3 = 1 + (T : ℂ) * I from rfl, show P (finRotate 5 3) = 1 + (ε : ℂ) * I from rfl,
    integral_vert_one_logDeriv (by linarith) hε, he4]
  change (Complex.log (-orthorecursiveMellin ((3 / 2 : ℝ) : ℂ)) -
      Complex.log (-orthorecursiveMellin ((1 + ε : ℝ) : ℂ))) + _ +
      (Complex.log (orthorecursiveMellin (1 + (T : ℂ) * I)) -
        Complex.log (orthorecursiveMellin (3 / 2 + (T : ℂ) * I))) + _ + _ =
      2 * (Real.pi : ℂ) * I
  have hc_1pe : Complex.log (-orthorecursiveMellin ((1 + ε : ℝ) : ℂ)) =
      Complex.log ((2 / ε : ℝ) : ℂ) + Complex.log (u ((1 + ε : ℝ) : ℂ)) := by
    have hball : ((1 + ε : ℝ) : ℂ) ∈ Metric.ball (1 : ℂ) (2 * ε₀) := by
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring,
        norm_real, Real.norm_of_nonneg hε.le]; linarith
    rw [hfac _ hball (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith),
      show -((-2 / (((1 + ε : ℝ) : ℂ) - 1)) * u ((1 + ε : ℝ) : ℂ)) =
        ((2 / ε : ℝ) : ℂ) * u ((1 + ε : ℝ) : ℂ) by push_cast; field_simp [hε.ne']; ring]
    exact log_ofReal_mul_eq_add_of_pos (div_pos two_pos hε) (slitPlane_ne_zero (hu _ hball).2.2)
  have hc_32_0 := log_neg_orthorecursiveMellin_of_pos_real_neg (x := 3 / 2) (by norm_num)
    (fun n hn ↦ h32_nat n (by simpa using congrArg Complex.re hn))
    (by simpa [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num] using h32_re_neg)
  have hc_32_T := log_three_halves_add_mul_I_neg (y := T) (by linarith)
  have hc_1pe_a := log_two_mul_altDigamma_one_add_mul_I hε (Or.inl (by linarith))
  have hc_1pe_b := log_orthorecursiveMellin_one_add_mul_I hε hε_lt hu hfac
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc_1pT := log_two_mul_altDigamma_one_add_mul_I (y := T) (by linarith)
    (Or.inr (by linarith))
  push_cast at hc_1pe hc_1pe_b hc_32_0 ⊢
  linear_combination -hc_1pe - hc_32_0 + hc_32_T + hc_1pe_a + hc_1pe_b - hc_1pT

private lemma oneZeroPentagon_winding {ε T : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hT : 4 ≤ T)
    (hverts : ∀ i : Fin 5, 1 ≤ (oneZeroPentagon ε T i).re ∧ (oneZeroPentagon ε T i).re ≤ 3 / 2 ∧
      0 ≤ (oneZeroPentagon ε T i).im ∧ (oneZeroPentagon ε T i).im ≤ T) :
    let P := oneZeroPentagon ε T
    let U := {w : ℂ | 1 < w.re ∧ w.re < 3 / 2 ∧ ε < w.im ∧ w.im < T}
    Convex ℝ U ∧ Disjoint U (P.boundary ℝ) ∧
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) 1 = 0 ∧ (5 / 4 + 2 * I : ℂ) ∈ U ∧
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) (5 / 4 + 2 * I) = 1 := by
  intro P U
  have hdisj : Disjoint U (P.boundary ℝ) := Set.disjoint_left.mpr fun w hwU hwb ↦ by
    obtain ⟨i, t, ht, rfl⟩ := (mem_polygon_boundary_iff P w).mp hwb
    have hs := oneZeroSeg_eq ε T t
    match i with
    | 0 => have h := hwU.2.2.1; rw [hs.1] at h; simp at h; linarith
    | 1 => have h := hwU.2.1; rw [hs.2.1] at h; simp at h
    | 2 => have h := hwU.2.2.2; rw [hs.2.2.1] at h; simp at h
    | 3 => have h := hwU.1; rw [hs.2.2.2.1] at h; simp at h
    | 4 => have h := hwU.2.2.1; rw [hs.2.2.2.2.2] at h; nlinarith [ht.1]
  have hwn1 : TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) 1 = 0 := by
    refine pentagon_windingNumber_one_eq_zero P (polygon_boundary_subset_box P hverts)
      (convex_corner_left (1 + ε) ε) (Set.disjoint_left.mpr fun w hwC hwb ↦ ?_) (z_out := 0)
      (fun h0 ↦ by have := h0.1.1; simp at this; linarith)
      (by refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith)
      (by refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith)
    obtain ⟨i, t, ht, rfl⟩ := (mem_polygon_boundary_iff P w).mp hwb
    have hs := oneZeroSeg_eq ε T t
    match i with
    | 0 => have h := hwC.1; rw [hs.1] at h; simp at h; nlinarith [ht.1]
    | 1 => have h := hwC.1; rw [hs.2.1] at h; simp at h; linarith
    | 2 => have h := hwC.2.1; rw [hs.2.2.1] at h; simp at h; linarith
    | 3 => have h := hwC.2.1; rw [hs.2.2.2.1] at h; simp at h; nlinarith [ht.2]
    | 4 => have h := hwC.2.2; rw [hs.2.2.2.2.1, hs.2.2.2.2.2] at h; linarith
  have hw₀U : (5 / 4 + 2 * I : ℂ) ∈ U := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  refine ⟨convex_box_Ioo 1 (3 / 2) ε T, hdisj, hwn1, hw₀U, windingNumber_pentagon_eq_one_of_slit P
    (fun hwb ↦ (Set.disjoint_left.mp hdisj) hw₀U hwb)
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inr (by rw [sub_im, (oneZeroSeg_eq ε T t).1]; simp)))
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inl (by
      rw [sub_re, (oneZeroSeg_eq ε T t).2.1]; simp; norm_num)))
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inr (by
      rw [sub_im, (oneZeroSeg_eq ε T t).2.2.1]; simp; linarith)))
    (fun t _ ↦ mem_slitPlane_iff.mpr (Or.inl (by
      rw [neg_re, sub_re, (oneZeroSeg_eq ε T t).2.2.2.1]; simp; norm_num)))
    (fun t ht ↦ mem_slitPlane_iff.mpr (Or.inr (by
      rw [neg_im, sub_im, (oneZeroSeg_eq ε T t).2.2.2.2.2]; simp; nlinarith [ht.1])))
    (by simp only [P, oneZeroPentagon, Matrix.cons_val_zero]
        rw [log_neg_of_im_neg (by simp)]; ring)
    (by rw [show P 3 = 1 + (T : ℂ) * I from rfl]
        have h1 := log_neg_of_im_neg (w := -(1 + (T : ℂ) * I - (5 / 4 + 2 * I)))
          (by simp; linarith)
        rw [neg_neg] at h1; linear_combination h1)⟩

private lemma exists_im_strip_ne_zero {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ∀ w : ℂ, 1 + ε₀ / 2 ≤ w.re → w.re ≤ 3 / 2 →
      0 ≤ w.im → w.im ≤ ε₁ → orthorecursiveMellin w ≠ 0 := by
  let K₁ : Set ℂ := Icc (1 + ε₀ / 2) (3 / 2) ×ℂ Icc (0 : ℝ) 1
  have hK₁_comp : IsCompact K₁ := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn orthorecursiveMellin K₁ := fun w hw ↦
    (analyticAt_orthorecursiveMellin_of_re_lt_two (by linarith [hw.1.2]) fun h1 ↦ by
      have := congrArg Complex.re h1; simp at this
      linarith [hw.1.1]).continuousAt.continuousWithinAt
  let Z₁ : Set ℂ := {w ∈ K₁ | orthorecursiveMellin w = 0}
  have hZ₁_comp : IsCompact Z₁ := hK₁_comp.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hK₁_comp.isClosed isClosed_singleton) (fun _ h ↦ h.1)
  by_cases hne : Z₁.Nonempty
  · obtain ⟨w₀, hw₀Z, hw₀_min⟩ := hZ₁_comp.exists_isMinOn hne Complex.continuous_im.continuousOn
    have hw₀_pos : 0 < w₀.im := lt_of_le_of_ne hw₀Z.1.2.1 fun him0 ↦ by
      have hnat := not_mem_natCast_of_re_Ioo (w := (w₀.re : ℂ)) (k := 1)
        (by simp; linarith [hw₀Z.1.1.1]) (by simp; linarith [hw₀Z.1.1.2])
      have hfw0 : orthorecursiveMellin (w₀.re : ℂ) = 0 := by
        convert hw₀Z.2 using 2; exact Complex.ext rfl (by simp [← him0])
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat] at hfw0
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
        (altDigammaSeries_ne_zero_of_im_eq_zero hnat) hfw0
    refine ⟨w₀.im / 2, by linarith, by linarith [hw₀Z.1.2.2], fun w h1 h2 h3 h4 hfw ↦ ?_⟩
    have hle := hw₀_min ⟨⟨⟨h1, h2⟩, ⟨h3, by linarith [hw₀Z.1.2.2]⟩⟩, hfw⟩
    change w₀.im ≤ w.im at hle; linarith
  · exact ⟨1, zero_lt_one, le_rfl, fun w h1 h2 h3 h4 hfw ↦
      hne ⟨w, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hfw⟩⟩

/-! ### 2. Unique strip zero, `α₁` bounds, and zero-free half-plane -/

private lemma exists_unique_rho1_with_order :
    ∃ ρ : ℂ, 1 < ρ.re ∧ ρ.re < 3 / 2 ∧ 0 < ρ.im ∧ altDigammaSeries ρ = 0 ∧
      meromorphicOrderAt orthorecursiveMellin ρ = (1 : ℤ) ∧
      (∀ ρ' : ℂ, 1 < ρ'.re → ρ'.re < 3 / 2 → 0 < ρ'.im →
        altDigammaSeries ρ' = 0 → ρ' = ρ) := by
  obtain ⟨u, ε₀, hε₀_pos, _, hu1, hu, hfac⟩ := exists_pole_one_factor
  obtain ⟨g, hg_an, hg_eq, hg1⟩ := pole_one_removable_extension hε₀_pos hu1 hu hfac
  obtain ⟨T, hT4, hceil⟩ := exists_ceiling_bound
  obtain ⟨ε₁, hε₁_pos, _, hstrip_ne⟩ := exists_im_strip_ne_zero hε₀_pos
  let ε : ℝ := min (min (ε₀ / 2) (1 / 8)) (ε₁ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hε_lt_ε₀ : ε < ε₀ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hε8 : ε ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_ε₁ : ε < ε₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let P := oneZeroPentagon ε T
  let U : Set ℂ := {w : ℂ | 1 < w.re ∧ w.re < 3 / 2 ∧ ε < w.im ∧ w.im < T}
  obtain ⟨hverts, hbdry_ne, hint_2pi⟩ :=
    oneZeroPentagon_data hε_pos hε_lt_ε₀ hε8 hT4 hu hfac hceil
  obtain ⟨hconvU, hdisj, hwn1, hw₀U, hw₀_wn⟩ := oneZeroPentagon_winding hε_pos hε8 hT4 hverts
  have hnot_ball {w : ℂ} (hw1 : w ≠ 1) (hfw : orthorecursiveMellin w = 0)
      (hle : |(w - 1).re| + |(w - 1).im| < 2 * ε₀) : False := not_zero_in_ball_one hu hfac
    (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (norm_le_abs_re_add_abs_im _).trans_lt hle))
    hw1 hfw
  have hzerosU : ∀ w ∈ Icc (1 : ℝ) (3 / 2) ×ℂ Icc 0 T,
      w ≠ 1 → orthorecursiveMellin w = 0 → w ∈ U := by
    intro w hwK hw1 hfw; have hnb : w ∉ P.boundary ℝ := fun hwb ↦ (hbdry_ne w hwb).2 hfw
    have hw_re_gt1 : 1 < w.re := lt_of_le_of_ne hwK.1.1 fun h1 ↦ hnb <| by
      by_cases hw_im_le : w.im ≤ ε
      · exact False.elim (hnot_ball hw1 hfw (by
          rw [sub_re, one_re, ← h1, sub_self, abs_zero, zero_add, sub_im, one_im, sub_zero,
            abs_of_nonneg hwK.2.1]; linarith))
      · push Not at hw_im_le; have hTe : 0 < T - ε := by linarith
        exact segPath_mem_boundary_of_eq P 3 (t := (T - w.im) / (T - ε))
          (div_nonneg (sub_nonneg.mpr hwK.2.2) hTe.le)
          ((div_le_one hTe).mpr (sub_le_sub_left hw_im_le.le T))
          (by dsimp only [P]; rw [(oneZeroSeg_eq ε T _).2.2.2.1]
              rw [show (1 - (T - w.im) / (T - ε)) * T + (T - w.im) / (T - ε) * ε = w.im by
                field_simp [hTe.ne']; ring]
              exact Complex.ext (by simp [← h1]) (by simp))
    have hw_re_lt : w.re < 3 / 2 := lt_of_le_of_ne hwK.1.2 fun h32 ↦ hnb
      (segPath_mem_boundary_of_eq P 1 (t := w.im / T) (div_nonneg hwK.2.1 (by linarith))
        ((div_le_one (by linarith)).mpr hwK.2.2)
        (by dsimp only [P]; rw [(oneZeroSeg_eq ε T _).2.1]
            rw [div_mul_cancel₀ _ (by linarith : T ≠ 0)]
            exact Complex.ext (by simp [h32]) (by simp)))
    have hw_im_gt : ε < w.im := by
      by_contra! hw_im_le; by_cases hw_re_ge : 1 + ε₀ / 2 ≤ w.re
      · exact hstrip_ne w hw_re_ge hwK.1.2 hwK.2.1 (by linarith) hfw
      · push Not at hw_re_ge
        exact False.elim (hnot_ball hw1 hfw (by
          rw [sub_re, one_re, abs_of_nonneg (by linarith), sub_im, one_im, sub_zero,
            abs_of_nonneg hwK.2.1]; linarith))
    exact ⟨hw_re_gt1, hw_re_lt, hw_im_gt, lt_of_le_of_ne hwK.2.2 fun hT ↦ hnb
      (segPath_mem_boundary_of_eq P 2 (t := 3 - 2 * w.re)
        (by linarith [hwK.1.2]) (by linarith [hwK.1.1])
        (by dsimp only [P]; rw [(oneZeroSeg_eq ε T _).2.2.1]
            exact Complex.ext (by simp; ring) (by simp [hT])))⟩
  obtain ⟨S, ord, hSU, hord_pos, hord_mero, hiff_S, harg⟩ := argumentPrinciple_pentagon_boxes P
    (a := 1) (b := 3 / 2) (c := 0) (d := T) (δ := 1 / 8) (by norm_num) hverts
    (fun w hw ↦ analyticAt_orthorecursiveMellin_of_re_lt_two (by linarith [hw.1.2.1]) hw.2)
    (hg_an _ fun w hw ↦ by linarith [hw.2.1]) hg_eq hg1
    (meromorphicNFOn_orthorecursiveMellin (Set.mem_univ (1 : ℂ))).meromorphicAt
    (by simpa using meromorphicOrderAt_orthorecursiveMellin_nat_add_one 0)
    hbdry_ne hconvU
    (fun w hwU ↦ ⟨⟨hwU.1.le, hwU.2.1.le⟩, ⟨by linarith [hwU.2.2.1], hwU.2.2.2.le⟩⟩)
    hdisj (by simp) hwn1 hzerosU hw₀U hw₀_wn
  rw [hint_2pi] at harg
  have hsum_one : (∑ w ∈ S, (ord w : ℂ)) = 1 :=
    mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination -harg)
  have hre_sum := congrArg Complex.re hsum_one
  simp only [one_re, re_sum, natCast_re] at hre_sum
  have hS_ne : S.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hre_sum; norm_num at hre_sum
  obtain ⟨ρ, hρS⟩ := hS_ne; have hρU := hSU ρ hρS
  have hρ_dz : altDigammaSeries ρ = 0 := by
    have hρf := (hiff_S ρ hρU).mpr hρS
    have hnat := not_mem_natCast_of_im_ne_zero (w := ρ) (by linarith [lt_trans hε_pos hρU.2.2.1])
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat] at hρf
    exact (mul_eq_zero.mp hρf).resolve_left (mul_ne_zero two_ne_zero (by simpa using hnat 0))
  have hord_eq_one : ord ρ = 1 := by
    have hle_sum := Finset.single_le_sum (f := fun w ↦ (ord w : ℝ))
      (fun w _ ↦ Nat.cast_nonneg (ord w)) hρS
    have h1 : (1 : ℝ) ≤ (ord ρ : ℝ) := by exact_mod_cast hord_pos ρ hρS
    exact_mod_cast (by linarith : (ord ρ : ℝ) = 1)
  have hρ_mero : meromorphicOrderAt orthorecursiveMellin ρ = (1 : ℤ) := by
    rw [hord_mero ρ hρS, hord_eq_one]; norm_cast
  refine ⟨ρ, hρU.1, hρU.2.1, lt_trans hε_pos hρU.2.2.1, hρ_dz, hρ_mero,
    fun ρ' h1 h32 him hdz ↦ ?_⟩
  have hρ'f : orthorecursiveMellin ρ' = 0 := by
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries
      (not_mem_natCast_of_im_ne_zero (by simp [him.ne'])), hdz, mul_zero]
  have hρ'T : ρ'.im < T := by
    by_contra! hge
    exact slitPlane_ne_zero (hceil ρ' (by linarith) (by linarith)
      (by rwa [abs_of_nonneg him.le])).2 hρ'f
  have hρ'S : ρ' ∈ S := (hiff_S ρ' (hzerosU ρ' ⟨⟨h1.le, h32.le⟩, ⟨him.le, hρ'T.le⟩⟩
    (fun h_eq ↦ by rw [h_eq, one_re] at h1; exact lt_irrefl 1 h1) hρ'f)).mp hρ'f
  by_contra hne
  have hpair : ({ρ, ρ'} : Finset ℂ) ⊆ S := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hρS
    · rw [Finset.mem_singleton.mp hw']; exact hρ'S
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ (ord w : ℝ)) hpair
    (fun (_ : ℂ) _ _ ↦ Nat.cast_nonneg _)
  rw [Finset.sum_pair (Ne.symm hne)] at hle
  linarith [(by exact_mod_cast hord_pos ρ hρS : (1 : ℝ) ≤ (ord ρ : ℝ)),
    (by exact_mod_cast hord_pos ρ' hρ'S : (1 : ℝ) ≤ (ord ρ' : ℝ))]

/-- Principal strip uniqueness: `D_∞(z)` has a unique zero `ρ₁` in the
open half-strip `{1 < Re(z) < 3 / 2, Im(z) > 0}`. -/
theorem existsUnique_zero_altDigammaSeries_strip :
    ∃! ρ : ℂ, 1 < ρ.re ∧ ρ.re < 3 / 2 ∧ 0 < ρ.im ∧ altDigammaSeries ρ = 0 := by
  obtain ⟨ρ, h1, h32, him, hdz, _, huniq⟩ := exists_unique_rho1_with_order
  exact ⟨ρ, ⟨h1, h32, him, hdz⟩, fun ρ' ⟨h1', h32', him', hdz'⟩ ↦ huniq ρ' h1' h32' him' hdz'⟩

private theorem one_le_re_of_mem_orthorecursiveZeroSet {z : ℂ}
    (hz : z ∈ orthorecursiveZeroSet) : 1 ≤ z.re := by
  by_contra! hlt; exact notMem_orthorecursiveZeroSet_of_re_le_one hlt.le hz

private theorem bddBelow_re_orthorecursiveZeroSet :
    BddBelow (Complex.re '' orthorecursiveZeroSet) :=
  ⟨1, by rintro x ⟨z, hz, rfl⟩; exact one_le_re_of_mem_orthorecursiveZeroSet hz⟩

/-- Lower bound `1 ≤ α₁` on the spectral zero abscissa. -/
theorem one_le_orthorecursiveAlpha1 : 1 ≤ orthorecursiveAlpha1 := by
  obtain ⟨ρ, ⟨_, _, hρim, hρdz⟩, _⟩ := existsUnique_zero_altDigammaSeries_strip
  have hρ_mem : ρ ∈ orthorecursiveZeroSet := mem_orthorecursiveZeroSet_iff_altDigammaSeries.mpr
    ⟨not_mem_natCast_of_im_ne_zero (by simp [hρim.ne']), hρdz⟩
  rw [orthorecursiveAlpha1_def]
  exact le_csInf ⟨ρ.re, ⟨ρ, hρ_mem, rfl⟩⟩
    (by rintro x ⟨z, hz, rfl⟩; exact one_le_re_of_mem_orthorecursiveZeroSet hz)

/-- Upper bound `α₁ < 3 / 2` on the spectral zero abscissa. -/
theorem orthorecursiveAlpha1_lt_three_halves : orthorecursiveAlpha1 < 3 / 2 := by
  obtain ⟨ρ, ⟨_, hρ32, hρim, hρdz⟩, _⟩ := existsUnique_zero_altDigammaSeries_strip
  have hρ_mem : ρ ∈ orthorecursiveZeroSet := mem_orthorecursiveZeroSet_iff_altDigammaSeries.mpr
    ⟨not_mem_natCast_of_im_ne_zero (by simp [hρim.ne']), hρdz⟩
  rw [orthorecursiveAlpha1_def]
  exact lt_of_le_of_lt (csInf_le bddBelow_re_orthorecursiveZeroSet ⟨ρ, hρ_mem, rfl⟩) hρ32

/-- Quantitative Rouché upper bound `α₁ < 143 / 100`. -/
theorem orthorecursiveAlpha1_lt_143_div_100 : orthorecursiveAlpha1 < 143 / 100 := by
  obtain ⟨ρ, _, hρ_mem, _, hρ_lt, _, _⟩ := exists_zero_altDigammaSeries_roucheBall
  rw [orthorecursiveAlpha1_def]
  exact lt_of_le_of_lt (csInf_le bddBelow_re_orthorecursiveZeroSet ⟨ρ, hρ_mem, rfl⟩) hρ_lt

/-- Every point `z ≠ 1` with `Re(z) < α₁` is nonvanishing for `g^*(z)`. -/
theorem orthorecursiveMellin_ne_zero_of_re_lt_alpha1 {z : ℂ} (hzre : z.re < orthorecursiveAlpha1)
    (hz1 : z ≠ 1) : orthorecursiveMellin z ≠ 0 := by
  intro hfz
  have hmem : z ∈ orthorecursiveZeroSet := by
    rw [mem_orthorecursiveZeroSet_iff]
    refine ⟨fun n hzn ↦ ?_, hfz⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hz1 (by simpa using hzn)
    · have hre := congrArg Complex.re hzn; simp only [add_re, natCast_re, one_re] at hre
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      linarith [orthorecursiveAlpha1_lt_three_halves]
  rw [orthorecursiveAlpha1_def] at hzre
  exact not_le_of_gt hzre (csInf_le bddBelow_re_orthorecursiveZeroSet ⟨z, hmem, rfl⟩)

/-- No nontrivial zero of `g^*(z)` lies in the open half-plane `Re(z) < α₁`. -/
theorem notMem_orthorecursiveZeroSet_of_re_lt_alpha1 {z : ℂ}
    (hzre : z.re < orthorecursiveAlpha1) : z ∉ orthorecursiveZeroSet := by
  intro hz; rw [mem_orthorecursiveZeroSet_iff] at hz
  exact orthorecursiveMellin_ne_zero_of_re_lt_alpha1 hzre (by simpa using hz.1 0) hz.2

/-- Attainment of `α₁`: there exists a genuine complex zero
`ρ ∈ orthorecursiveZeroSet` in the upper half-plane with `Re(ρ) = α₁`. -/
theorem exists_mem_orthorecursiveZeroSet_re_eq_alpha1 :
    ∃ ρ ∈ orthorecursiveZeroSet, ρ.re = orthorecursiveAlpha1 ∧ 0 < ρ.im := by
  obtain ⟨u, ε₀, hε₀_pos, _, _, hu, hfac⟩ := exists_pole_one_factor
  obtain ⟨T₀, _, hceil⟩ := exists_ceiling_bound
  let K : Set ℂ := Icc (1 : ℝ) (3 / 2) ×ℂ Icc 0 T₀
  let S_box : Set ℂ := {w ∈ K | w ∉ Metric.ball (1 : ℂ) ε₀ ∧ orthorecursiveMellin w = 0}
  have hS_eq : S_box = orthorecursiveZeroSet ∩ K := by
    ext w; simp only [S_box, Set.mem_ofPred_eq, Set.mem_inter_iff]; constructor
    · rintro ⟨hwK, hnotball, hfw⟩
      rw [mem_orthorecursiveZeroSet_iff]; refine ⟨⟨fun n hwn ↦ ?_, hfw⟩, hwK⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hnotball (by rw [show w = 1 by simpa using hwn]; exact Metric.mem_ball_self hε₀_pos)
      · have hre := congrArg Complex.re hwn; simp only [add_re, natCast_re, one_re] at hre
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        linarith [hwK.1.2]
    · rintro ⟨hwZ, hwK⟩; rw [mem_orthorecursiveZeroSet_iff] at hwZ
      refine ⟨hwK, fun hball ↦ ?_, hwZ.2⟩
      have hball2 : w ∈ Metric.ball (1 : ℂ) (2 * ε₀) := by
        rw [Metric.mem_ball] at hball ⊢; linarith
      have hw1 : w ≠ 1 := by simpa using hwZ.1 0
      rw [hfac w hball2 hw1] at hwZ
      exact mul_ne_zero (div_ne_zero (by norm_num) (sub_ne_zero.mpr hw1))
        (slitPlane_ne_zero (hu w hball2).2.2) hwZ.2
  have hS_comp : IsCompact S_box := by
    have hK_diff : IsCompact (K \ Metric.ball (1 : ℂ) ε₀) :=
      (isCompact_Icc.reProdIm isCompact_Icc).diff Metric.isOpen_ball
    have hcont : ContinuousOn orthorecursiveMellin (K \ Metric.ball (1 : ℂ) ε₀) :=
      fun w ⟨hwK, hnotball⟩ ↦
        (analyticAt_orthorecursiveMellin_of_re_lt_two (by linarith [hwK.1.2])
          (fun h1 ↦ hnotball (h1 ▸ Metric.mem_ball_self hε₀_pos))).continuousAt.continuousWithinAt
    have heq2 : S_box = {w ∈ K \ Metric.ball (1 : ℂ) ε₀ | orthorecursiveMellin w = 0} := by
      ext w; simp [S_box, and_left_comm, and_assoc]
    rw [heq2]; exact hK_diff.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hK_diff.isClosed isClosed_singleton) (fun _ h ↦ h.1)
  have hS_ne : S_box.Nonempty := by
    obtain ⟨ρ₀, ⟨hρ₀1, hρ₀32, hρ₀im, hρ₀dz⟩, _⟩ := existsUnique_zero_altDigammaSeries_strip
    have hρ₀Z : ρ₀ ∈ orthorecursiveZeroSet := mem_orthorecursiveZeroSet_iff_altDigammaSeries.mpr
      ⟨not_mem_natCast_of_im_ne_zero hρ₀im.ne', hρ₀dz⟩
    have hρ₀T : ρ₀.im ≤ T₀ := by
      by_contra! hgt
      exact slitPlane_ne_zero (hceil ρ₀ (by linarith) (by linarith)
        (by rw [abs_of_nonneg hρ₀im.le]; exact hgt.le)).2
        (mem_orthorecursiveZeroSet_iff.mp hρ₀Z).2
    rw [hS_eq]; exact ⟨ρ₀, hρ₀Z, ⟨hρ₀1.le, hρ₀32.le⟩, ⟨hρ₀im.le, hρ₀T⟩⟩
  obtain ⟨ρ, hρS, hρ_min⟩ := hS_comp.exists_isMinOn hS_ne Complex.continuous_re.continuousOn
  rw [hS_eq] at hρS hρ_min
  have hρ_le_all : ∀ w ∈ orthorecursiveZeroSet, ρ.re ≤ w.re := by
    intro w hwZ; by_cases hw32 : 3 / 2 < w.re
    · exact le_trans hρS.2.1.2 hw32.le
    · push Not at hw32
      have hw1 : 1 < w.re := by
        by_contra! hle; exact notMem_orthorecursiveZeroSet_of_re_le_one hle hwZ
      have hwT : |w.im| ≤ T₀ := by
        by_contra! hgt; exact slitPlane_ne_zero (hceil w (by linarith) (by linarith) hgt.le).2
          (mem_orthorecursiveZeroSet_iff.mp hwZ).2
      rw [abs_le] at hwT; rcases le_or_gt 0 w.im with him0 | him_neg
      · exact hρ_min ⟨hwZ, ⟨hw1.le, hw32⟩, ⟨him0, hwT.2⟩⟩
      · simpa using hρ_min ⟨conj_mem_orthorecursiveZeroSet_iff.mpr hwZ,
          ⟨by simpa using hw1.le, by simpa using hw32⟩,
          ⟨by simp [him_neg.le], by simp; linarith [hwT.1]⟩⟩
  have hρ_re_eq : ρ.re = orthorecursiveAlpha1 := by
    rw [orthorecursiveAlpha1_def]
    refine le_antisymm ?_ (csInf_le bddBelow_re_orthorecursiveZeroSet ⟨ρ, hρS.1, rfl⟩)
    refine le_csInf ⟨ρ.re, ⟨ρ, hρS.1, rfl⟩⟩ ?_
    rintro x ⟨w, hwZ, rfl⟩; exact hρ_le_all w hwZ
  have hρ_im_pos : 0 < ρ.im := by
    refine lt_of_le_of_ne hρS.2.2.1 fun him0 ↦ ?_
    obtain ⟨hnat, hdz⟩ := mem_orthorecursiveZeroSet_iff_altDigammaSeries.mp hρS.1
    exact altDigammaSeries_ne_zero_of_im_eq_zero (x := ρ.re)
      (fun n hn ↦ hnat n (Complex.ext (by simpa using congrArg Complex.re hn) (by simp [← him0])))
      (by convert hdz using 2; exact Complex.ext rfl him0)
  exact ⟨ρ, hρS.1, hρ_re_eq, hρ_im_pos⟩

/-- Strict lower bound `1 < α₁` from attainment and zero-freeness on `Re(z) ≤ 1`. -/
theorem one_lt_orthorecursiveAlpha1 : 1 < orthorecursiveAlpha1 := by
  obtain ⟨ρ, hρZ, hρ_re, _⟩ := exists_mem_orthorecursiveZeroSet_re_eq_alpha1
  refine lt_of_not_ge fun hle ↦ notMem_orthorecursiveZeroSet_of_re_le_one ?_ hρZ
  linarith

/-! ### 3. Canonical principal zero `orthorecursiveRho1` (`ρ₁`) -/

/-- Canonical principal upper-half-plane zero `ρ₁` of `D_∞(z)` and `g^*(z)` in
`{1 < Re(z) < 3 / 2, Im(z) > 0}`. -/
def orthorecursiveRho1 : ℂ :=
  Classical.choose existsUnique_zero_altDigammaSeries_strip.exists

/-- Definitional unfolding of `orthorecursiveRho1`. -/
theorem orthorecursiveRho1_def :
    orthorecursiveRho1 =
      Classical.choose existsUnique_zero_altDigammaSeries_strip.exists := (rfl)

private lemma orthorecursiveRho1_spec :
    1 < orthorecursiveRho1.re ∧ orthorecursiveRho1.re < 3 / 2 ∧
      0 < orthorecursiveRho1.im ∧ altDigammaSeries orthorecursiveRho1 = 0 := by
  rw [orthorecursiveRho1_def]
  exact Classical.choose_spec existsUnique_zero_altDigammaSeries_strip.exists

/-- Vanishing of `D_∞` at the canonical principal zero `orthorecursiveRho1`. -/
theorem orthorecursiveRho1_altDigammaSeries : altDigammaSeries orthorecursiveRho1 = 0 :=
  orthorecursiveRho1_spec.2.2.2

/-- Positivity of the imaginary part `Im(ρ₁) > 0` of the canonical principal zero. -/
theorem orthorecursiveRho1_im_pos : 0 < orthorecursiveRho1.im :=
  orthorecursiveRho1_spec.2.2.1

/-- Membership `ρ₁ ∈ orthorecursiveZeroSet` of the canonical principal zero. -/
theorem orthorecursiveRho1_mem_zeroSet : orthorecursiveRho1 ∈ orthorecursiveZeroSet :=
  mem_orthorecursiveZeroSet_iff_altDigammaSeries.mpr
    ⟨not_mem_natCast_of_im_ne_zero orthorecursiveRho1_im_pos.ne',
      orthorecursiveRho1_altDigammaSeries⟩

/-- Nonvanishing `ρ₁ ≠ 0` of the canonical principal zero. -/
theorem orthorecursiveRho1_ne_zero : orthorecursiveRho1 ≠ 0 := by
  simpa using not_mem_natCast_of_im_ne_zero orthorecursiveRho1_im_pos.ne' 0

/-- Identification `Re(ρ₁) = α₁` equating the real part of the canonical principal strip zero
with the minimal zero abscissa `orthorecursiveAlpha1`. -/
theorem orthorecursiveRho1_re_eq_alpha1 : orthorecursiveRho1.re = orthorecursiveAlpha1 := by
  obtain ⟨ρ', hρ'Z, hρ're, hρ'im⟩ := exists_mem_orthorecursiveZeroSet_re_eq_alpha1
  have h1 : 1 < ρ'.re := hρ're.symm ▸ one_lt_orthorecursiveAlpha1
  have h32 : ρ'.re < 3 / 2 := hρ're.symm ▸ orthorecursiveAlpha1_lt_three_halves
  have hdz : altDigammaSeries ρ' = 0 := (mem_orthorecursiveZeroSet_iff_altDigammaSeries.mp hρ'Z).2
  have heq : orthorecursiveRho1 = ρ' :=
    existsUnique_zero_altDigammaSeries_strip.unique orthorecursiveRho1_spec ⟨h1, h32, hρ'im, hdz⟩
  rw [heq, hρ're]

private lemma orthorecursiveRho1_rouche_bounds :
    (128 / 100 < orthorecursiveRho1.re ∧ orthorecursiveRho1.re < 143 / 100) ∧
      (98 / 100 < orthorecursiveRho1.im ∧ orthorecursiveRho1.im < 112 / 100) := by
  obtain ⟨ρ, _, hρZ, hre1, hre2, him1, him2⟩ := exists_zero_altDigammaSeries_roucheBall
  have heq : orthorecursiveRho1 = ρ :=
    existsUnique_zero_altDigammaSeries_strip.unique orthorecursiveRho1_spec
      ⟨by linarith, by linarith, by linarith,
        (mem_orthorecursiveZeroSet_iff_altDigammaSeries.mp hρZ).2⟩
  rw [heq]; exact ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩

/-- Quantitative Rouché real-part bounds `128 / 100 < Re(ρ₁) < 143 / 100`. -/
theorem orthorecursiveRho1_re_bounds :
    128 / 100 < orthorecursiveRho1.re ∧ orthorecursiveRho1.re < 143 / 100 :=
  orthorecursiveRho1_rouche_bounds.1

/-- Quantitative Rouché imaginary-part bounds `98 / 100 < Im(ρ₁) < 112 / 100`. -/
theorem orthorecursiveRho1_im_bounds :
    98 / 100 < orthorecursiveRho1.im ∧ orthorecursiveRho1.im < 112 / 100 :=
  orthorecursiveRho1_rouche_bounds.2

/-- Simplicity (multiplicity `1`) of `orthorecursiveRho1` as a zero of `g^*(z)`. -/
theorem orthorecursiveRho1_meromorphicOrderAt :
    meromorphicOrderAt orthorecursiveMellin orthorecursiveRho1 = (1 : ℤ) := by
  obtain ⟨ρ, h1, h32, him, hdz, hord, _⟩ := exists_unique_rho1_with_order
  have heq : orthorecursiveRho1 = ρ :=
    existsUnique_zero_altDigammaSeries_strip.unique orthorecursiveRho1_spec ⟨h1, h32, him, hdz⟩
  rwa [heq]

private lemma meromorphicOrderAt_altDigammaSeries_eq_one {z₀ : ℂ}
    (hnat : ∀ n : ℕ, z₀ ≠ (n : ℂ))
    (hord : meromorphicOrderAt orthorecursiveMellin z₀ = (1 : ℤ)) :
    meromorphicOrderAt altDigammaSeries z₀ = (1 : ℤ) := by
  have hm_eq : orthorecursiveMellin =ᶠ[𝓝[≠] z₀] (fun w : ℂ ↦ 2 * w) * altDigammaSeries := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [isOpen_forall_ne_natCast.mem_nhds hnat] with w hw
    exact orthorecursiveMellin_eq_two_mul_altDigammaSeries hw
  have h2w_an : AnalyticAt ℂ (fun w : ℂ ↦ 2 * w) z₀ := analyticAt_const.mul analyticAt_id
  have h2w_ne : (2 : ℂ) * z₀ ≠ 0 := mul_ne_zero two_ne_zero (by simpa using hnat 0)
  have h2w_ord : meromorphicOrderAt (fun w : ℂ ↦ 2 * w) z₀ = (0 : ℤ) := by
    rw [h2w_an.meromorphicOrderAt_eq, h2w_an.analyticOrderAt_eq_zero.mpr h2w_ne]; simp
  have had_an : AnalyticAt ℂ altDigammaSeries z₀ := analyticAt_altDigammaSeries hnat
  have hmul := meromorphicOrderAt_mul h2w_an.meromorphicAt had_an.meromorphicAt
  rw [← meromorphicOrderAt_congr hm_eq, hord, h2w_ord, WithTop.coe_zero, zero_add] at hmul
  exact hmul.symm

/-- Simplicity (multiplicity `1`) of `orthorecursiveRho1` as a zero of `D_∞(z)`. -/
theorem altDigammaSeries_orthorecursiveRho1_meromorphicOrderAt :
    meromorphicOrderAt altDigammaSeries orthorecursiveRho1 = (1 : ℤ) :=
  meromorphicOrderAt_altDigammaSeries_eq_one
    (not_mem_natCast_of_im_ne_zero orthorecursiveRho1_im_pos.ne')
    orthorecursiveRho1_meromorphicOrderAt

/-- Principal strip simple-zero uniqueness: `D_∞(z)` has a unique zero
`ρ₁` in `{1 < Re(z) < 3 / 2, Im(z) > 0}`, and this zero has multiplicity `1`. -/
theorem existsUnique_simple_zero_altDigammaSeries_strip :
    ∃! ρ : ℂ, 1 < ρ.re ∧ ρ.re < 3 / 2 ∧ 0 < ρ.im ∧ altDigammaSeries ρ = 0 ∧
      meromorphicOrderAt altDigammaSeries ρ = (1 : ℤ) := by
  refine ⟨orthorecursiveRho1,
    ⟨orthorecursiveRho1_spec.1, orthorecursiveRho1_spec.2.1, orthorecursiveRho1_im_pos,
      orthorecursiveRho1_altDigammaSeries,
      altDigammaSeries_orthorecursiveRho1_meromorphicOrderAt⟩, ?_⟩
  rintro ρ ⟨h1, h32, him, hdz, _⟩
  exact existsUnique_zero_altDigammaSeries_strip.unique ⟨h1, h32, him, hdz⟩
    orthorecursiveRho1_spec

private lemma conj_orthorecursiveRho1_spec :
    1 < (conj orthorecursiveRho1).re ∧ (conj orthorecursiveRho1).re < 3 / 2 ∧
      (conj orthorecursiveRho1).im < 0 ∧ altDigammaSeries (conj orthorecursiveRho1) = 0 :=
  ⟨by simpa using orthorecursiveRho1_spec.1, by simpa using orthorecursiveRho1_spec.2.1,
    by simpa using orthorecursiveRho1_im_pos,
    by rw [altDigammaSeries_conj, orthorecursiveRho1_altDigammaSeries, map_zero]⟩

/-- Conjugate lower-half strip uniqueness: `D_∞(z)` has a unique zero
`\overline{ρ₁}` in the conjugate open half-strip `{1 < Re(z) < 3 / 2, Im(z) < 0}`. -/
theorem existsUnique_zero_altDigammaSeries_lower_strip :
    ∃! ρ : ℂ, 1 < ρ.re ∧ ρ.re < 3 / 2 ∧ ρ.im < 0 ∧ altDigammaSeries ρ = 0 := by
  refine ⟨conj orthorecursiveRho1, conj_orthorecursiveRho1_spec, ?_⟩
  rintro ρ ⟨h1, h32, him, hdz⟩
  have hconj_eq : conj ρ = orthorecursiveRho1 :=
    existsUnique_zero_altDigammaSeries_strip.unique
      ⟨by simpa using h1, by simpa using h32, by simpa using him,
        by rw [altDigammaSeries_conj, hdz, map_zero]⟩
      orthorecursiveRho1_spec
  simpa using congrArg conj hconj_eq

private lemma meromorphicOrderAt_conj_eq_one {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfc : AnalyticAt ℂ f (conj z₀)) (hfz₀ : f z₀ = 0)
    (hconj : ∀ z : ℂ, f (conj z) = conj (f z)) (hord : meromorphicOrderAt f z₀ = (1 : ℤ)) :
    meromorphicOrderAt f (conj z₀) = (1 : ℤ) := by
  obtain ⟨g, hg_an, hg_ne, hev⟩ := (meromorphicOrderAt_eq_int_iff hf.meromorphicAt).mp hord
  have hev' : f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) * g z := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff_ball]
    rcases (Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hev)) with
      ⟨r, hr, hball⟩
    refine ⟨r, hr, fun z hz ↦ ?_⟩
    by_cases hzz₀ : z = z₀
    · subst hzz₀; simp [hfz₀]
    · simpa using hball z hz hzz₀
  have hderiv_g : HasDerivAt (fun z : ℂ ↦ (z - z₀) * g z) (g z₀) z₀ := by
    have h1 := ((hasDerivAt_id z₀).sub_const z₀).fun_mul hg_an.differentiableAt.hasDerivAt
    simpa using h1
  have hderiv0 : deriv f z₀ = g z₀ := (hderiv_g.congr_of_eventuallyEq hev').deriv
  have hderiv_ne : deriv f z₀ ≠ 0 := hderiv0 ▸ hg_ne
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (z₀ + (t : ℂ))) (deriv f z₀) 0 := by
    have h1 : HasDerivAt (fun x : ℂ ↦ f (z₀ + x)) (deriv f z₀) 0 := by
      have hfz : HasDerivAt f (deriv f z₀) (z₀ + 0) := by
        simpa using hf.differentiableAt.hasDerivAt
      have h0 : HasDerivAt (fun x : ℂ ↦ z₀ + x) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add z₀
      exact (hfz.comp 0 h0).congr_deriv (mul_one _)
    simpa using h1.comp_ofReal
  have hdc : HasDerivAt (fun t : ℝ ↦ f (conj z₀ + (t : ℂ))) (deriv f (conj z₀)) 0 := by
    have h1 : HasDerivAt (fun x : ℂ ↦ f (conj z₀ + x)) (deriv f (conj z₀)) 0 := by
      have hfc0 : HasDerivAt f (deriv f (conj z₀)) (conj z₀ + 0) := by
        simpa using hfc.differentiableAt.hasDerivAt
      have h0 : HasDerivAt (fun x : ℂ ↦ conj z₀ + x) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add (conj z₀)
      exact (hfc0.comp 0 h0).congr_deriv (mul_one _)
    simpa using h1.comp_ofReal
  have ht0 := Complex.continuous_conj.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope).mp hd0)
  have ht0' : Tendsto (slope (fun t : ℝ ↦ f (conj z₀ + (t : ℂ))) 0) (𝓝[≠] 0)
      (𝓝 (conj (deriv f z₀))) := by
    refine ht0.congr fun t ↦ ?_
    simp only [Function.comp_apply, slope_def_module, Complex.ofReal_zero, add_zero,
      sub_zero, Complex.real_smul, map_mul, Complex.conj_ofReal, map_sub, ← hconj, map_add]
  have hderiv_conj : deriv f (conj z₀) = conj (deriv f z₀) :=
    tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope).mp hdc) ht0'
  have hfc0 : f (conj z₀) = 0 := by rw [hconj, hfz₀, map_zero]
  have ha_ord : analyticOrderAt f (conj z₀) = 1 :=
    hfc.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hfc0
      (by rw [hderiv_conj]; simpa using hderiv_ne)
  rw [hfc.meromorphicOrderAt_eq, ha_ord]; simp

/-- Simplicity (multiplicity `1`) of `\overline{ρ₁}` as a zero of `g^*(z)`. -/
theorem conj_orthorecursiveRho1_meromorphicOrderAt :
    meromorphicOrderAt orthorecursiveMellin (conj orthorecursiveRho1) = (1 : ℤ) :=
  meromorphicOrderAt_conj_eq_one
    (analyticAt_orthorecursiveMellin_of_re_lt_two
      (by linarith [orthorecursiveRho1_spec.2.1])
      (fun h1 ↦ by
        have := congrArg Complex.im h1; simp at this; linarith [orthorecursiveRho1_im_pos]))
    (analyticAt_orthorecursiveMellin_of_re_lt_two
      (by linarith [conj_orthorecursiveRho1_spec.2.1])
      (fun h1 ↦ by
        have := congrArg Complex.im h1
        simp at this; linarith [orthorecursiveRho1_im_pos]))
    (mem_orthorecursiveZeroSet_iff.mp orthorecursiveRho1_mem_zeroSet).2
    orthorecursiveMellin_conj orthorecursiveRho1_meromorphicOrderAt

/-- Simplicity (multiplicity `1`) of `\overline{ρ₁}` as a zero of `D_∞(z)`. -/
theorem altDigammaSeries_conj_orthorecursiveRho1_meromorphicOrderAt :
    meromorphicOrderAt altDigammaSeries (conj orthorecursiveRho1) = (1 : ℤ) :=
  meromorphicOrderAt_altDigammaSeries_eq_one
    (not_mem_natCast_of_im_ne_zero conj_orthorecursiveRho1_spec.2.2.1.ne)
    conj_orthorecursiveRho1_meromorphicOrderAt

/-- Conjugate lower-half strip simple-zero uniqueness: `D_∞(z)` has a
unique zero `\overline{ρ₁}` in `{1 < Re(z) < 3 / 2, Im(z) < 0}`, and it has multiplicity `1`. -/
theorem existsUnique_simple_zero_altDigammaSeries_lower_strip :
    ∃! ρ : ℂ, 1 < ρ.re ∧ ρ.re < 3 / 2 ∧ ρ.im < 0 ∧ altDigammaSeries ρ = 0 ∧
      meromorphicOrderAt altDigammaSeries ρ = (1 : ℤ) := by
  refine ⟨conj orthorecursiveRho1,
    ⟨conj_orthorecursiveRho1_spec.1, conj_orthorecursiveRho1_spec.2.1,
      conj_orthorecursiveRho1_spec.2.2.1, conj_orthorecursiveRho1_spec.2.2.2,
      altDigammaSeries_conj_orthorecursiveRho1_meromorphicOrderAt⟩, ?_⟩
  rintro ρ ⟨h1, h32, him, hdz, _⟩
  exact existsUnique_zero_altDigammaSeries_lower_strip.unique ⟨h1, h32, him, hdz⟩
    conj_orthorecursiveRho1_spec

end Papers.arxiv_2505_09645

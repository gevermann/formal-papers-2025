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

public import Papers.arxiv_2505_09645.PrincipalZero

import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Contour.Curve.Rectangle

/-!
# Zero-Free Strip `3/2 ≤ Re(z) ≤ 5/2`, Second Zero `ρ₂`, and Spectral Gap `α₂ > α₁ + 1`

This module formalizes Section 3.7 of Benoit Cloitre's *On the
Orthorecursive Expansion of Unity* (`arXiv:2505.09645`) entirely within
`namespace Papers.arxiv_2505_09645` under standard Lean axioms:
1. Vertical wall estimate `Im D_∞(7 / 2 + iy) < 0` for `y > 0`, principal-branch log shift
   identities along `Re(z) = 7 / 2`, and high-ordinate ceiling bound on `0 ≤ Re(z) ≤ 7 / 2`.
2. Zero-freeness of `D_∞(z)` on `{3 / 2 ≤ Re(z) ≤ 5 / 2, Im(z) > 0}` via the rectangle argument
   principle around the simple pole `z = 2`.
3. Existence, uniqueness, and multiplicity `1` of the second upper-half-plane zero `ρ₂` of
   `D_∞(z)` in `{5 / 2 < Re(z) < 7 / 2, Im(z) > 0}` around the simple pole `z = 3`, together with
   the canonical choice `orthorecursiveRho2` and its API.
4. Spectral gap `Re(ρ) > α₁ + 1` for every upper-half-plane zero `ρ` with `Re(ρ) ≠ α₁`, and
   real-part minimality of `ρ₂` among all such zeros.

## Main declarations

- `Papers.arxiv_2505_09645.altDigammaSeries_seven_halves_add_mul_I_im_neg`,
  `Papers.arxiv_2505_09645.log_seven_halves_add_mul_I_neg`,
  `Papers.arxiv_2505_09645.log_seven_halves_sub_mul_I_neg`,
  `Papers.arxiv_2505_09645.exists_ceiling_bound_seven_halves`: wall and ceiling estimates up to
  `Re(z) = 7 / 2`.
- `Papers.arxiv_2505_09645.altDigammaSeries_ne_zero_strip_three_halves_five_halves`: zero-free
  strip `{3 / 2 ≤ Re(z) ≤ 5 / 2, Im(z) > 0}`.
- `Papers.arxiv_2505_09645.existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves`:
  unique upper-half-plane zero in `{5 / 2 < Re(z) < 7 / 2, Im(z) > 0}`.
- `Papers.arxiv_2505_09645.orthorecursiveRho2`,
  `Papers.arxiv_2505_09645.orthorecursiveRho2_def`,
  `Papers.arxiv_2505_09645.orthorecursiveRho2_altDigammaSeries`,
  `Papers.arxiv_2505_09645.orthorecursiveRho2_im_pos`,
  `Papers.arxiv_2505_09645.orthorecursiveRho2_mem_zeroSet`,
  `Papers.arxiv_2505_09645.orthorecursiveRho2_ne_zero`,
  `Papers.arxiv_2505_09645.orthorecursiveRho2_re_bounds`,
  `Papers.arxiv_2505_09645.orthorecursiveRho2_meromorphicOrderAt`: canonical second zero `ρ₂`
  and API.
- `Papers.arxiv_2505_09645.orthorecursiveAlpha1_add_one_lt_re_of_ne`,
  `Papers.arxiv_2505_09645.exists_second_zero_gt_alpha1_add_one`: spectral gap `α₂ > α₁ + 1`.

## Source correspondence

- Section 3.7: all public declarations in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Real Set Topology intervalIntegral
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2505_09645

/-! ### 1. Wall `Re(z) = 7 / 2`, logarithmic branch shifts, and ceiling bound on `[0, 7 / 2]` -/

private lemma alternating_sum_even_nonneg {a : ℕ → ℝ} (ha : Antitone a) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    linarith [ha (by omega : 2 * m ≤ 2 * m + 1)]

private lemma alternating_sum_ge_sub_two {a : ℕ → ℝ} (ha : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    (M : ℕ) :
    a 0 - a 1 ≤ ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * a k := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
  have hshift : (∑ j ∈ Finset.range M, (-1 : ℝ) ^ (j + 1 + 1) * a (j + 1 + 1)) =
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a (j + 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, pow_succ]; ring
  rw [hshift]
  have ha2 : Antitone (fun j ↦ a (j + 2)) := fun _ _ hij ↦ ha (Nat.add_le_add_right hij 2)
  have htail_nonneg : 0 ≤ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a (j + 2) := by
    rcases Nat.mod_two_eq_zero_or_one M with hmod | hmod
    · rw [show M = 2 * (M / 2) by omega]; exact alternating_sum_even_nonneg ha2 (M / 2)
    · rw [show M = 2 * (M / 2) + 1 by omega, Finset.sum_range_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]
      linarith [alternating_sum_even_nonneg ha2 (M / 2), ha0 (2 * (M / 2) + 2)]
  linarith

/-- Along `z = 7 / 2 + iy` with `y > 0`, `Im D_∞(7 / 2 + iy) < 0`. -/
theorem altDigammaSeries_seven_halves_add_mul_I_im_neg {y : ℝ} (hy : 0 < y) :
    (altDigammaSeries ((7 / 2 : ℂ) + (y : ℂ) * Complex.I)).im < 0 := by
  let z : ℂ := (7 / 2 : ℂ) + (y : ℂ) * I
  have hz_re : z.re = 7 / 2 := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hnat : ∀ n : ℕ, z ≠ (n : ℂ) :=
    not_mem_natCast_of_im_ne_zero (by simp [hz_im, hy.ne'])
  have hne : -y ≠ 0 := by linarith
  have ht := ((tendsto_sum_im_altDigammaSeries hnat).div_const (-y)).comp
    (tendsto_add_atTop_nat 10)
  let a : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 9 / 2) ^ 2 + y ^ 2)
  have ha_anti : Antitone a := fun i j hij ↦ by
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have ha_lt : a 1 < a 0 := by
    dsimp [a]; push_cast; refine one_div_lt_one_div_of_lt (by positivity) ?_; nlinarith
  have hlim : a 0 - a 1 ≤ (altDigammaSeries z).im / (-y) := by
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun M ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hz_im, mul_div_cancel_left₀ _ hne, show M + 10 = 8 + (M + 2) by omega,
      Finset.sum_range_add]
    have hhead : (∑ j ∈ Finset.range 8,
        (-1 : ℝ) ^ j / ((z.re - (j : ℝ)) ^ 2 + y ^ 2)) = 0 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hz_re]
      norm_num; ring
    have htail : (∑ k ∈ Finset.range (M + 2),
        (-1 : ℝ) ^ (8 + k) / ((z.re - ((8 + k : ℕ) : ℝ)) ^ 2 + y ^ 2)) =
        ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * a k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : (-1 : ℝ) ^ (8 + k) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
      have hden : (z.re - ((8 + k : ℕ) : ℝ)) ^ 2 + y ^ 2 = ((k : ℝ) + 9 / 2) ^ 2 + y ^ 2 := by
        rw [hz_re]; push_cast; ring
      simp only [a]; rw [hpow, hden]; ring
    rw [hhead, zero_add, htail]
    exact alternating_sum_ge_sub_two ha_anti (fun _ ↦ by dsimp [a]; positivity) M
  rw [show (altDigammaSeries z).im = (-y) * ((altDigammaSeries z).im / (-y)) by
    exact (mul_div_cancel₀ _ hne).symm]
  exact mul_neg_of_neg_of_pos (by linarith) (lt_of_lt_of_le (sub_pos.mpr ha_lt) hlim)

private lemma log_mul_of_im_pos_neg {z w : ℂ} (hz : 0 < z.im) (hw : w.im < 0) :
    Complex.log z + Complex.log w = Complex.log (z * w) := by
  have h1 := log_im_mem_Ioo_of_im_pos hz
  have h2 := log_im_mem_Ioo_of_im_neg hw
  exact log_add_log_eq_log_mul (fun h ↦ by simp [h] at hz) (fun h ↦ by simp [h] at hw)
    (by simp only [add_im]; linarith [h1.1, h2.1])
    (by simp only [add_im]; linarith [h1.2, h2.2])

private lemma altDigammaSeries_conj_im_pos {x y : ℝ} (hy : y < 0)
    (hpos : ∀ t : ℝ, 0 < t → (altDigammaSeries ((x : ℂ) + (t : ℂ) * I)).im < 0) :
    0 < (altDigammaSeries ((x : ℂ) + (y : ℂ) * I)).im := by
  rw [show (x : ℂ) + (y : ℂ) * I = conj ((x : ℂ) + ((-y : ℝ) : ℂ) * I) from
    Complex.ext (by simp) (by simp), altDigammaSeries_conj, conj_im]
  linarith [hpos (-y) (by linarith)]

private lemma log_neg_wall_add_mul_I {x y : ℝ} (hy : 0 < y)
    (him : (altDigammaSeries ((x : ℂ) + (y : ℂ) * I)).im < 0) :
    Complex.log (2 * ((x : ℂ) + (y : ℂ) * I)) +
      Complex.log (-altDigammaSeries ((x : ℂ) + (y : ℂ) * I)) =
      (Real.pi : ℂ) * I + Complex.log (orthorecursiveMellin ((x : ℂ) + (y : ℂ) * I)) := by
  have h1 := log_mul_of_im_pos_neg (z := 2 * ((x : ℂ) + (y : ℂ) * I))
    (w := altDigammaSeries ((x : ℂ) + (y : ℂ) * I)) (by simp [hy]) him
  rw [← orthorecursiveMellin_eq_two_mul_altDigammaSeries
    (not_mem_natCast_of_im_ne_zero (by simp [hy.ne']))] at h1
  rw [log_neg_of_im_neg him]; linear_combination h1

private lemma log_neg_wall_sub_mul_I {x y : ℝ} (hy : 0 < y)
    (hpos : ∀ t : ℝ, 0 < t → (altDigammaSeries ((x : ℂ) + (t : ℂ) * I)).im < 0) :
    Complex.log (2 * ((x : ℂ) + ((-y : ℝ) : ℂ) * I)) +
      Complex.log (-altDigammaSeries ((x : ℂ) + ((-y : ℝ) : ℂ) * I)) =
      -(Real.pi : ℂ) * I +
        Complex.log (orthorecursiveMellin ((x : ℂ) + ((-y : ℝ) : ℂ) * I)) := by
  have hpos_b := altDigammaSeries_conj_im_pos (x := x) (by linarith : -y < 0) hpos
  have hneg_log := log_neg_of_im_neg (w := -altDigammaSeries ((x : ℂ) + ((-y : ℝ) : ℂ) * I))
    (by rw [neg_im]; linarith)
  rw [neg_neg] at hneg_log
  have hprod_b := log_mul_of_im_pos_neg (z := altDigammaSeries ((x : ℂ) + ((-y : ℝ) : ℂ) * I))
    hpos_b (w := 2 * ((x : ℂ) + ((-y : ℝ) : ℂ) * I)) (by simp; linarith)
  rw [mul_comm _ (2 * _), ← orthorecursiveMellin_eq_two_mul_altDigammaSeries
    (not_mem_natCast_of_im_ne_zero (by simp [hy.ne']))] at hprod_b
  linear_combination hprod_b - hneg_log

/-- Principal log shift `log (2(7/2 + iy)) + log (-D_∞(7/2 + iy)) = πi + log (g^*(7/2 + iy))`. -/
theorem log_seven_halves_add_mul_I_neg {y : ℝ} (hy : 0 < y) :
    Complex.log (2 * (7 / 2 + (y : ℂ) * I)) +
      Complex.log (-altDigammaSeries (7 / 2 + (y : ℂ) * I)) =
      (Real.pi : ℂ) * I + Complex.log (orthorecursiveMellin (7 / 2 + (y : ℂ) * I)) := by
  simpa [show ((7 / 2 : ℝ) : ℂ) = 7 / 2 by norm_num] using
    log_neg_wall_add_mul_I (x := 7 / 2) hy (by
      simpa [show ((7 / 2 : ℝ) : ℂ) = 7 / 2 by norm_num] using
        altDigammaSeries_seven_halves_add_mul_I_im_neg hy)

/-- Principal log shift `log (2(7/2 - iy)) + log (-D_∞(7/2 - iy)) = -πi + log (g^*(7/2 - iy))`. -/
theorem log_seven_halves_sub_mul_I_neg {y : ℝ} (hy : 0 < y) :
    Complex.log (2 * (7 / 2 + ((-y : ℝ) : ℂ) * I)) +
      Complex.log (-altDigammaSeries (7 / 2 + ((-y : ℝ) : ℂ) * I)) =
      -(Real.pi : ℂ) * I + Complex.log (orthorecursiveMellin (7 / 2 + ((-y : ℝ) : ℂ) * I)) := by
  simpa [show ((7 / 2 : ℝ) : ℂ) = 7 / 2 by norm_num] using
    log_neg_wall_sub_mul_I (x := 7 / 2) hy fun t ht ↦ by
      simpa [show ((7 / 2 : ℝ) : ℂ) = 7 / 2 by norm_num] using
        altDigammaSeries_seven_halves_add_mul_I_im_neg ht

/-- High-ordinate ceiling estimate on the strip `0 ≤ Re(z) ≤ 7 / 2`: there exists `T₀ ≥ 4` such
that `‖g^*(z) - 1‖ < 1 / 2` and `g^*(z) ∈ Complex.slitPlane` whenever `|Im(z)| ≥ T₀`. -/
theorem exists_ceiling_bound_seven_halves :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 7 / 2 → T₀ ≤ |z.im| →
      ‖orthorecursiveMellin z - 1‖ < 1 / 2 ∧ orthorecursiveMellin z ∈ Complex.slitPlane := by
  obtain ⟨C, hC⟩ := (altDigammaSeries_asymp_isBigO 0 (7 / 2)).bound
  rw [eventually_inf_principal, Filter.eventually_iff_exists_mem] at hC
  obtain ⟨S, hS_coc, hS⟩ := hC
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp hS_coc
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
  let C' : ℝ := max C 1
  let T₀ : ℝ := max 4 (max (|R₀| + 2) (8 * C' + 4))
  have hT₀4 : 4 ≤ T₀ := le_max_left _ _
  refine ⟨T₀, hT₀4, fun z hz0 hz7 hy ↦ ?_⟩
  have hnorm_ge : T₀ ≤ ‖z‖ := hy.trans (Complex.abs_im_le_norm z)
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hnorm_ge
  have hz_not_K : z ∉ K := fun hzK ↦ by
    have hb := Metric.mem_closedBall.mp (hR₀ hzK); rw [dist_zero_right] at hb
    linarith [le_abs_self R₀, (le_max_left (|R₀| + 2) (8 * C' + 4)).trans (le_max_right 4 _)]
  have hbound := hS z (hK_sub hz_not_K) ⟨hz0, hz7⟩
  have hnat := not_mem_natCast_of_im_ne_zero fun h0 ↦ by rw [h0, abs_zero] at hy; linarith
  have hrpow : ‖z‖ ^ (-3 : ℝ) = 1 / ‖z‖ ^ 3 := by
    rw [Real.rpow_neg (norm_nonneg z), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), hrpow] at hbound
  have hrem_le : ‖altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))‖ ≤ C' / ‖z‖ ^ 3 := by
    calc ‖altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))‖
        ≤ C * (1 / ‖z‖ ^ 3) := hbound
      _ ≤ C' * (1 / ‖z‖ ^ 3) := by gcongr; exact le_max_left _ _
      _ = C' / ‖z‖ ^ 3 := by ring
  have heq : orthorecursiveMellin z - 1 =
      2 * z * (altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))) - 1 / (2 * z) := by
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
    field_simp [show z ≠ 0 by simpa using hnat 0]; ring
  have h1 :
      ‖2 * z * (altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2)))‖ ≤ 2 * C' / ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖z‖ * ‖altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))‖
        ≤ 2 * ‖z‖ * (C' / ‖z‖ ^ 3) := by gcongr
      _ = 2 * C' / ‖z‖ ^ 2 := by field_simp [hnorm_pos.ne']
  have h2 : ‖1 / (2 * z)‖ = 1 / (2 * ‖z‖) := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, one_div]
  have hC'_pos : 1 ≤ C' := le_max_right _ _
  have h8 : 8 * C' + 4 ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hq1 : 2 * C' / ‖z‖ ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_pos_of_pos hnorm_pos]
  have hq2 : 1 / (2 * ‖z‖) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hnorm_lt : ‖orthorecursiveMellin z - 1‖ < 1 / 2 := by
    rw [heq]; exact (norm_sub_le _ _).trans_lt (by linarith)
  have habs := (Complex.abs_re_le_norm (orthorecursiveMellin z - 1)).trans_lt hnorm_lt
  simp only [sub_re, one_re, abs_lt] at habs
  exact ⟨hnorm_lt, Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))⟩

/-! ### 2. Unified rectangle argument principle on `[p + 1/2, p + 3/2] × [-T, T]` -/

private lemma altDigammaSeries_shift_sum {w : ℂ} (hw : ∀ n : ℕ, w ≠ (n : ℂ)) (m : ℕ) :
    altDigammaSeries w =
      (∑ j ∈ Finset.range m, (-1 : ℂ) ^ j / (w - (j : ℂ))) +
        (-1 : ℂ) ^ m * altDigammaSeries (w - (m : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : ∀ k : ℕ, w - (m : ℂ) ≠ (k : ℂ) := fun k hk ↦
      hw (m + k) (by push_cast; linear_combination hk)
    have hs := altDigammaSeries_sub_one hm
    rw [show w - (m : ℂ) - 1 = w - ((m + 1 : ℕ) : ℂ) by push_cast; ring] at hs
    have hstep : altDigammaSeries (w - (m : ℂ)) =
        1 / (w - (m : ℂ)) - altDigammaSeries (w - ((m + 1 : ℕ) : ℂ)) := by
      linear_combination hs
    rw [ih, hstep, Finset.sum_range_succ, pow_succ]
    ring

private lemma half_nat_ne_nat (p k : ℕ) : (p : ℝ) + 1 / 2 ≠ (k : ℝ) := fun h ↦ by
  have hcast : ((2 * p + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  exact absurd (Nat.cast_injective hcast) (by omega)

private lemma rect_pole_count (p : ℕ) {T : ℝ} (hT : 4 ≤ T)
    (hceil : ∀ w : ℂ, (p : ℝ) + 1 / 2 ≤ w.re → w.re ≤ (p : ℝ) + 3 / 2 → T ≤ |w.im| →
      orthorecursiveMellin w ∈ slitPlane)
    (ha_im : ∀ y : ℝ, 0 < y →
      (altDigammaSeries (((p : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I)).im < 0)
    (hb_im : ∀ y : ℝ, 0 < y →
      (altDigammaSeries (((p : ℝ) + 3 / 2 : ℝ) + (y : ℂ) * I)).im < 0) :
    let a : ℝ := (p : ℝ) + 1 / 2
    let b : ℝ := (p : ℝ) + 3 / 2
    let z_bl : ℂ := (a : ℂ) - (T : ℂ) * I
    let z_tr : ℂ := (b : ℂ) + (T : ℂ) * I
    ∃ (S : Finset ℂ) (ord : ℂ → ℕ),
      (∀ s ∈ S, s ∈ Ioo a b ×ℂ Ioo (-T) T ∧ s ≠ (p : ℂ) + 1 ∧ 1 ≤ ord s ∧
        orthorecursiveMellin s = 0 ∧
        meromorphicOrderAt orthorecursiveMellin s = (ord s : WithTop ℤ)) ∧
      (∀ w ∈ Complex.Rectangle z_bl z_tr, w ≠ (p : ℂ) + 1 →
        orthorecursiveMellin w = 0 → w ∈ S) ∧
      (∑ s ∈ S, ord s) = if Even p then 2 else 0 := by
  classical
  let a : ℝ := (p : ℝ) + 1 / 2
  let b : ℝ := (p : ℝ) + 3 / 2
  let z₀ : ℂ := (p : ℂ) + 1
  let z_bl : ℂ := (a : ℂ) - (T : ℂ) * I
  let z_tr : ℂ := (b : ℂ) + (T : ℂ) * I
  have hre_le : z_bl.re ≤ z_tr.re := by simp [z_bl, z_tr, a, b]; linarith
  have him_le : z_bl.im ≤ z_tr.im := by simp [z_bl, z_tr]; linarith
  let P := Complex.rectPolygon z_bl z_tr
  have hP0 : P 0 = (a : ℂ) + ((-T : ℝ) : ℂ) * I :=
    Complex.ext (by simp [P, z_bl]) (by simp [P, z_bl])
  have hP1 : P 1 = (b : ℂ) + ((-T : ℝ) : ℂ) * I :=
    Complex.ext (by simp [P, z_tr]) (by simp [P, z_bl])
  have hP2 : P 2 = (b : ℂ) + (T : ℂ) * I :=
    Complex.ext (by simp [P, z_tr]) (by simp [P, z_tr])
  have hP3 : P 3 = (a : ℂ) + (T : ℂ) * I :=
    Complex.ext (by simp [P, z_bl]) (by simp [P, z_tr])
  have hfr0 : finRotate 4 0 = 1 := rfl
  have hfr1 : finRotate 4 1 = 2 := rfl
  have hfr2 : finRotate 4 2 = 3 := rfl
  have hfr3 : finRotate 4 3 = 0 := rfl
  let U : Set ℂ := {w : ℂ | (p : ℝ) < w.re ∧ w.re < (p : ℝ) + 2 ∧
    -(T + 1) < w.im ∧ w.im < T + 1}
  let K_big : Set ℂ := Complex.Rectangle
    (((p : ℝ) + 1 / 4 : ℝ) - (T + 1 / 2 : ℝ) * I)
    (((p : ℝ) + 7 / 4 : ℝ) + (T + 1 / 2 : ℝ) * I)
  let U_in : Set ℂ := {w : ℂ | (p : ℝ) + 1 / 4 < w.re ∧ w.re < (p : ℝ) + 7 / 4 ∧
    -(T + 1 / 2) < w.im ∧ w.im < T + 1 / 2}
  have hRK : Complex.Rectangle z_bl z_tr ⊆ K_big := fun w hw ↦ by
    rw [mem_rect_iff_re_im hre_le him_le] at hw
    rw [mem_rect_iff_re_im (by simp; linarith) (by simp; linarith)]
    simp only [z_bl, z_tr, a, b, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub] at hw ⊢
    exact ⟨by linarith [hw.1], by linarith [hw.2.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
  have hRU_in : Complex.Rectangle z_bl z_tr ⊆ U_in := fun w hw ↦ by
    rw [mem_rect_iff_re_im hre_le him_le] at hw
    simp only [z_bl, z_tr, a, b, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
  have hU_in_K : U_in ⊆ K_big := fun w hw ↦ by
    rw [mem_rect_iff_re_im (by simp; linarith) (by simp; linarith)]
    simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
    exact ⟨by linarith [hw.1], by linarith [hw.2.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
  have hKU : K_big ⊆ U := fun w hw ↦ by
    rw [mem_rect_iff_re_im (by simp; linarith) (by simp; linarith)] at hw
    simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
  have ha_nat : ∀ n : ℕ, a ≠ (n : ℝ) := fun n ↦ half_nat_ne_nat p n
  have hb_nat : ∀ n : ℕ, b ≠ (n : ℝ) := fun n hn ↦
    half_nat_ne_nat (p + 1) n (by push_cast [b] at hn ⊢; linarith)
  have ha_sign : 0 < (-1 : ℝ) ^ p * (altDigammaSeries (a : ℂ)).re :=
    (altDigammaSeries_real_sign_Ioo p (x := a) ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩).1
  have hb_sign : 0 < (-1 : ℝ) ^ (p + 1) * (altDigammaSeries (b : ℂ)).re :=
    (altDigammaSeries_real_sign_Ioo (p + 1) (x := b)
      ⟨by push_cast [b]; linarith, by push_cast [b]; linarith⟩).1
  have ha_ne0 : (altDigammaSeries (a : ℂ)).re ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at ha_sign; exact lt_irrefl 0 ha_sign
  have hb_ne0 : (altDigammaSeries (b : ℂ)).re ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hb_sign; exact lt_irrefl 0 hb_sign
  have hfr_ne : ∀ w ∈ frontier (Complex.Rectangle z_bl z_tr),
      w ≠ z₀ ∧ orthorecursiveMellin w ≠ 0 := by
    intro w hw
    rw [← Complex.boundary_rectPolygon] at hw
    obtain ⟨i, t, ht, rfl⟩ := (mem_polygon_boundary_iff P w).mp hw
    match i with
    | 0 =>
      rw [hfr0, hP0, hP1]
      have hceil_w := hceil
        (orthorecursiveSegPath ((a : ℂ) + ((-T : ℝ) : ℂ) * I) ((b : ℂ) + ((-T : ℝ) : ℂ) * I) t)
        (by rw [orthorecursiveSegPath_re]; simp only [a, b, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; nlinarith [ht.1, ht.2])
        (by rw [orthorecursiveSegPath_re]; simp only [a, b, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; nlinarith [ht.1, ht.2])
        (by rw [orthorecursiveSegPath_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im,
            mul_one, I_re, mul_zero, add_zero, zero_add]
            rw [show (1 - t) * -T + t * -T = -T by ring, abs_neg, abs_of_pos (by linarith)])
      exact ⟨fun h ↦ by
        have := congrArg Complex.im h; rw [orthorecursiveSegPath_im] at this
        simp only [z₀, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, natCast_im, one_im] at this
        linarith, slitPlane_ne_zero hceil_w⟩
    | 1 =>
      rw [hfr1, hP1, hP2]
      let y : ℝ := (2 * t - 1) * T
      have hseg : orthorecursiveSegPath ((b : ℂ) + ((-T : ℝ) : ℂ) * I) ((b : ℂ) + (T : ℂ) * I) t =
          (b : ℂ) + (y : ℂ) * I :=
        Complex.ext (by simp [orthorecursiveSegPath_re]; ring)
          (by simp [orthorecursiveSegPath_im, y]; ring)
      have hnat : ∀ n : ℕ, ((b : ℂ) + (y : ℂ) * I) ≠ (n : ℂ) := fun n hn ↦
        hb_nat n (by simpa using congrArg Complex.re hn)
      rw [hseg, orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
      exact ⟨fun h ↦ by
        have := congrArg Complex.re h
        simp only [z₀, b, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, natCast_re, one_re] at this
        linarith,
        mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
          (altDigammaSeries_wall_ne_zero hb_ne0 hb_im)⟩
    | 2 =>
      rw [hfr2, hP2, hP3]
      have hceil_w := hceil
        (orthorecursiveSegPath ((b : ℂ) + (T : ℂ) * I) ((a : ℂ) + (T : ℂ) * I) t)
        (by rw [orthorecursiveSegPath_re]; simp only [a, b, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; nlinarith [ht.1, ht.2])
        (by rw [orthorecursiveSegPath_re]; simp only [a, b, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; nlinarith [ht.1, ht.2])
        (by rw [orthorecursiveSegPath_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im,
            mul_one, I_re, mul_zero, add_zero, zero_add]
            rw [show (1 - t) * T + t * T = T by ring, abs_of_pos (by linarith)])
      exact ⟨fun h ↦ by
        have := congrArg Complex.im h; rw [orthorecursiveSegPath_im] at this
        simp only [z₀, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, natCast_im, one_im] at this
        linarith, slitPlane_ne_zero hceil_w⟩
    | 3 =>
      rw [hfr3, hP3, hP0]
      let y : ℝ := (1 - 2 * t) * T
      have hseg : orthorecursiveSegPath ((a : ℂ) + (T : ℂ) * I) ((a : ℂ) + ((-T : ℝ) : ℂ) * I) t =
          (a : ℂ) + (y : ℂ) * I :=
        Complex.ext (by simp [orthorecursiveSegPath_re]; ring)
          (by simp [orthorecursiveSegPath_im, y]; ring)
      have hnat : ∀ n : ℕ, ((a : ℂ) + (y : ℂ) * I) ≠ (n : ℂ) := fun n hn ↦
        ha_nat n (by simpa using congrArg Complex.re hn)
      rw [hseg, orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
      exact ⟨fun h ↦ by
        have := congrArg Complex.re h
        simp only [z₀, a, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, natCast_re, one_re] at this
        linarith,
        mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
          (altDigammaSeries_wall_ne_zero ha_ne0 ha_im)⟩
  let g_p : ℂ → ℂ := fun w ↦
    2 * w * ((w - z₀) * (∑ j ∈ Finset.range (p + 1), (-1 : ℂ) ^ j / (w - (j : ℂ)) +
      (-1 : ℂ) ^ (p + 2) * altDigammaSeries (w - ((p + 2 : ℕ) : ℂ))) + (-1 : ℂ) ^ (p + 1))
  have hg_an : AnalyticOnNhd ℂ g_p U := by
    intro w hw
    have hw_sum : AnalyticAt ℂ
        (fun x : ℂ ↦ ∑ j ∈ Finset.range (p + 1), (-1 : ℂ) ^ j / (x - (j : ℂ))) w := by
      refine Finset.analyticAt_fun_sum (Finset.range (p + 1)) fun j hj ↦ ?_
      refine analyticAt_const.div (analyticAt_id.sub analyticAt_const) fun h ↦ ?_
      have hj_le : (j : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hre := congrArg Complex.re h; simp at hre; linarith [hw.1]
    have had : AnalyticAt ℂ (fun x : ℂ ↦ altDigammaSeries (x - ((p + 2 : ℕ) : ℂ))) w := by
      refine (analyticAt_altDigammaSeries fun k hk ↦ ?_).comp (by fun_prop)
      have hre := congrArg Complex.re hk
      simp only [sub_re, natCast_re, Nat.cast_add, Nat.cast_ofNat, add_re, re_ofNat] at hre
      linarith [hw.2.1, Nat.cast_nonneg (α := ℝ) k]
    exact (analyticAt_const.mul analyticAt_id).mul
      (((analyticAt_id.sub analyticAt_const).mul
        (hw_sum.add (analyticAt_const.mul had))).add analyticAt_const)
  have hU_nat (w : ℂ) (hw : w ∈ U) (hwz : w ≠ z₀) (k : ℕ) : w ≠ (k : ℂ) := fun hk ↦ by
    have hre := congrArg Complex.re hk; simp only [natCast_re] at hre
    have hk_gt : p < k := by exact_mod_cast (hre ▸ hw.1 : (p : ℝ) < k)
    have hk_lt : k < p + 2 := by exact_mod_cast (hre ▸ hw.2.1 : (k : ℝ) < (p : ℝ) + 2)
    exact hwz (by rw [hk, show k = p + 1 by omega]; push_cast [z₀]; rfl)
  have hg_eq : ∀ w ∈ U, w ≠ z₀ → g_p w = (w - z₀) * orthorecursiveMellin w := by
    intro w hw hwz
    have hnat := hU_nat w hw hwz
    have hshift := altDigammaSeries_shift_sum hnat (p + 2)
    rw [Finset.sum_range_succ, show ((p + 1 : ℕ) : ℂ) = z₀ by push_cast [z₀]; rfl] at hshift
    have hwz' : w - z₀ ≠ 0 := sub_ne_zero.mpr hwz
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat, hshift]
    dsimp only [g_p]; field_simp [hwz']; ring
  have hgz₀ : g_p z₀ ≠ 0 := by
    have hval : g_p z₀ = 2 * z₀ * (-1 : ℂ) ^ (p + 1) := by dsimp [g_p]; simp
    rw [hval]
    have hz₀_ne : z₀ ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [z₀] at this
      linarith [Nat.cast_nonneg (α := ℝ) p]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hz₀_ne) (pow_ne_zero _ (by norm_num))
  have hz₀U : z₀ ∈ U := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z₀] <;> linarith
  have hZ_fin : {w ∈ K_big | g_p w = 0}.Finite :=
    hg_an.finite_setOf_mem_and_eq_zero_of_isCompact (convex_box_Ioo _ _ _ _).isPreconnected
      hz₀U hgz₀ (isCompact_uIcc.reProdIm isCompact_uIcc) hKU
  let S₀ : Finset ℂ := hZ_fin.toFinset
  have hz₀_not_S₀ : z₀ ∉ S₀ := fun h ↦ hgz₀ (hZ_fin.mem_toFinset.mp h).2
  have han_U_nez₀ : ∀ w ∈ U, w ≠ z₀ → AnalyticAt ℂ orthorecursiveMellin w := by
    intro w hw hwz
    refine analyticAt_orthorecursiveMellin fun n hwn ↦ ?_
    exact hU_nat w hw hwz (n + 1) (by push_cast; linear_combination hwn)
  have hord_ex (s : ℂ) (hs : s ∈ S₀) :
      ∃ n : ℕ, 1 ≤ n ∧ meromorphicOrderAt orthorecursiveMellin s = (n : WithTop ℤ) := by
    have hs_mem := hZ_fin.mem_toFinset.mp hs
    have hsz₀ : s ≠ z₀ := fun h ↦ hz₀_not_S₀ (h ▸ hs)
    exact meromorphicOrderAt_pos_of_removable_mul (isOpen_box_Ioo _ _ _ _)
      (convex_box_Ioo _ _ _ _).isPreconnected hg_an (hKU hs_mem.1) hsz₀ hs_mem.2
      hz₀U hgz₀ hg_eq (han_U_nez₀ s (hKU hs_mem.1) hsz₀)
  choose ord hord_pos hord_eq using hord_ex
  let S : Finset ℂ := insert z₀ S₀
  let ordS : ℂ → ℤ := fun s ↦ if hs : s ∈ S₀ then (ord s hs : ℤ) else -1
  have hS_fr : ∀ s ∈ S, s ∉ frontier (Complex.Rectangle z_bl z_tr) := by
    intro s hs hfr
    rcases Finset.mem_insert.mp hs with rfl | hs₀
    · exact (hfr_ne z₀ hfr).1 rfl
    · have hgs0 := (hZ_fin.mem_toFinset.mp hs₀).2
      rw [hg_eq s (hKU (hZ_fin.mem_toFinset.mp hs₀).1) (hfr_ne s hfr).1, mul_eq_zero] at hgs0
      exact (hfr_ne s hfr).2 (hgs0.resolve_left (sub_ne_zero.mpr (hfr_ne s hfr).1))
  have harg := TauCeti.Contour.argumentPrinciple_rectBoundary (f := orthorecursiveMellin)
    (S := S) (U := U_in) (z := z_bl) (w := z_tr) (ord := ordS) hre_le him_le
    (isOpen_box_Ioo _ _ _ _) hRU_in
    (fun w hwU hwS ↦ by
      have hwz : w ≠ z₀ := fun h ↦ hwS (Finset.mem_insert.mpr (Or.inl h))
      refine ⟨han_U_nez₀ w (hKU (hU_in_K hwU)) hwz, fun hfw ↦ hwS ?_⟩
      refine Finset.mem_insert.mpr (Or.inr (hZ_fin.mem_toFinset.mpr ⟨hU_in_K hwU, ?_⟩))
      rw [hg_eq w (hKU (hU_in_K hwU)) hwz, hfw, mul_zero])
    (fun s _ _ ↦ (meromorphicNFOn_orthorecursiveMellin (Set.mem_univ s)).meromorphicAt)
    (fun s hs _ ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs₀
      · simp only [ordS, hz₀_not_S₀, ↓reduceDIte]
        simp [z₀]
      · simp [ordS, hs₀, hord_eq s hs₀])
    hS_fr
  have hint_val :
      (∫ t in (0 : ℝ)..4,
        deriv (Complex.rectBoundary z_bl z_tr) t •
          logDeriv orthorecursiveMellin (Complex.rectBoundary z_bl z_tr t)) =
      (if Even p then 1 else -1) * (2 * (Real.pi : ℂ) * I) := by
    rw [Complex.rectBoundary_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      integral_polygon_logDeriv P fun w hw ↦ by
        rw [Complex.boundary_rectPolygon] at hw
        exact ⟨han_U_nez₀ w (hKU (hRK ((Complex.isClosed_rectangle z_bl z_tr).frontier_subset hw)))
          (hfr_ne w hw).1, (hfr_ne w hw).2⟩,
      Fin.sum_univ_four]
    have han_bdry : ∀ i : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
        AnalyticAt ℂ orthorecursiveMellin (orthorecursiveSegPath (P i) (P (finRotate 4 i)) t) := by
      intro i t ht
      have hmem : orthorecursiveSegPath (P i) (P (finRotate 4 i)) t ∈
          frontier (Complex.Rectangle z_bl z_tr) := by
        rw [← Complex.boundary_rectPolygon]
        exact (mem_polygon_boundary_iff P _).mpr ⟨i, t, ht, rfl⟩
      exact han_U_nez₀ _ (hKU (hRK ((Complex.isClosed_rectangle z_bl z_tr).frontier_subset hmem)))
        (hfr_ne _ hmem).1
    have he0 : ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 0) (P (finRotate 4 0))) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 0) (P (finRotate 4 0)) t) =
        Complex.log (orthorecursiveMellin (P 1)) - Complex.log (orthorecursiveMellin (P 0)) := by
      rw [hfr0, hP0, hP1]
      exact integral_segPath_logDeriv_of_mem_slitPlane
        (fun t ht ↦ by simpa [hfr0, hP0, hP1] using han_bdry 0 t ht)
        fun t ht ↦ hceil _
          (by rw [orthorecursiveSegPath_re]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero, a, b]
              nlinarith [ht.1, ht.2])
          (by rw [orthorecursiveSegPath_re]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero, a, b]
              nlinarith [ht.1, ht.2])
          (by rw [orthorecursiveSegPath_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im,
              mul_one, I_re, mul_zero, add_zero, zero_add]
              rw [show (1 - t) * -T + t * -T = -T by ring, abs_neg, abs_of_pos (by linarith)])
    have he2 : ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 2) (P (finRotate 4 2))) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 2) (P (finRotate 4 2)) t) =
        Complex.log (orthorecursiveMellin (P 3)) - Complex.log (orthorecursiveMellin (P 2)) := by
      rw [hfr2, hP2, hP3]
      exact integral_segPath_logDeriv_of_mem_slitPlane
        (fun t ht ↦ by simpa [hfr2, hP2, hP3] using han_bdry 2 t ht)
        fun t ht ↦ hceil _
          (by rw [orthorecursiveSegPath_re]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero, a, b]
              nlinarith [ht.1, ht.2])
          (by rw [orthorecursiveSegPath_re]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero, a, b]
              nlinarith [ht.1, ht.2])
          (by rw [orthorecursiveSegPath_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im,
              mul_one, I_re, mul_zero, add_zero, zero_add]
              rw [show (1 - t) * T + t * T = T by ring, abs_of_pos (by linarith)])
    change (∫ t in (0 : ℝ)..1, _) + (∫ t in (0 : ℝ)..1, _) +
      (∫ t in (0 : ℝ)..1, _) + (∫ t in (0 : ℝ)..1, _) = _
    rcases Nat.even_or_odd p with hp_ev | hp_odd
    · have ha_pos : 0 < (altDigammaSeries (a : ℂ)).re := by
        simpa [hp_ev.neg_one_pow] using ha_sign
      have hb_neg : (altDigammaSeries (b : ℂ)).re < 0 := by
        have h1 : (-1 : ℝ) ^ (p + 1) = -1 := by rw [pow_succ, hp_ev.neg_one_pow]; ring
        rw [h1] at hb_sign; linarith
      have he1 : ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 1) (P (finRotate 4 1))) t •
          logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 1) (P (finRotate 4 1)) t) =
          2 * (Real.pi : ℂ) * I +
            Complex.log (orthorecursiveMellin (P 2)) -
            Complex.log (orthorecursiveMellin (P 1)) := by
        have h1' := integral_vert_neg_wall_logDeriv (x := b) (-T) T (by dsimp [b]; linarith)
          hb_nat hb_neg hb_im
        rw [hfr1, hP1, hP2]
        linear_combination h1' +
          log_neg_wall_add_mul_I (x := b) (y := T) (by linarith) (hb_im T (by linarith)) -
          log_neg_wall_sub_mul_I (x := b) (y := T) (by linarith) hb_im
      have he3 : ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 3) (P (finRotate 4 3))) t •
          logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 3) (P (finRotate 4 3)) t) =
          Complex.log (orthorecursiveMellin (P 0)) -
            Complex.log (orthorecursiveMellin (P 3)) := by
        have h3' := integral_vert_pos_wall_logDeriv (x := a) T (-T) (by dsimp [a]; linarith)
          ha_nat ha_pos ha_im
        simpa [hfr3, hP3, hP0] using h3'
      rw [he0, he1, he2, he3]; simp only [hp_ev, ↓reduceIte]; ring
    · have ha_neg : (altDigammaSeries (a : ℂ)).re < 0 := by
        rw [hp_odd.neg_one_pow] at ha_sign; linarith
      have hb_pos : 0 < (altDigammaSeries (b : ℂ)).re := by
        have h1 : (-1 : ℝ) ^ (p + 1) = 1 := by rw [pow_succ, hp_odd.neg_one_pow]; ring
        simpa [h1] using hb_sign
      have he1 : ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 1) (P (finRotate 4 1))) t •
          logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 1) (P (finRotate 4 1)) t) =
          Complex.log (orthorecursiveMellin (P 2)) -
            Complex.log (orthorecursiveMellin (P 1)) := by
        have h1' := integral_vert_pos_wall_logDeriv (x := b) (-T) T (by dsimp [b]; linarith)
          hb_nat hb_pos hb_im
        simpa [hfr1, hP1, hP2] using h1'
      have he3 : ∫ t in (0 : ℝ)..1, deriv (orthorecursiveSegPath (P 3) (P (finRotate 4 3))) t •
          logDeriv orthorecursiveMellin (orthorecursiveSegPath (P 3) (P (finRotate 4 3)) t) =
          -2 * (Real.pi : ℂ) * I +
            Complex.log (orthorecursiveMellin (P 0)) -
            Complex.log (orthorecursiveMellin (P 3)) := by
        have h3' := integral_vert_neg_wall_logDeriv (x := a) T (-T) (by dsimp [a]; linarith)
          ha_nat ha_neg ha_im
        rw [hfr3, hP3, hP0]
        linear_combination h3' + log_neg_wall_sub_mul_I (x := a) (y := T) (by linarith) ha_im -
          log_neg_wall_add_mul_I (x := a) (y := T) (by linarith) (ha_im T (by linarith))
      rw [he0, he1, he2, he3]; simp only [Nat.not_even_iff_odd.mpr hp_odd, ↓reduceIte]; ring
  rw [hint_val] at harg
  have hsum_val : (∑ s ∈ S with s ∈ Complex.Rectangle z_bl z_tr, (ordS s : ℂ)) =
      if Even p then 1 else -1 :=
    mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination -harg)
  have hz₀_rect : z₀ ∈ Complex.Rectangle z_bl z_tr := by
    rw [mem_rect_iff_re_im hre_le him_le]
    simp only [z_bl, z_tr, z₀, a, b, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im, natCast_re, natCast_im, one_re, one_im, mul_one, mul_zero,
      sub_zero, add_zero, zero_add, zero_sub]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let S_rect : Finset ℂ := S₀.filter (fun s ↦ s ∈ Complex.Rectangle z_bl z_tr)
  have hfilt : S.filter (fun s ↦ s ∈ Complex.Rectangle z_bl z_tr) = insert z₀ S_rect := by
    ext s; dsimp only [S, S_rect]
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hs₀, hR⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hs₀, hR⟩
    · rintro (rfl | ⟨hs₀, hR⟩)
      · exact ⟨Or.inl rfl, hz₀_rect⟩
      · exact ⟨Or.inr hs₀, hR⟩
  have hz₀_not_rect : z₀ ∉ S_rect := fun h ↦ hz₀_not_S₀ (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.sum_insert hz₀_not_rect] at hsum_val
  have hordz₀ : (ordS z₀ : ℂ) = -1 := by simp [ordS, hz₀_not_S₀]
  rw [hordz₀] at hsum_val
  let ord' : ℂ → ℕ := fun s ↦ if hs : s ∈ S₀ then ord s hs else 1
  have hsum_eq : (∑ s ∈ S_rect, (ord' s : ℂ)) = (if Even p then (2 : ℕ) else 0 : ℕ) := by
    have h1 : (∑ s ∈ S_rect, (ordS s : ℂ)) = ∑ s ∈ S_rect, (ord' s : ℂ) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hs₀ := (Finset.mem_filter.mp hs).1
        simp [ordS, ord', hs₀]
    rw [← h1]
    split_ifs at hsum_val ⊢ <;> linear_combination hsum_val
  have hsum_nat : ∑ s ∈ S_rect, ord' s = if Even p then 2 else 0 := by
    have hre := congrArg Complex.re hsum_eq
    simp only [Complex.re_sum, Complex.natCast_re] at hre
    exact_mod_cast hre
  refine ⟨S_rect, ord', fun s hs ↦ ?_, fun w hwR hwz hfw ↦ ?_, hsum_nat⟩
  · obtain ⟨hs₀, hsR⟩ := Finset.mem_filter.mp hs
    have hsz₀ : s ≠ z₀ := fun h ↦ hz₀_not_S₀ (h ▸ hs₀)
    have hfs : orthorecursiveMellin s = 0 := by
      have hgs := (hZ_fin.mem_toFinset.mp hs₀).2
      rw [hg_eq s (hKU (hZ_fin.mem_toFinset.mp hs₀).1) hsz₀, mul_eq_zero] at hgs
      exact hgs.resolve_left (sub_ne_zero.mpr hsz₀)
    have hnot_fr : s ∉ frontier (Complex.Rectangle z_bl z_tr) := fun hfr ↦ (hfr_ne s hfr).2 hfs
    have hIoo := Complex.mem_Ioo_reProdIm_of_mem_rectangle hre_le him_le hsR hnot_fr
    simp only [z_bl, z_tr, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub] at hIoo
    refine ⟨hIoo, hsz₀, ?_, hfs, ?_⟩
    · simp only [ord', hs₀, ↓reduceDIte]; exact hord_pos s hs₀
    · simp only [ord', hs₀, ↓reduceDIte]; exact hord_eq s hs₀
  · refine Finset.mem_filter.mpr ⟨hZ_fin.mem_toFinset.mpr ⟨hRK hwR, ?_⟩, hwR⟩
    rw [hg_eq w (hKU (hRK hwR)) hwz, hfw, mul_zero]

/-! ### 3. Zero-free strip `3 / 2 ≤ Re(z) ≤ 5 / 2`, unique zero `ρ₂`, and spectral gap -/

/-- Strip zero-freeness: `D_∞(z) ≠ 0` on
`{3 / 2 ≤ Re(z) ≤ 5 / 2, Im(z) > 0}`. -/
theorem altDigammaSeries_ne_zero_strip_three_halves_five_halves {z : ℂ} (hz0 : 3 / 2 ≤ z.re)
    (hz1 : z.re ≤ 5 / 2) (hzim : 0 < z.im) :
    altDigammaSeries z ≠ 0 := by
  by_cases h32 : z.re = 3 / 2
  · rw [show z = 3 / 2 + (z.im : ℂ) * I from Complex.ext (by simp [h32]) (by simp)]
    intro h0; have him := congrArg Complex.im h0; simp at him
    linarith [altDigammaSeries_three_halves_add_mul_I_im_neg hzim]
  by_cases h52 : z.re = 5 / 2
  · rw [show z = 5 / 2 + (z.im : ℂ) * I from Complex.ext (by simp [h52]) (by simp)]
    intro h0; have him := congrArg Complex.im h0; simp at him
    linarith [altDigammaSeries_five_halves_add_mul_I_im_neg hzim]
  obtain ⟨T₀, hT₀4, hceil⟩ := exists_ceiling_bound_seven_halves
  let T : ℝ := max T₀ (z.im + 2)
  have hT4 : 4 ≤ T := le_trans hT₀4 (le_max_left _ _)
  obtain ⟨S, ord, hspec, hmem, hsum⟩ := rect_pole_count 1 hT4
    (fun w hw1 hw2 hy ↦ (hceil w (by norm_num at hw1 ⊢; linarith)
      (by norm_num at hw2 ⊢; linarith) (le_trans (le_max_left _ _) hy)).2)
    (fun y hy ↦ by
      rw [show ((((1 : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; norm_num]
      exact altDigammaSeries_three_halves_add_mul_I_im_neg hy)
    (fun y hy ↦ by
      rw [show ((((1 : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) = 5 / 2 by push_cast; norm_num]
      exact altDigammaSeries_five_halves_add_mul_I_im_neg hy)
  have h32' : ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have h52' : ((1 : ℕ) : ℝ) + 3 / 2 = 5 / 2 := by norm_num
  rw [h32', h52'] at hspec hmem
  simp only [Nat.not_even_one, ↓reduceIte] at hsum
  intro hdz0
  have hz_rect : z ∈ Complex.Rectangle (((3 / 2 : ℝ) : ℂ) - (T : ℂ) * I)
      (((5 / 2 : ℝ) : ℂ) + (T : ℂ) * I) := by
    rw [mem_rect_iff_re_im (by simp; norm_num) (by simp; linarith)]
    simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
    exact ⟨by linarith, by linarith, by linarith [le_max_right T₀ (z.im + 2)],
      by linarith [le_max_right T₀ (z.im + 2)]⟩
  have hzS : z ∈ S := hmem z hz_rect
    (fun h2 ↦ by have := congrArg Complex.im h2; simp at this; linarith)
    (by
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries
        (not_mem_natCast_of_im_ne_zero (by simp [hzim.ne'])), hdz0, mul_zero])
  have hord_ge : 1 ≤ ord z := (hspec z hzS).2.2.1
  have hle := Finset.single_le_sum (f := ord) (fun _ _ ↦ Nat.zero_le _) hzS
  omega

private lemma exists_unique_rho2_with_order :
    ∃ ρ₂ : ℂ, 5 / 2 < ρ₂.re ∧ ρ₂.re < 7 / 2 ∧ 0 < ρ₂.im ∧ altDigammaSeries ρ₂ = 0 ∧
      meromorphicOrderAt orthorecursiveMellin ρ₂ = (1 : ℤ) ∧
      ∀ ρ : ℂ, 5 / 2 < ρ.re → ρ.re < 7 / 2 → 0 < ρ.im → altDigammaSeries ρ = 0 → ρ = ρ₂ := by
  obtain ⟨T, hT4, hceil⟩ := exists_ceiling_bound_seven_halves
  let z_bl : ℂ := ((5 / 2 : ℝ) : ℂ) - (T : ℂ) * I
  let z_tr : ℂ := ((7 / 2 : ℝ) : ℂ) + (T : ℂ) * I
  obtain ⟨S, ord, hspec, hmem, hsum⟩ := rect_pole_count 2 hT4
    (fun w hw1 hw2 hy ↦ (hceil w (by norm_num at hw1 ⊢; linarith)
      (by norm_num at hw2 ⊢; linarith) hy).2)
    (fun y hy ↦ by
      rw [show ((((2 : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) = 5 / 2 by push_cast; norm_num]
      exact altDigammaSeries_five_halves_add_mul_I_im_neg hy)
    (fun y hy ↦ by
      rw [show ((((2 : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) = 7 / 2 by push_cast; norm_num]
      exact altDigammaSeries_seven_halves_add_mul_I_im_neg hy)
  have h52' : ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2 := by norm_num
  have h72' : ((2 : ℕ) : ℝ) + 3 / 2 = 7 / 2 := by norm_num
  rw [h52', h72'] at hspec hmem
  simp only [even_two, ↓reduceIte] at hsum
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hsum
    omega
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨hs₀_box, hs₀_ne3, _, hs₀_f, _⟩ := hspec s₀ hs₀
  have hs₀_im_ne : s₀.im ≠ 0 := fun him0 ↦ by
    have hnat : ∀ n : ℕ, (s₀.re : ℂ) ≠ (n : ℂ) := fun n hn ↦ by
      have hre := congrArg Complex.re hn; simp only [ofReal_re, natCast_re] at hre
      have hn1 : 2 < n := by exact_mod_cast (by linarith [hs₀_box.1.1] : (2 : ℝ) < n)
      have hn2 : n < 4 := by exact_mod_cast (by linarith [hs₀_box.1.2] : (n : ℝ) < 4)
      exact hs₀_ne3 (Complex.ext (by simp [hre, show n = 3 by omega]; norm_num) (by simp [him0]))
    have hfs : orthorecursiveMellin (s₀.re : ℂ) = 0 := by
      convert hs₀_f using 2; exact Complex.ext rfl (by simp [← him0])
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat] at hfs
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
      (altDigammaSeries_ne_zero_of_im_eq_zero hnat) hfs
  let ρ₂ : ℂ := if 0 < s₀.im then s₀ else conj s₀
  have hρ₂_im : 0 < ρ₂.im := by
    dsimp only [ρ₂]; split_ifs with h
    · exact h
    · simp only [conj_im]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hs₀_im_ne)
  have hconj_mem {w : ℂ} (hwS : w ∈ S) : conj w ∈ S := by
    obtain ⟨hw_box, _, _, hw_f, _⟩ := hspec w hwS
    refine hmem (conj w) ?_ (fun h3 ↦ by
      have := congrArg Complex.im h3; simp only [conj_im, add_im, natCast_im, one_im,
        add_zero, neg_eq_zero] at this
      have hnat : ∀ n : ℕ, (w.re : ℂ) ≠ (n : ℂ) := fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp only [ofReal_re, natCast_re] at hre
        have hn1 : 2 < n := by exact_mod_cast (by linarith [hw_box.1.1] : (2 : ℝ) < n)
        have hn2 : n < 4 := by exact_mod_cast (by linarith [hw_box.1.2] : (n : ℝ) < 4)
        exact (hspec w hwS).2.1 (Complex.ext (by simp [hre, show n = 3 by omega]; norm_num)
          (by simp [this]))
      have hfw : orthorecursiveMellin (w.re : ℂ) = 0 := by
        convert hw_f using 2; exact Complex.ext rfl (by simp [← this])
      rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat] at hfw
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hnat 0))
        (altDigammaSeries_ne_zero_of_im_eq_zero hnat) hfw)
      (by rw [orthorecursiveMellin_conj, hw_f, map_zero])
    rw [mem_rect_iff_re_im (z := z_bl) (w := z_tr) (by simp [z_bl, z_tr]; norm_num)
      (by simp [z_bl, z_tr]; linarith)]
    simp only [z_bl, z_tr, conj_re, conj_im, sub_re, add_re, sub_im, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
    exact ⟨hw_box.1.1.le, hw_box.1.2.le, by linarith [hw_box.2.2], by linarith [hw_box.2.1]⟩
  have hρ₂_S : ρ₂ ∈ S := by
    dsimp only [ρ₂]; split_ifs with h
    · exact hs₀
    · exact hconj_mem hs₀
  have hcρ₂_S : conj ρ₂ ∈ S := hconj_mem hρ₂_S
  have hne_c : ρ₂ ≠ conj ρ₂ := fun h ↦ by
    have := congrArg Complex.im h; simp only [conj_im] at this; linarith
  have hpair : ({ρ₂, conj ρ₂} : Finset ℂ) ⊆ S := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hρ₂_S
    · rw [Finset.mem_singleton.mp hw']; exact hcρ₂_S
  have hpair_sum := Finset.sum_le_sum_of_subset hpair (f := ord)
  rw [Finset.sum_pair hne_c, hsum] at hpair_sum
  have hord1 : 1 ≤ ord ρ₂ := (hspec ρ₂ hρ₂_S).2.2.1
  have hord2 : 1 ≤ ord (conj ρ₂) := (hspec (conj ρ₂) hcρ₂_S).2.2.1
  have hord_eq1 : ord ρ₂ = 1 := by omega
  have hS_eq : S = {ρ₂, conj ρ₂} := by
    refine Finset.Subset.antisymm (fun w hwS ↦ ?_) hpair
    by_contra hnot
    have htri : insert w {ρ₂, conj ρ₂} ⊆ S := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hwS
      · exact hpair hu'
    have htri_sum := Finset.sum_le_sum_of_subset htri (f := ord)
    rw [Finset.sum_insert hnot, Finset.sum_pair hne_c, hsum] at htri_sum
    have := (hspec w hwS).2.2.1
    omega
  obtain ⟨hρ₂_box, _, _, hρ₂_f, hρ₂_mero⟩ := hspec ρ₂ hρ₂_S
  have hρ₂_nat : ∀ n : ℕ, ρ₂ ≠ (n : ℂ) :=
    not_mem_natCast_of_im_ne_zero (by simp [hρ₂_im.ne'])
  have hρ₂_dz : altDigammaSeries ρ₂ = 0 := by
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hρ₂_nat] at hρ₂_f
    exact (mul_eq_zero.mp hρ₂_f).resolve_left
      (mul_ne_zero two_ne_zero (by simpa using hρ₂_nat 0))
  refine ⟨ρ₂, hρ₂_box.1.1, hρ₂_box.1.2, hρ₂_im, hρ₂_dz,
    by rwa [hord_eq1, Nat.cast_one] at hρ₂_mero, fun ρ h52 h72 him hdz ↦ ?_⟩
  have hρf : orthorecursiveMellin ρ = 0 := by
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries
      (not_mem_natCast_of_im_ne_zero (by simp [him.ne'])), hdz, mul_zero]
  have hρT : ρ.im < T := by
    by_contra! hge
    exact slitPlane_ne_zero (hceil ρ (by linarith) (by linarith)
      (by rwa [abs_of_nonneg him.le])).2 hρf
  have hρR : ρ ∈ Complex.Rectangle z_bl z_tr := by
    rw [mem_rect_iff_re_im (z := z_bl) (w := z_tr) (by simp [z_bl, z_tr]; norm_num)
      (by simp [z_bl, z_tr]; linarith)]
    simp only [z_bl, z_tr, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hρS : ρ ∈ S := hmem ρ hρR
    (fun h3 ↦ by have := congrArg Complex.im h3; simp at this; linarith) hρf
  rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hρS
  rcases hρS with rfl | rfl
  · rfl
  · exfalso; simp only [conj_im] at him; linarith

/-- Existence and uniqueness of the second upper-half-plane zero `ρ₂` of
`D_∞(z)` in the open half-strip `{5 / 2 < Re(z) < 7 / 2, Im(z) > 0}`. -/
theorem existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves :
    ∃! ρ : ℂ, 5 / 2 < ρ.re ∧ ρ.re < 7 / 2 ∧ 0 < ρ.im ∧ altDigammaSeries ρ = 0 := by
  obtain ⟨ρ₂, h52, h72, him, hdz, _, huniq⟩ := exists_unique_rho2_with_order
  exact ⟨ρ₂, ⟨h52, h72, him, hdz⟩, fun ρ ⟨h1, h2, h3, h4⟩ ↦ huniq ρ h1 h2 h3 h4⟩

/-- Canonical second upper-half-plane zero `ρ₂` of `D_∞(z)` and `g^*(z)` in
`{5 / 2 < Re(z) < 7 / 2, Im(z) > 0}`. -/
def orthorecursiveRho2 : ℂ :=
  Classical.choose existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves.exists

/-- Definitional unfolding of `orthorecursiveRho2`. -/
theorem orthorecursiveRho2_def :
    orthorecursiveRho2 =
      Classical.choose existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves.exists :=
  (rfl)

private lemma orthorecursiveRho2_spec :
    5 / 2 < orthorecursiveRho2.re ∧ orthorecursiveRho2.re < 7 / 2 ∧
      0 < orthorecursiveRho2.im ∧ altDigammaSeries orthorecursiveRho2 = 0 := by
  rw [orthorecursiveRho2_def]
  exact Classical.choose_spec
    existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves.exists

/-- Vanishing of `D_∞` at the canonical second upper-half-plane zero `orthorecursiveRho2`. -/
theorem orthorecursiveRho2_altDigammaSeries : altDigammaSeries orthorecursiveRho2 = 0 :=
  orthorecursiveRho2_spec.2.2.2

/-- Positivity of the imaginary part `Im(ρ₂) > 0` of the canonical second zero. -/
theorem orthorecursiveRho2_im_pos : 0 < orthorecursiveRho2.im :=
  orthorecursiveRho2_spec.2.2.1

/-- Membership `ρ₂ ∈ orthorecursiveZeroSet` of the canonical second zero. -/
theorem orthorecursiveRho2_mem_zeroSet : orthorecursiveRho2 ∈ orthorecursiveZeroSet :=
  mem_orthorecursiveZeroSet_iff_altDigammaSeries.mpr
    ⟨not_mem_natCast_of_im_ne_zero orthorecursiveRho2_im_pos.ne',
      orthorecursiveRho2_altDigammaSeries⟩

/-- Nonvanishing `ρ₂ ≠ 0` of the canonical second zero. -/
theorem orthorecursiveRho2_ne_zero : orthorecursiveRho2 ≠ 0 := by
  simpa using not_mem_natCast_of_im_ne_zero orthorecursiveRho2_im_pos.ne' 0

/-- Real-part strip bounds `5 / 2 < Re(ρ₂) < 7 / 2` for the canonical second zero. -/
theorem orthorecursiveRho2_re_bounds :
    5 / 2 < orthorecursiveRho2.re ∧ orthorecursiveRho2.re < 7 / 2 :=
  ⟨orthorecursiveRho2_spec.1, orthorecursiveRho2_spec.2.1⟩

/-- Simplicity (multiplicity `1`) of `orthorecursiveRho2` as a zero of `g^*(z)`. -/
theorem orthorecursiveRho2_meromorphicOrderAt :
    meromorphicOrderAt orthorecursiveMellin orthorecursiveRho2 = (1 : ℤ) := by
  obtain ⟨ρ₂, h52, h72, him, hdz, hord, _⟩ := exists_unique_rho2_with_order
  have heq : orthorecursiveRho2 = ρ₂ :=
    existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves.unique
      orthorecursiveRho2_spec ⟨h52, h72, him, hdz⟩
  rwa [heq]

private lemma five_halves_lt_re_of_mem_zeroSet_of_ne {ρ : ℂ} (hρ : ρ ∈ orthorecursiveZeroSet)
    (him : 0 < ρ.im) (hne : ρ.re ≠ orthorecursiveAlpha1) : 5 / 2 < ρ.re := by
  have hgt1 : 1 < ρ.re := by
    by_contra! hle
    exact notMem_orthorecursiveZeroSet_of_re_le_one hle hρ
  obtain ⟨_, hρ_dz⟩ := mem_orthorecursiveZeroSet_iff_altDigammaSeries.mp hρ
  have hge32 : 3 / 2 ≤ ρ.re := by
    by_contra! hlt32
    have heq : ρ = orthorecursiveRho1 :=
      existsUnique_zero_altDigammaSeries_strip.unique ⟨hgt1, hlt32, him, hρ_dz⟩
        ⟨orthorecursiveRho1_re_eq_alpha1.symm ▸ one_lt_orthorecursiveAlpha1,
          orthorecursiveRho1_re_eq_alpha1.symm ▸ orthorecursiveAlpha1_lt_three_halves,
          orthorecursiveRho1_im_pos, orthorecursiveRho1_altDigammaSeries⟩
    exact hne (by rw [heq, orthorecursiveRho1_re_eq_alpha1])
  by_contra! hle52
  exact altDigammaSeries_ne_zero_strip_three_halves_five_halves hge32 hle52 him hρ_dz

/-- Spectral gap: every genuine complex zero `ρ` of `g^*(z)` in the upper
half-plane with `Re(ρ) ≠ α₁` satisfies `Re(ρ) > α₁ + 1`. -/
theorem orthorecursiveAlpha1_add_one_lt_re_of_ne {ρ : ℂ} (hρ : ρ ∈ orthorecursiveZeroSet)
    (him : 0 < ρ.im) (hne : ρ.re ≠ orthorecursiveAlpha1) :
    orthorecursiveAlpha1 + 1 < ρ.re := by
  have h52 := five_halves_lt_re_of_mem_zeroSet_of_ne hρ him hne
  linarith [orthorecursiveAlpha1_lt_143_div_100]

/-- Spectral gap: there exists a genuine upper-half-plane zero `ρ₂` of
`g^*(z)` with minimal real part among all upper-half-plane zeros having `Re(ρ) ≠ α₁`, and this
zero satisfies `Re(ρ₂) > α₁ + 1`. -/
theorem exists_second_zero_gt_alpha1_add_one :
    ∃ ρ₂ ∈ orthorecursiveZeroSet, 0 < ρ₂.im ∧ orthorecursiveAlpha1 + 1 < ρ₂.re ∧
      ∀ ρ ∈ orthorecursiveZeroSet, 0 < ρ.im → ρ.re ≠ orthorecursiveAlpha1 → ρ₂.re ≤ ρ.re := by
  refine ⟨orthorecursiveRho2, orthorecursiveRho2_mem_zeroSet, orthorecursiveRho2_im_pos,
    by linarith [orthorecursiveRho2_re_bounds.1, orthorecursiveAlpha1_lt_143_div_100], ?_⟩
  intro ρ hρ him hne
  have h52 := five_halves_lt_re_of_mem_zeroSet_of_ne hρ him hne
  rcases lt_or_ge ρ.re (7 / 2) with hlt72 | hge72
  · obtain ⟨_, hρ_dz⟩ := mem_orthorecursiveZeroSet_iff_altDigammaSeries.mp hρ
    have heq : ρ = orthorecursiveRho2 :=
      existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves.unique
        ⟨h52, hlt72, him, hρ_dz⟩
        ⟨orthorecursiveRho2_re_bounds.1, orthorecursiveRho2_re_bounds.2,
          orthorecursiveRho2_im_pos, orthorecursiveRho2_altDigammaSeries⟩
    rw [heq]
  · exact le_trans orthorecursiveRho2_re_bounds.2.le hge72

end Papers.arxiv_2505_09645

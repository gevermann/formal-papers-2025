module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "An improved lower bound
   to Erdos' problem concerning products of distances for fixed diameter", arXiv:2512.14251
   (2025-12-16), https://arxiv.org/abs/2512.14251. Original paper copyright (c) 2025 Nat
   Sothanaphan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2512_14251.IntegralBounds

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Trigonometric Extension and 2D Riemann Sum Approximation

This module defines the smooth trigonometric extension `erdosSmoothIntegrand` of
`erdosIntegrand` across the diagonal $x = y$ on $[0, 2\pi]^2 \setminus \{(0, 2\pi), (2\pi, 0)\}$,
proves its uniform bound $\|F_{\mathrm{smooth}}(x, y)\| \le 1$ and double-integral identity
with `erdosIntegral`, and establishes an explicit $O(1 / m)$ convergence bound for the
off-diagonal two-dimensional Riemann sum approximating `erdosIntegral`.

## Main declarations

* `erdosSmoothIntegrand`, `erdosSmoothIntegrand_def`: smooth trigonometric extension of
  `erdosIntegrand` across the diagonal $x = y$.
* `erdosSmoothIntegrand_eq_erdosIntegrand`: agreement with `erdosIntegrand` away from $x = y$
  and the two singular corners $(0, 2\pi), (2\pi, 0)$.
* `norm_erdosSmoothIntegrand_le_one`: uniform bound $\|F_{\mathrm{smooth}}(x, y)\| \le 1$ on
  $[0, 2\pi]^2 \setminus \{(0, 2\pi), (2\pi, 0)\}$.
* `integral_erdosSmoothIntegrand_eq`: equality of the double integral of `erdosSmoothIntegrand`
  on $[0, 2\pi]^2$ with `erdosIntegral`.
* `exists_riemannSum_erdosIntegrand_bound`: explicit $O(1 / m)$ error bound for the
  off-diagonal 2D Riemann sum.

## Source correspondence

* `main.tex` (`arXiv:2512.14251`, lines 141--155):
  - Section 4.3.1--4.3.2: `erdosSmoothIntegrand`, `norm_erdosSmoothIntegrand_le_one`,
    `integral_erdosSmoothIntegrand_eq`, and `exists_riemannSum_erdosIntegrand_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_14251

private lemma abs_sinc_deriv_le {x : ℝ} (hx0 : 0 < x) :
    |(x * Real.cos x - Real.sin x) / x ^ 2| ≤ x / 2 := by
  have hcos_lo := Real.one_sub_sq_div_two_le_cos (x := x)
  have hcos_hi : Real.cos x ≤ 1 := Real.cos_le_one x
  have hsin_lo := Real.sin_ge_sub_cube hx0.le
  have hsin_hi := Real.sin_le hx0.le
  have hnum_lo : -(x ^ 3 / 2) ≤ x * Real.cos x - Real.sin x := by nlinarith
  have hnum_hi : x * Real.cos x - Real.sin x ≤ x ^ 3 / 2 := by nlinarith
  have habs : |x * Real.cos x - Real.sin x| ≤ x ^ 3 / 2 := abs_le.mpr ⟨hnum_lo, hnum_hi⟩
  rw [abs_div, abs_of_pos (sq_pos_of_pos hx0)]
  calc
    |x * Real.cos x - Real.sin x| / x ^ 2 ≤ (x ^ 3 / 2) / x ^ 2 := by gcongr
    _ = x / 2 := by field_simp [hx0.ne']

private lemma abs_sinc_sub_sinc_le_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    |Real.sinc v - Real.sinc u| ≤ (v / 2) * |v - u| := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hcont : ContinuousOn Real.sinc (Set.Icc u v) := Real.continuous_sinc.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo u v,
        HasDerivAt Real.sinc ((t * Real.cos t - Real.sin t) / t ^ 2) t := by
      intro t ht
      exact Real.hasDerivAt_sinc_of_ne_zero (hu.trans_lt ht.1).ne'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinc _ hlt hcont hderiv
    have hc_pos : 0 < c := hu.trans_lt hc.1
    have hc_le : c ≤ 2 := hc.2.le.trans hv
    have hbd : |(c * Real.cos c - Real.sin c) / c ^ 2| ≤ v / 2 :=
      (abs_sinc_deriv_le hc_pos).trans (by linarith [hc.2])
    have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [eq_comm, div_eq_iff hne] at hslope
    rw [hslope, abs_mul]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma abs_sinc_sub_sinc_le {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |Real.sinc x - Real.sinc y| ≤ |x - y| := by
  have heq : Real.sinc x - Real.sinc y = Real.sinc |x| - Real.sinc |y| := by
    have h1 : Real.sinc |x| = Real.sinc x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sinc_neg]
    have h2 : Real.sinc |y| = Real.sinc y := by
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sinc_neg]
    rw [h1, h2]
  rw [heq]
  have htri : abs (|x| - |y|) ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  rcases le_total |x| |y| with hxy | hyx
  · calc
      abs (Real.sinc |x| - Real.sinc |y|) = abs (Real.sinc |y| - Real.sinc |x|) :=
        abs_sub_comm _ _
      _ ≤ (|y| / 2) * abs (|y| - |x|) := abs_sinc_sub_sinc_le_of_nonneg (abs_nonneg _) hxy hy
      _ ≤ 1 * abs (|x| - |y|) := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ |x - y| := by linarith
  · calc
      abs (Real.sinc |x| - Real.sinc |y|) ≤ (|x| / 2) * abs (|x| - |y|) :=
        abs_sinc_sub_sinc_le_of_nonneg (abs_nonneg _) hyx hx
      _ ≤ 1 * abs (|x| - |y|) := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ |x - y| := by linarith

/-- Smooth trigonometric extension of `erdosIntegrand` on
$[0, 2\pi]^2 \setminus \{(0, 2\pi), (2\pi, 0)\}$, removing the removable singularity along the
diagonal $x = y$. -/
@[expose] noncomputable def erdosSmoothIntegrand (x y : ℝ) : ℂ :=
  (2 * Real.cos ((x - y) / 2) : ℂ) *
    ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) ^ 2

/-- Definitional unfolding of `erdosSmoothIntegrand`. -/
theorem erdosSmoothIntegrand_def (x y : ℝ) :
    erdosSmoothIntegrand x y =
      (2 * Real.cos ((x - y) / 2) : ℂ) *
        ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) ^ 2 :=
  rfl

/-- `erdosSmoothIntegrand` agrees with `erdosIntegrand` on $[0, 2\pi]^2$ away from the diagonal
$x = y$ and the two singular corners $(0, 2\pi)$ and $(2\pi, 0)$. -/
theorem erdosSmoothIntegrand_eq_erdosIntegrand {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) (hy : y ∈ Set.Icc 0 (2 * Real.pi))
    (hxy : x ≠ y) (h0 : (x, y) ≠ (0, 2 * Real.pi)) (h1 : (x, y) ≠ (2 * Real.pi, 0)) :
    erdosSmoothIntegrand x y = erdosIntegrand x y := by
  have habs_lt : |x - y| < 2 * Real.pi := by
    rw [abs_lt]
    constructor
    · by_contra hle
      push Not at hle
      exact h0 (Prod.ext (by linarith [hx.1, hy.2]) (by linarith [hx.1, hy.2]))
    · by_contra hle
      push Not at hle
      exact h1 (Prod.ext (by linarith [hx.2, hy.1]) (by linarith [hx.2, hy.1]))
  have hsin : Real.sin ((x - y) / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hpos : 0 < Real.sin (-((x - y) / 2)) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [(abs_lt.mp habs_lt).1]⟩
      rw [Real.sin_neg] at hpos
      linarith
    · exact (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [(abs_lt.mp habs_lt).2]⟩).ne'
  rw [erdosSmoothIntegrand_def, erdosIntegrand_eq_trig hsin]

/-- Uniform bound $\|F_{\mathrm{smooth}}(x, y)\| \le 1$ on
$[0, 2\pi]^2 \setminus \{(0, 2\pi), (2\pi, 0)\}$. -/
theorem norm_erdosSmoothIntegrand_le_one {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) (hy : y ∈ Set.Icc 0 (2 * Real.pi))
    (h0 : (x, y) ≠ (0, 2 * Real.pi)) (h1 : (x, y) ≠ (2 * Real.pi, 0)) :
    ‖erdosSmoothIntegrand x y‖ ≤ 1 := by
  have hA : |erdosA x y| ≤ 1 / 2 := abs_erdosA_le_half hx hy h0 h1
  have hB : |erdosB x y| ≤ 1 / 2 := by
    refine abs_erdosB_le_half ?_
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [erdosSmoothIntegrand_def, norm_mul, norm_pow]
  have hnorm_cos :
      ‖(2 * Real.cos ((x - y) / 2) : ℂ)‖ = 2 * |Real.cos ((x - y) / 2)| := by
    rw [show (2 * Real.cos ((x - y) / 2) : ℂ) =
        ((2 * Real.cos ((x - y) / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hnorm_sq : ‖(erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)‖ ^ 2 =
      erdosA x y ^ 2 + erdosB x y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  rw [hnorm_cos, hnorm_sq]
  have hcos_le : |Real.cos ((x - y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hA_sq : erdosA x y ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hA]
  have hB_sq : erdosB x y ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hB]
  nlinarith [abs_nonneg (Real.cos ((x - y) / 2))]

/-- The iterated double integral of `erdosSmoothIntegrand` on $[0, 2\pi]^2$ equals
`erdosIntegral`. -/
theorem integral_erdosSmoothIntegrand_eq :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), erdosSmoothIntegrand x y) =
      erdosIntegral := by
  rw [erdosIntegral_def]
  refine intervalIntegral.integral_congr_Ioo_of_le Real.two_pi_pos.le fun x hx ↦ ?_
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ y : ℝ, y ≠ x := ae_iff.mpr (by simp)
  filter_upwards [hne] with y hyx hy
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hy
  exact erdosSmoothIntegrand_eq_erdosIntegrand (Ioo_subset_Icc_self hx) (Ioc_subset_Icc_self hy)
    hyx.symm
    (fun h ↦ hx.1.ne' (Prod.mk.inj h).1)
    (fun h ↦ hx.2.ne (Prod.mk.inj h).1)

private lemma norm_erdosSmoothIntegrand_le_one_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) (hy : y ∈ Set.Icc 0 (2 * Real.pi)) :
    ‖erdosSmoothIntegrand x y‖ ≤ 1 := by
  have hcorner : ∀ u v : ℝ, |u - v| = 2 * Real.pi → ‖erdosSmoothIntegrand u v‖ ≤ 1 := by
    intro u v huv
    have habs4 : |(u - v) / 4| = Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), huv]
      ring
    have habs2 : |(u - v) / 2| = Real.pi := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), huv]
      ring
    have hcos4 : Real.cos ((u - v) / 4) = 0 := by
      rcases abs_eq (by positivity [Real.pi_pos]) |>.mp habs4 with h | h
      · rw [h, Real.cos_pi_div_two]
      · rw [h, Real.cos_neg, Real.cos_pi_div_two]
    have hsinc4 : Real.sinc ((u - v) / 4) = 2 / Real.pi := by
      rcases abs_eq (by positivity [Real.pi_pos]) |>.mp habs4 with h | h
      · rw [h, Real.sinc_pi_div_two]
      · rw [h, Real.sinc_neg, Real.sinc_pi_div_two]
    have hcos2 : |Real.cos ((u - v) / 2)| = 1 := by
      rcases abs_eq Real.pi_pos.le |>.mp habs2 with h | h
      · rw [h, Real.cos_pi, abs_neg, abs_one]
      · rw [h, Real.cos_neg, Real.cos_pi, abs_neg, abs_one]
    rw [erdosSmoothIntegrand_def, erdosA_def, erdosB_def, hcos4, hsinc4]
    simp only [mul_zero, div_zero, Complex.ofReal_zero, zero_add]
    have hB : (1 / Real.pi) / (2 / Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hB, norm_mul, norm_pow,
      show (2 * Real.cos ((u - v) / 2) : ℂ) =
        ((2 * Real.cos ((u - v) / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, hcos2,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    norm_num
  by_cases h0 : (x, y) = (0, 2 * Real.pi)
  · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
    exact hcorner 0 (2 * Real.pi) (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])
  · by_cases h1 : (x, y) = (2 * Real.pi, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact hcorner (2 * Real.pi) 0 (by rw [sub_zero, abs_of_pos Real.two_pi_pos])
    · exact norm_erdosSmoothIntegrand_le_one hx hy h0 h1

private lemma smoothIntegrand_cell_oscillation {m : ℕ} (hm : 2 ≤ m) {i j : Fin m}
    (hij : i ≠ j) (h0 : (i.1, j.1) ≠ (0, m - 1)) (h1 : (i.1, j.1) ≠ (m - 1, 0))
    {x y : ℝ}
    (hx : x ∈ Set.Icc (2 * Real.pi * (i.1 : ℝ) / m) (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / m))
    (hy : y ∈ Set.Icc (2 * Real.pi * (j.1 : ℝ) / m) (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m)) :
    ‖erdosSmoothIntegrand x y -
        erdosSmoothIntegrand (2 * Real.pi * (i.1 : ℝ) / m) (2 * Real.pi * (j.1 : ℝ) / m)‖ ≤
      52 / ((m - 1 - Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  set d : ℕ := Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))
  have hd_pos : 1 ≤ d :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij))
  have hd_lt : d < m - 1 := by
    have hi_lt : i.1 ≤ m - 1 := Nat.le_pred_of_lt i.2
    have hj_lt : j.1 ≤ m - 1 := Nat.le_pred_of_lt j.2
    have hd_le : d ≤ m - 1 := by omega
    refine lt_of_le_of_ne hd_le fun heq ↦ ?_
    have : (i.1 = 0 ∧ j.1 = m - 1) ∨ (i.1 = m - 1 ∧ j.1 = 0) := by omega
    rcases this with ⟨hi0, hj0⟩ | ⟨hi0, hj0⟩
    · exact h0 (Prod.ext hi0 hj0)
    · exact h1 (Prod.ext hi0 hj0)
  set k : ℕ := m - 1 - d
  have hk_pos : 1 ≤ k := by omega
  have hk_le_m : k ≤ m := by omega
  have hk_real : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hd_cast : (d : ℝ) = (m : ℝ) - 1 - (k : ℝ) := by
    have : d + k = m - 1 := by omega
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    have hcast : (d : ℝ) + (k : ℝ) = (m : ℝ) - 1 := by rw [← Nat.cast_add, this, hm1]
    linarith
  have hxy_abs_le : ∀ u v : ℝ,
      u ∈ Set.Icc (2 * Real.pi * (i.1 : ℝ) / m) (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / m) →
      v ∈ Set.Icc (2 * Real.pi * (j.1 : ℝ) / m) (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m) →
      |u - v| ≤ 2 * Real.pi - 2 * Real.pi * (k : ℝ) / m := by
    intro u v hu hv
    have h_side : ∀ (a b : Fin m) (w z : ℝ),
        w ≤ 2 * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m →
        2 * Real.pi * (b.1 : ℝ) / m ≤ z →
        (a.1 : ℤ) - (b.1 : ℤ) ≤ (d : ℤ) →
        w - z ≤ 2 * Real.pi - 2 * Real.pi * (k : ℝ) / m := by
      intro a b w z hw hz hab_d
      have hab_r : (a.1 : ℝ) - (b.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hab_d
      have hw' : w ≤ 2 * Real.pi * ((a.1 : ℝ) + 1) / m := by push_cast at hw; exact hw
      have h1 : 2 * Real.pi * ((a.1 : ℝ) + 1) / m - 2 * Real.pi * (b.1 : ℝ) / m =
          2 * Real.pi * ((a.1 : ℝ) - (b.1 : ℝ) + 1) / m := by ring
      have hnum : (a.1 : ℝ) - (b.1 : ℝ) + 1 ≤ (m : ℝ) - (k : ℝ) := by linarith
      have hmul : 2 * Real.pi * ((a.1 : ℝ) - (b.1 : ℝ) + 1) / m ≤
          2 * Real.pi * ((m : ℝ) - (k : ℝ)) / m := by gcongr
      have heq : 2 * Real.pi * ((m : ℝ) - (k : ℝ)) / m =
          2 * Real.pi - 2 * Real.pi * (k : ℝ) / m := by field_simp [hm_pos.ne']
      linarith
    rw [abs_le]
    refine ⟨?_, h_side i j u v hu.2 hv.1 Int.le_natAbs⟩
    have hji_d : (j.1 : ℤ) - (i.1 : ℤ) ≤ (d : ℤ) := by
      dsimp [d]
      omega
    linarith [h_side j i v u hv.2 hu.1 hji_d]
  have hcos_lower : ∀ u v : ℝ,
      u ∈ Set.Icc (2 * Real.pi * (i.1 : ℝ) / m) (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / m) →
      v ∈ Set.Icc (2 * Real.pi * (j.1 : ℝ) / m) (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m) →
      (k : ℝ) / m ≤ Real.cos ((u - v) / 4) := by
    intro u v hu hv
    have habs := hxy_abs_le u v hu hv
    have harg0 : 0 ≤ Real.pi * (k : ℝ) / (2 * m) := by positivity [Real.pi_pos]
    have harg1 : Real.pi * (k : ℝ) / (2 * m) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk_le_m
      nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin harg0 harg1
    have hlhs : 2 / Real.pi * (Real.pi * (k : ℝ) / (2 * m)) = (k : ℝ) / m := by
      field_simp [Real.pi_ne_zero]
    have hcos_eq : Real.cos ((u - v) / 4) = Real.sin (Real.pi / 2 - |(u - v) / 4|) := by
      rw [Real.sin_pi_div_two_sub]
      rcases le_total 0 ((u - v) / 4) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg]
    have harg_le : Real.pi * (k : ℝ) / (2 * m) ≤ Real.pi / 2 - |(u - v) / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hdiv4 : |u - v| / 4 ≤ Real.pi / 2 - Real.pi * (k : ℝ) / (2 * m) := by
        have hstep : |u - v| / 4 ≤ (2 * Real.pi - 2 * Real.pi * (k : ℝ) / m) / 4 :=
          div_le_div_of_nonneg_right habs (by norm_num)
        have heq4 : (2 * Real.pi - 2 * Real.pi * (k : ℝ) / m) / 4 =
            Real.pi / 2 - Real.pi * (k : ℝ) / (2 * m) := by ring
        linarith
      linarith
    have hsin_mono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [abs_nonneg ((u - v) / 4)]) harg_le
    linarith
  set x₀ : ℝ := 2 * Real.pi * (i.1 : ℝ) / m
  set y₀ : ℝ := 2 * Real.pi * (j.1 : ℝ) / m
  have hx₀_mem : x₀ ∈ Set.Icc (2 * Real.pi * (i.1 : ℝ) / m)
      (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / m) := by
    refine ⟨le_rfl, ?_⟩
    dsimp [x₀]
    gcongr
    exact Nat.le_succ i.1
  have hy₀_mem : y₀ ∈ Set.Icc (2 * Real.pi * (j.1 : ℝ) / m)
      (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m) := by
    refine ⟨le_rfl, ?_⟩
    dsimp [y₀]
    gcongr
    exact Nat.le_succ j.1
  have hcell_sq : ∀ u v : ℝ,
      u ∈ Set.Icc (2 * Real.pi * (i.1 : ℝ) / m) (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / m) →
      v ∈ Set.Icc (2 * Real.pi * (j.1 : ℝ) / m) (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m) →
      u ∈ Set.Icc 0 (2 * Real.pi) ∧ v ∈ Set.Icc 0 (2 * Real.pi) ∧
        (u, v) ≠ (0, 2 * Real.pi) ∧ (u, v) ≠ (2 * Real.pi, 0) := by
    intro u v hu hv
    have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast i.2
    have hj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast j.2
    have hu_nonneg : 0 ≤ 2 * Real.pi * (i.1 : ℝ) / m := by positivity [Real.pi_pos]
    have hv_nonneg : 0 ≤ 2 * Real.pi * (j.1 : ℝ) / m := by positivity [Real.pi_pos]
    have hu_sq : u ∈ Set.Icc 0 (2 * Real.pi) := ⟨hu_nonneg.trans hu.1,
      hu.2.trans (by
        have : 2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) / m ≤ 2 * Real.pi * (m : ℝ) / m := by gcongr
        rwa [mul_div_cancel_right₀ _ hm_pos.ne'] at this)⟩
    have hv_sq : v ∈ Set.Icc 0 (2 * Real.pi) := ⟨hv_nonneg.trans hv.1,
      hv.2.trans (by
        have : 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / m ≤ 2 * Real.pi * (m : ℝ) / m := by gcongr
        rwa [mul_div_cancel_right₀ _ hm_pos.ne'] at this)⟩
    have habs := hxy_abs_le u v hu hv
    have hstrict : |u - v| < 2 * Real.pi := by
      have : 0 < 2 * Real.pi * (k : ℝ) / m := by positivity [Real.pi_pos]
      linarith
    refine ⟨hu_sq, hv_sq, ?_, ?_⟩
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos] at hstrict; linarith
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at hstrict; linarith
  have h_numA_bound : |1 - (x₀ + y₀) / (2 * Real.pi)| ≤ 2 * (k : ℝ) / m := by
    have hsum_eq : 1 - (x₀ + y₀) / (2 * Real.pi) = ((m : ℝ) - (i.1 : ℝ) - (j.1 : ℝ)) / m := by
      dsimp [x₀, y₀]
      field_simp [Real.pi_ne_zero, hm_pos.ne']
      ring
    rw [hsum_eq, abs_div, abs_of_pos hm_pos]
    gcongr
    rw [abs_le]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    have hi_le : (i.1 : ℝ) ≤ (m : ℝ) - 1 := by
      linarith [(show (i.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_pred_of_lt i.2)]
    have hj_le : (j.1 : ℝ) ≤ (m : ℝ) - 1 := by
      linarith [(show (j.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_pred_of_lt j.2)]
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    rcases le_total i.1 j.1 with hij' | hji'
    · have hji_d : (j.1 : ℝ) - (i.1 : ℝ) = (d : ℝ) := by
        have h1 : d = j.1 - i.1 := by dsimp [d]; omega
        rw [h1, Nat.cast_sub hij']
      constructor <;> linarith [show (0 : ℝ) ≤ i.1 by positivity]
    · have hij_d : (i.1 : ℝ) - (j.1 : ℝ) = (d : ℝ) := by
        have h1 : d = i.1 - j.1 := by dsimp [d]; omega
        rw [h1, Nat.cast_sub hji']
      constructor <;> linarith [show (0 : ℝ) ≤ j.1 by positivity]
  have hdx : |x - x₀| ≤ 2 * Real.pi / m := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have : x ≤ 2 * Real.pi * ((i.1 : ℝ) + 1) / m := by push_cast at hx; exact hx.2
    dsimp [x₀]
    have h1 : 2 * Real.pi * ((i.1 : ℝ) + 1) / m - 2 * Real.pi * (i.1 : ℝ) / m =
        2 * Real.pi / m := by ring
    linarith
  have hdy : |y - y₀| ≤ 2 * Real.pi / m := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have : y ≤ 2 * Real.pi * ((j.1 : ℝ) + 1) / m := by push_cast at hy; exact hy.2
    dsimp [y₀]
    have h1 : 2 * Real.pi * ((j.1 : ℝ) + 1) / m - 2 * Real.pi * (j.1 : ℝ) / m =
        2 * Real.pi / m := by ring
    linarith
  have hdxy : |(x - y) - (x₀ - y₀)| ≤ 4 * Real.pi / m := by
    rw [abs_le]
    rw [abs_le] at hdx hdy
    have h4 : 2 * Real.pi / m + 2 * Real.pi / m = 4 * Real.pi / m := by ring
    constructor <;> linarith
  have hA_diff : |erdosA x y - erdosA x₀ y₀| ≤ 5 / (k : ℝ) := by
    set N₁ := 1 - (x + y) / (2 * Real.pi)
    set N₀ := 1 - (x₀ + y₀) / (2 * Real.pi)
    set D₁ := 2 * Real.cos ((x - y) / 4)
    set D₀ := 2 * Real.cos ((x₀ - y₀) / 4)
    have h2k : 2 * (k : ℝ) / m = 2 * ((k : ℝ) / m) := by ring
    have hD₁ : 2 * (k : ℝ) / m ≤ D₁ := by
      dsimp [D₁]; have := hcos_lower x y hx hy; linarith [h2k]
    have hD₀ : 2 * (k : ℝ) / m ≤ D₀ := by
      dsimp [D₀]; have := hcos_lower x₀ y₀ hx₀_mem hy₀_mem; linarith [h2k]
    have hD_pos1 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁
    have hD_pos0 : 0 < D₀ := lt_of_lt_of_le (by positivity) hD₀
    have hN_diff : |N₁ - N₀| ≤ 2 / (m : ℝ) := by
      have heq : N₁ - N₀ = -((x - x₀) + (y - y₀)) / (2 * Real.pi) := by dsimp [N₁, N₀]; ring
      rw [heq, abs_div, abs_of_pos Real.two_pi_pos]
      have h4 : 2 * Real.pi / m + 2 * Real.pi / m = 4 * Real.pi / m := by ring
      have hnum : |-((x - x₀) + (y - y₀))| ≤ 4 * Real.pi / m := by
        rw [abs_neg]; exact (abs_add_le _ _).trans (by linarith [hdx, hdy, h4])
      calc |-((x - x₀) + (y - y₀))| / (2 * Real.pi)
          ≤ (4 * Real.pi / m) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right hnum Real.two_pi_pos.le
        _ = 2 / (m : ℝ) := by field_simp [Real.pi_ne_zero]; norm_num
    have hD_diff : |D₁ - D₀| ≤ 2 * Real.pi / m := by
      have hcos := Real.abs_cos_sub_cos_le ((x - y) / 4) ((x₀ - y₀) / 4)
      have harg : |(x - y) / 4 - (x₀ - y₀) / 4| ≤ Real.pi / m := by
        rw [show (x - y) / 4 - (x₀ - y₀) / 4 = ((x - y) - (x₀ - y₀)) / 4 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hdiv : |(x - y) - (x₀ - y₀)| / 4 ≤ (4 * Real.pi / m) / 4 :=
          div_le_div_of_nonneg_right hdxy (by norm_num)
        have heq : (4 * Real.pi / m) / 4 = Real.pi / m := by ring
        linarith
      have hle : |Real.cos ((x - y) / 4) - Real.cos ((x₀ - y₀) / 4)| ≤ Real.pi / m :=
        hcos.trans harg
      dsimp [D₁, D₀]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hle, show 2 * (Real.pi / m) = 2 * Real.pi / m by ring]
    have hsplit : erdosA x y - erdosA x₀ y₀ = (N₁ - N₀) / D₁ + N₀ * (D₀ - D₁) / (D₁ * D₀) := by
      rw [erdosA_def, erdosA_def]
      change N₁ / D₁ - N₀ / D₀ = (N₁ - N₀) / D₁ + N₀ * (D₀ - D₁) / (D₁ * D₀)
      field_simp [hD_pos1.ne', hD_pos0.ne']
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hD_pos1, abs_div, abs_mul, abs_of_pos (mul_pos hD_pos1 hD_pos0),
      abs_sub_comm D₀ D₁]
    have ht1 : |N₁ - N₀| / D₁ ≤ 1 / (k : ℝ) := by
      calc |N₁ - N₀| / D₁ ≤ (2 / (m : ℝ)) / (2 * (k : ℝ) / m) :=
            div_le_div₀ (by positivity) hN_diff (by positivity) hD₁
        _ = 1 / (k : ℝ) := by field_simp [hm_pos.ne', hk_real.ne']
    have ht2 : |N₀| * |D₁ - D₀| / (D₁ * D₀) ≤ 4 / (k : ℝ) := by
      have hnum_le : |N₀| * |D₁ - D₀| ≤ (2 * (k : ℝ) / m) * (2 * Real.pi / m) :=
        mul_le_mul h_numA_bound hD_diff (abs_nonneg _) (by positivity)
      have hden_ge : (2 * (k : ℝ) / m) * (2 * (k : ℝ) / m) ≤ D₁ * D₀ :=
        mul_le_mul hD₁ hD₀ (by positivity) (by positivity)
      calc |N₀| * |D₁ - D₀| / (D₁ * D₀)
          ≤ ((2 * (k : ℝ) / m) * (2 * Real.pi / m)) / ((2 * (k : ℝ) / m) * (2 * (k : ℝ) / m)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = Real.pi / (k : ℝ) := by field_simp [hm_pos.ne', hk_real.ne']
        _ ≤ 4 / (k : ℝ) := by gcongr; exact Real.pi_lt_four.le
    have hsum5 : 1 / (k : ℝ) + 4 / (k : ℝ) = 5 / (k : ℝ) := by ring
    linarith
  rcases hcell_sq x y hx hy with ⟨hx_sq, hy_sq, h0_xy, h1_xy⟩
  rcases hcell_sq x₀ y₀ hx₀_mem hy₀_mem with ⟨hx₀_sq, hy₀_sq, h0_x₀y₀, h1_x₀y₀⟩
  have hB_diff : |erdosB x y - erdosB x₀ y₀| ≤ 4 / (k : ℝ) := by
    have h_abs1 : |(x - y) / 4| ≤ Real.pi / 2 := by
      have habs : |x - y| ≤ 2 * Real.pi :=
        abs_le.mpr ⟨by linarith [hx_sq.1, hy_sq.2], by linarith [hx_sq.2, hy_sq.1]⟩
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_le_div_iff₀ (by norm_num) zero_lt_two]
      linarith
    have h_abs0 : |(x₀ - y₀) / 4| ≤ Real.pi / 2 := by
      have habs : |x₀ - y₀| ≤ 2 * Real.pi :=
        abs_le.mpr ⟨by linarith [hx₀_sq.1, hy₀_sq.2], by linarith [hx₀_sq.2, hy₀_sq.1]⟩
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_le_div_iff₀ (by norm_num) zero_lt_two]
      linarith
    have hsinc1 : 2 / Real.pi ≤ Real.sinc ((x - y) / 4) := by
      rw [← Real.sinc_pi_div_two]
      exact Real.sinc_le_sinc_of_abs_le (by rwa [abs_of_pos Real.pi_div_two_pos])
        (by rw [abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos])
    have hsinc0 : 2 / Real.pi ≤ Real.sinc ((x₀ - y₀) / 4) := by
      rw [← Real.sinc_pi_div_two]
      exact Real.sinc_le_sinc_of_abs_le (by rwa [abs_of_pos Real.pi_div_two_pos])
        (by rw [abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos])
    have hs1_pos : 0 < Real.sinc ((x - y) / 4) :=
      lt_of_lt_of_le (by positivity [Real.pi_pos]) hsinc1
    have hs0_pos : 0 < Real.sinc ((x₀ - y₀) / 4) :=
      lt_of_lt_of_le (by positivity [Real.pi_pos]) hsinc0
    have hsinc_lip := abs_sinc_sub_sinc_le (h_abs1.trans (by linarith [Real.pi_lt_four]))
      (h_abs0.trans (by linarith [Real.pi_lt_four]))
    have harg_diff : |(x - y) / 4 - (x₀ - y₀) / 4| ≤ Real.pi / m := by
      rw [show (x - y) / 4 - (x₀ - y₀) / 4 = ((x - y) - (x₀ - y₀)) / 4 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hdiv : |(x - y) - (x₀ - y₀)| / 4 ≤ (4 * Real.pi / m) / 4 :=
        div_le_div_of_nonneg_right hdxy (by norm_num)
      have heq : (4 * Real.pi / m) / 4 = Real.pi / m := by ring
      linarith
    rw [erdosB_def, erdosB_def]
    have hsplit : (1 / Real.pi) / Real.sinc ((x - y) / 4) -
        (1 / Real.pi) / Real.sinc ((x₀ - y₀) / 4) =
        (1 / Real.pi) * (Real.sinc ((x₀ - y₀) / 4) - Real.sinc ((x - y) / 4)) /
          (Real.sinc ((x - y) / 4) * Real.sinc ((x₀ - y₀) / 4)) := by
      field_simp [Real.pi_ne_zero, hs1_pos.ne', hs0_pos.ne']
    rw [hsplit, abs_div, abs_mul, abs_of_pos (by positivity [Real.pi_pos]),
      abs_of_pos (mul_pos hs1_pos hs0_pos), abs_sub_comm]
    have hnum_le : (1 / Real.pi) * |Real.sinc ((x - y) / 4) - Real.sinc ((x₀ - y₀) / 4)| ≤
        (1 / Real.pi) * (Real.pi / m) :=
      mul_le_mul_of_nonneg_left (hsinc_lip.trans harg_diff) (by positivity [Real.pi_pos])
    have hden_ge : (2 / Real.pi) * (2 / Real.pi) ≤
        Real.sinc ((x - y) / 4) * Real.sinc ((x₀ - y₀) / 4) :=
      mul_le_mul hsinc1 hsinc0 (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk_le_m
    have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    calc (1 / Real.pi) * |Real.sinc ((x - y) / 4) - Real.sinc ((x₀ - y₀) / 4)| /
          (Real.sinc ((x - y) / 4) * Real.sinc ((x₀ - y₀) / 4))
        ≤ ((1 / Real.pi) * (Real.pi / m)) / ((2 / Real.pi) * (2 / Real.pi)) :=
          div_le_div₀ (by positivity [Real.pi_pos]) hnum_le (by positivity [Real.pi_pos]) hden_ge
      _ = Real.pi ^ 2 / (4 * m) := by field_simp [Real.pi_ne_zero]; norm_num
      _ ≤ 16 / (4 * m) := div_le_div_of_nonneg_right hpi_sq (by positivity)
      _ = 4 / (m : ℝ) := by ring
      _ ≤ 4 / (k : ℝ) := div_le_div_of_nonneg_left (by norm_num) hk_real hkm
  set Z : ℂ := (erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)
  set Z₀ : ℂ := (erdosA x₀ y₀ : ℂ) + Complex.I * (erdosB x₀ y₀ : ℂ)
  set c : ℂ := (2 * Real.cos ((x - y) / 2) : ℂ)
  set c₀ : ℂ := (2 * Real.cos ((x₀ - y₀) / 2) : ℂ)
  have hZ_norm : ‖Z‖ ≤ 1 := by
    have hA := abs_erdosA_le_half hx_sq hy_sq h0_xy h1_xy
    have hxy_le : |x - y| ≤ 2 * Real.pi :=
      abs_le.mpr ⟨by linarith [hx_sq.1, hy_sq.2], by linarith [hx_sq.2, hy_sq.1]⟩
    have hB := abs_erdosB_le_half hxy_le
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hZ₀_norm : ‖Z₀‖ ≤ 1 := by
    have hA := abs_erdosA_le_half hx₀_sq hy₀_sq h0_x₀y₀ h1_x₀y₀
    have hxy₀_le : |x₀ - y₀| ≤ 2 * Real.pi :=
      abs_le.mpr ⟨by linarith [hx₀_sq.1, hy₀_sq.2], by linarith [hx₀_sq.2, hy₀_sq.1]⟩
    have hB := abs_erdosB_le_half hxy₀_le
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hZ_diff : ‖Z - Z₀‖ ≤ 9 / (k : ℝ) := by
    have heq : Z - Z₀ = ((erdosA x y - erdosA x₀ y₀ : ℝ) : ℂ) +
        Complex.I * ((erdosB x y - erdosB x₀ y₀ : ℝ) : ℂ) := by dsimp [Z, Z₀]; push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have h9 : 5 / (k : ℝ) + 4 / (k : ℝ) = 9 / (k : ℝ) := by ring
    linarith
  have hZsq_diff : ‖Z ^ 2 - Z₀ ^ 2‖ ≤ 18 / (k : ℝ) := by
    rw [show Z ^ 2 - Z₀ ^ 2 = (Z - Z₀) * (Z + Z₀) by ring, norm_mul]
    have hsum : ‖Z + Z₀‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    calc ‖Z - Z₀‖ * ‖Z + Z₀‖ ≤ (9 / (k : ℝ)) * 2 :=
          mul_le_mul hZ_diff hsum (norm_nonneg _) (by positivity)
      _ = 18 / (k : ℝ) := by ring
  have hc₀_norm : ‖c₀‖ ≤ 2 := by
    dsimp [c₀]
    rw [show (2 * Real.cos ((x₀ - y₀) / 2) : ℂ) =
        ((2 * Real.cos ((x₀ - y₀) / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one ((x₀ - y₀) / 2)]
  have hc_diff : ‖c - c₀‖ ≤ 16 / (k : ℝ) := by
    dsimp [c, c₀]
    rw [show (2 * Real.cos ((x - y) / 2) : ℂ) - (2 * Real.cos ((x₀ - y₀) / 2) : ℂ) =
        ((2 * (Real.cos ((x - y) / 2) - Real.cos ((x₀ - y₀) / 2)) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcos := Real.abs_cos_sub_cos_le ((x - y) / 2) ((x₀ - y₀) / 2)
    have harg : |(x - y) / 2 - (x₀ - y₀) / 2| ≤ 2 * Real.pi / m := by
      rw [show (x - y) / 2 - (x₀ - y₀) / 2 = ((x - y) - (x₀ - y₀)) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdiv : |(x - y) - (x₀ - y₀)| / 2 ≤ (4 * Real.pi / m) / 2 :=
        div_le_div_of_nonneg_right hdxy (by norm_num)
      have heq : (4 * Real.pi / m) / 2 = 2 * Real.pi / m := by ring
      linarith
    have hle : |Real.cos ((x - y) / 2) - Real.cos ((x₀ - y₀) / 2)| ≤ 2 * Real.pi / m :=
      hcos.trans harg
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk_le_m
    calc 2 * |Real.cos ((x - y) / 2) - Real.cos ((x₀ - y₀) / 2)|
        ≤ 2 * (2 * Real.pi / m) := by linarith [hle]
      _ ≤ 2 * (2 * 4 / (m : ℝ)) := by gcongr; exact Real.pi_lt_four.le
      _ = 16 / (m : ℝ) := by ring
      _ ≤ 16 / (k : ℝ) := div_le_div_of_nonneg_left (by norm_num) hk_real hkm
  rw [erdosSmoothIntegrand_def, erdosSmoothIntegrand_def]
  change ‖c * Z ^ 2 - c₀ * Z₀ ^ 2‖ ≤ 52 / (k : ℝ)
  rw [show c * Z ^ 2 - c₀ * Z₀ ^ 2 = (c - c₀) * Z ^ 2 + c₀ * (Z ^ 2 - Z₀ ^ 2) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow]
  have h1 : ‖c - c₀‖ * ‖Z‖ ^ 2 ≤ (16 / (k : ℝ)) * 1 :=
    mul_le_mul hc_diff (by nlinarith [norm_nonneg Z]) (by positivity) (by positivity)
  have h2 : ‖c₀‖ * ‖Z ^ 2 - Z₀ ^ 2‖ ≤ 2 * (18 / (k : ℝ)) :=
    mul_le_mul hc₀_norm hZsq_diff (norm_nonneg _) zero_le_two
  have h52 : (16 / (k : ℝ)) * 1 + 2 * (18 / (k : ℝ)) = 52 / (k : ℝ) := by ring
  linarith

private lemma measurable_erdosSmoothIntegrand :
    Measurable (fun p : ℝ × ℝ ↦ erdosSmoothIntegrand p.1 p.2) := by
  simp_rw [erdosSmoothIntegrand_def, erdosA_def, erdosB_def]
  fun_prop

private lemma intervalIntegrable_erdosSmoothIntegrand_right {x : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 (2 * Real.pi)) (hb : b ∈ Set.Icc 0 (2 * Real.pi)) (hab : a ≤ b) :
    IntervalIntegrable (fun y ↦ erdosSmoothIntegrand x y) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono' ?_ ?_
  · exact (measurable_erdosSmoothIntegrand.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact norm_erdosSmoothIntegrand_le_one_of_mem_Icc hx ⟨ha.1.trans hy.1.le, hy.2.trans hb.2⟩

private lemma intervalIntegrable_erdosSmoothIntegrand_outer {a b c d : ℝ}
    (ha : a ∈ Set.Icc 0 (2 * Real.pi)) (hb : b ∈ Set.Icc 0 (2 * Real.pi)) (hab : a ≤ b)
    (hc : c ∈ Set.Icc 0 (2 * Real.pi)) (hd : d ∈ Set.Icc 0 (2 * Real.pi)) (hcd : c ≤ d) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, erdosSmoothIntegrand x y)
      MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h_fin : volume (Set.Ioc a b ×ˢ Set.Ioc c d) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have h_int : IntegrableOn (fun p : ℝ × ℝ ↦ erdosSmoothIntegrand p.1 p.2)
      (Set.Ioc a b ×ˢ Set.Ioc c d) := by
    refine (integrableOn_const (C := (1 : ℝ)) h_fin.ne).mono'
      measurable_erdosSmoothIntegrand.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact norm_erdosSmoothIntegrand_le_one_of_mem_Icc
      ⟨ha.1.trans hp.1.1.le, hp.1.2.trans hb.2⟩ ⟨hc.1.trans hp.2.1.le, hp.2.2.trans hd.2⟩
  have hprod : Integrable (fun p : ℝ × ℝ ↦ erdosSmoothIntegrand p.1 p.2)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact h_int
  have hint : IntegrableOn (fun x ↦ ∫ y in Set.Ioc c d, erdosSmoothIntegrand x y) (Set.Ioc a b) :=
    hprod.integral_prod_left
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
  exact (intervalIntegral.integral_of_le hcd).symm

/-- Explicit $O(1 / m)$ convergence bound for the off-diagonal two-dimensional Riemann sum
approximating `erdosIntegral`. -/
theorem exists_riemannSum_erdosIntegrand_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 2 ≤ m →
      ‖(4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℂ) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            erdosIntegrand (2 * Real.pi * (i : ℕ) / m) (2 * Real.pi * (j : ℕ) / m)) -
        erdosIntegral‖ ≤ K / m := by
  classical
  refine ⟨844 * Real.pi ^ 2, by positivity, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  let pt : ℕ → ℝ := fun n ↦ 2 * Real.pi * (n : ℝ) / m
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hptm : pt m = 2 * Real.pi := by dsimp [pt]; field_simp [hm_pos.ne']
  have hpt_mono : ∀ {a b : ℕ}, a ≤ b → pt a ≤ pt b := fun hab ↦ by dsimp [pt]; gcongr
  have hpt_mem : ∀ {n : ℕ}, n ≤ m → pt n ∈ Set.Icc 0 (2 * Real.pi) := fun hn ↦
    ⟨by dsimp [pt]; positivity [Real.pi_pos], hptm ▸ hpt_mono hn⟩
  have hpt_diff : ∀ n : ℕ, pt (n + 1) - pt n = 2 * Real.pi / m := fun n ↦ by
    dsimp [pt]; push_cast; ring
  let cellInt : Fin m → Fin m → ℂ := fun i j ↦
    ∫ x in pt i.1..pt (i.1 + 1), ∫ y in pt j.1..pt (j.1 + 1), erdosSmoothIntegrand x y
  let cellApprox : Fin m → Fin m → ℂ := fun i j ↦
    (4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℂ) * erdosSmoothIntegrand (pt i.1) (pt j.1)
  have h_integral_decomp : erdosIntegral = ∑ i : Fin m, ∑ j : Fin m, cellInt i j := by
    rw [← integral_erdosSmoothIntegrand_eq, ← hpt0, ← hptm]
    have h_outer := intervalIntegral.sum_integral_adjacent_intervals (n := m)
      (f := fun x ↦ ∫ y in pt 0..pt m, erdosSmoothIntegrand x y) (a := pt) fun n hn ↦
      intervalIntegrable_erdosSmoothIntegrand_outer (hpt_mem (Nat.le_of_lt hn)) (hpt_mem hn)
        (hpt_mono (Nat.le_succ n)) (hpt_mem (Nat.zero_le m)) (hpt_mem le_rfl)
        (hpt_mono (Nat.zero_le m))
    rw [← h_outer, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_inner : ∀ x ∈ Set.uIcc (pt i.1) (pt (i.1 + 1)),
        (∫ y in pt 0..pt m, erdosSmoothIntegrand x y) =
          ∑ j : Fin m, ∫ y in pt j.1..pt (j.1 + 1), erdosSmoothIntegrand x y := by
      intro x hx
      rw [Set.uIcc_of_le (hpt_mono (Nat.le_succ i.1))] at hx
      have hx_sq : x ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨(hpt_mem (Nat.le_of_lt i.2)).1.trans hx.1, hx.2.trans (hpt_mem i.2).2⟩
      have h := intervalIntegral.sum_integral_adjacent_intervals (n := m)
        (f := fun y ↦ erdosSmoothIntegrand x y) (a := pt) fun k hk ↦
        intervalIntegrable_erdosSmoothIntegrand_right hx_sq (hpt_mem (Nat.le_of_lt hk))
          (hpt_mem hk) (hpt_mono (Nat.le_succ k))
      rw [← h, ← Fin.sum_univ_eq_sum_range]
    rw [intervalIntegral.integral_congr h_inner]
    have hsum_int : ∀ s : Finset (Fin m),
        IntervalIntegrable
            (fun x ↦ ∑ j ∈ s, ∫ y in pt j.1..pt (j.1 + 1), erdosSmoothIntegrand x y)
            MeasureTheory.volume (pt i.1) (pt (i.1 + 1)) ∧
          (∫ x in pt i.1..pt (i.1 + 1),
              ∑ j ∈ s, ∫ y in pt j.1..pt (j.1 + 1), erdosSmoothIntegrand x y) =
            ∑ j ∈ s, cellInt i j := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨intervalIntegrable_const, intervalIntegral.integral_zero⟩
      | @insert a s ha ih =>
        have ha_int := intervalIntegrable_erdosSmoothIntegrand_outer
          (hpt_mem (Nat.le_of_lt i.2)) (hpt_mem i.2) (hpt_mono (Nat.le_succ i.1))
          (hpt_mem (Nat.le_of_lt a.2)) (hpt_mem a.2) (hpt_mono (Nat.le_succ a.1))
        refine ⟨?_, ?_⟩
        · simpa only [Finset.sum_insert ha] using ha_int.add ih.1
        · simp only [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add ha_int ih.1, ih.2]
    exact (hsum_int Finset.univ).2
  have h_rsum_eq :
      (4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℂ) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            erdosIntegrand (2 * Real.pi * (i : ℕ) / m) (2 * Real.pi * (j : ℕ) / m)) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, cellApprox i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hpt_ne : pt i.1 ≠ pt j.1 := by
      dsimp [pt]; intro heq
      have hval : (i.1 : ℝ) = (j.1 : ℝ) := by
        field_simp [hm_pos.ne'] at heq
        exact heq
      exact hij (Fin.ext (by exact_mod_cast hval))
    have hpt_lt_2pi : ∀ n : Fin m, pt n.1 < 2 * Real.pi := fun n ↦ by
      dsimp [pt]; rw [div_lt_iff₀ hm_pos]
      have hn : (n.1 : ℝ) < m := by exact_mod_cast n.2
      nlinarith [Real.pi_pos]
    dsimp only [cellApprox]
    congr 1
    exact (erdosSmoothIntegrand_eq_erdosIntegrand
      (hpt_mem (Nat.le_of_lt i.2)) (hpt_mem (Nat.le_of_lt j.2)) hpt_ne
      (fun h ↦ (hpt_lt_2pi j).ne (Prod.mk.inj h).2)
      (fun h ↦ (hpt_lt_2pi i).ne (Prod.mk.inj h).1)).symm
  have h_diff_split :
      (4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℂ) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            erdosIntegrand (2 * Real.pi * (i : ℕ) / m) (2 * Real.pi * (j : ℕ) / m)) -
        erdosIntegral =
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (cellApprox i j - cellInt i j)) -
          (∑ i : Fin m, cellInt i i) := by
    rw [h_rsum_eq, h_integral_decomp]
    have hrow : ∀ i : Fin m,
        (∑ j ∈ Finset.univ.erase i, cellApprox i j) - (∑ j : Fin m, cellInt i j) =
          (∑ j ∈ Finset.univ.erase i, (cellApprox i j - cellInt i j)) - cellInt i i := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_sub_distrib]
      ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hrow, Finset.sum_sub_distrib]
  have h_cellInt_norm : ∀ i j : Fin m, ‖cellInt i j‖ ≤ 4 * Real.pi ^ 2 / (m : ℝ) ^ 2 := by
    intro i j
    have hi_le := hpt_mono (Nat.le_succ i.1)
    have hj_le := hpt_mono (Nat.le_succ j.1)
    dsimp only [cellInt]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.pi / m)
      fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hi_le] at hx
      have hx_sq : x ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨(hpt_mem (Nat.le_of_lt i.2)).1.trans hx.1.le, hx.2.trans (hpt_mem i.2).2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun y hy ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le hj_le] at hy
        exact norm_erdosSmoothIntegrand_le_one_of_mem_Icc hx_sq
          ⟨(hpt_mem (Nat.le_of_lt j.2)).1.trans hy.1.le, hy.2.trans (hpt_mem j.2).2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hj_le), hpt_diff j.1, one_mul]
    · rw [abs_of_nonneg (sub_nonneg.mpr hi_le), hpt_diff i.1]
      ring_nf; exact le_rfl
  have h_cellApprox_norm : ∀ i j : Fin m, ‖cellApprox i j‖ ≤ 4 * Real.pi ^ 2 / (m : ℝ) ^ 2 := by
    intro i j
    dsimp only [cellApprox]
    rw [norm_mul, show (4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℂ) =
        ((4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity [Real.pi_pos])]
    have hfn := norm_erdosSmoothIntegrand_le_one_of_mem_Icc
      (hpt_mem (Nat.le_of_lt i.2)) (hpt_mem (Nat.le_of_lt j.2))
    nlinarith [show 0 ≤ 4 * Real.pi ^ 2 / (m : ℝ) ^ 2 by positivity [Real.pi_pos]]
  have h_diag_sum : ‖∑ i : Fin m, cellInt i i‖ ≤ 4 * Real.pi ^ 2 / (m : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin m, ‖cellInt i i‖ ≤ ∑ _i : Fin m, (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ h_cellInt_norm i i
      _ = (m : ℝ) * (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) := by simp
      _ = 4 * Real.pi ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']
  have h_good_cell_norm : ∀ i j : Fin m, i ≠ j →
      (i.1, j.1) ≠ (0, m - 1) → (i.1, j.1) ≠ (m - 1, 0) →
      ‖cellApprox i j - cellInt i j‖ ≤
        (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) *
          (52 / ((m - 1 - Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ)) := by
    intro i j hij h0 h1
    have hi_le := hpt_mono (Nat.le_succ i.1)
    have hj_le := hpt_mono (Nat.le_succ j.1)
    have hconst_int :
        cellApprox i j =
          ∫ _x in pt i.1..pt (i.1 + 1),
            ∫ _y in pt j.1..pt (j.1 + 1), erdosSmoothIntegrand (pt i.1) (pt j.1) := by
      simp only [intervalIntegral.integral_const, Complex.real_smul, hpt_diff, cellApprox]
      push_cast; ring
    rw [hconst_int]
    dsimp only [cellInt]
    rw [← intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_erdosSmoothIntegrand_outer (hpt_mem (Nat.le_of_lt i.2)) (hpt_mem i.2)
        hi_le (hpt_mem (Nat.le_of_lt j.2)) (hpt_mem j.2) hj_le)]
    set k_val : ℝ := ((m - 1 - Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (52 / k_val) * (2 * Real.pi / m)) fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hi_le] at hx
      have hx_icc : x ∈ Set.Icc (pt i.1) (pt (i.1 + 1)) := Ioc_subset_Icc_self hx
      have hx_sq : x ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨(hpt_mem (Nat.le_of_lt i.2)).1.trans hx_icc.1, hx_icc.2.trans (hpt_mem i.2).2⟩
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_erdosSmoothIntegrand_right hx_sq (hpt_mem (Nat.le_of_lt j.2))
          (hpt_mem j.2) hj_le)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 52 / k_val)
        fun y hy ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le hj_le] at hy
        rw [norm_sub_rev]
        dsimp only [pt, k_val] at hx_icc ⊢
        exact smoothIntegrand_cell_oscillation hm hij h0 h1 hx_icc (Ioc_subset_Icc_self hy)
      · rw [abs_of_nonneg (sub_nonneg.mpr hj_le), hpt_diff j.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hi_le), hpt_diff i.1]
      dsimp only [k_val]
      ring_nf; exact le_rfl
  let offPairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  have hoff_eq :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (cellApprox i j - cellInt i j)) =
        ∑ p ∈ offPairs, (cellApprox p.1 p.2 - cellInt p.1 p.2) := by
    dsimp only [offPairs]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [ne_comm (a := i)]
    rw [← Finset.sum_filter, Finset.filter_ne']
  let badPred : Fin m × Fin m → Prop := fun p ↦
    (p.1.1, p.2.1) = (0, m - 1) ∨ (p.1.1, p.2.1) = (m - 1, 0)
  let badPairs : Finset (Fin m × Fin m) := offPairs.filter badPred
  let goodPairs : Finset (Fin m × Fin m) := offPairs.filter (fun p ↦ ¬badPred p)
  have hbad_card : badPairs.card ≤ 2 := by
    have hsub : badPairs ⊆ ({(⟨0, by omega⟩, ⟨m - 1, by omega⟩),
        (⟨m - 1, by omega⟩, ⟨0, by omega⟩)} : Finset (Fin m × Fin m)) := by
      intro ⟨a, b⟩ hp
      simp only [badPairs, offPairs, badPred, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Fin.ext_iff] at hp ⊢
      rcases hp.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; exact ⟨ha, hb⟩
      · right; exact ⟨ha, hb⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hbad_sum :
      ‖∑ p ∈ badPairs, (cellApprox p.1 p.2 - cellInt p.1 p.2)‖ ≤ 8 * Real.pi ^ 2 / (m : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ badPairs,
        ‖cellApprox p.1 p.2 - cellInt p.1 p.2‖ ≤ 8 * Real.pi ^ 2 / (m : ℝ) ^ 2 := fun p _ ↦ by
      have h1 := h_cellApprox_norm p.1 p.2
      have h2 := h_cellInt_norm p.1 p.2
      have h8 : 4 * Real.pi ^ 2 / (m : ℝ) ^ 2 + 4 * Real.pi ^ 2 / (m : ℝ) ^ 2 =
          8 * Real.pi ^ 2 / (m : ℝ) ^ 2 := by ring
      exact (norm_sub_le _ _).trans (by linarith [h1, h2, h8])
    have hcard_r : (badPairs.card : ℝ) ≤ 2 := by exact_mod_cast hbad_card
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    calc ∑ p ∈ badPairs, ‖cellApprox p.1 p.2 - cellInt p.1 p.2‖
        ≤ ∑ _p ∈ badPairs, (8 * Real.pi ^ 2 / (m : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (badPairs.card : ℝ) * (8 * Real.pi ^ 2 / (m : ℝ) ^ 2) := by simp
      _ ≤ 2 * (8 * Real.pi ^ 2 / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity [Real.pi_pos])
      _ ≤ (m : ℝ) * (8 * Real.pi ^ 2 / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hm2 (by positivity [Real.pi_pos])
      _ = 8 * Real.pi ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']
  let kOf : Fin m × Fin m → ℕ := fun p ↦ m - 1 - Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ))
  have hkOf_mem : ∀ p ∈ goodPairs, kOf p ∈ Finset.Icc 1 (m - 2) := by
    intro p hp
    simp only [goodPairs, offPairs, badPred, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, not_or] at hp
    have hij : p.1.1 ≠ p.2.1 := Fin.val_ne_of_ne hp.1
    have hi_lt : p.1.1 ≤ m - 1 := Nat.le_pred_of_lt p.1.2
    have hj_lt : p.2.1 ≤ m - 1 := Nat.le_pred_of_lt p.2.2
    have hd_pos : 1 ≤ Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ)) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hij))
    have hd_lt : Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ)) < m - 1 := by
      have hd_le : Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ)) ≤ m - 1 := by omega
      refine lt_of_le_of_ne hd_le fun heq ↦ ?_
      have : (p.1.1 = 0 ∧ p.2.1 = m - 1) ∨ (p.1.1 = m - 1 ∧ p.2.1 = 0) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp.2.1 (Prod.ext h1 h2)
      · exact hp.2.2 (Prod.ext h1 h2)
    rw [Finset.mem_Icc]
    dsimp [kOf]
    omega
  have hfiber_card : ∀ k ∈ Finset.Icc 1 (m - 2),
      (goodPairs.filter fun p ↦ kOf p = k).card ≤ 4 * k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let d := m - 1 - k
    let S₁ : Finset (Fin m × Fin m) := (Finset.range (k + 1)).attach.image fun a ↦
      (⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩,
       ⟨a.1 + d, by have := Finset.mem_range.mp a.2; omega⟩)
    let S₂ : Finset (Fin m × Fin m) := (Finset.range (k + 1)).attach.image fun b ↦
      (⟨b.1 + d, by have := Finset.mem_range.mp b.2; omega⟩,
       ⟨b.1, by have := Finset.mem_range.mp b.2; omega⟩)
    have hsub : goodPairs.filter (fun p ↦ kOf p = k) ⊆ S₁ ∪ S₂ := by
      intro p hp
      simp only [Finset.mem_filter, goodPairs, offPairs, Finset.mem_product,
        Finset.mem_univ, true_and] at hp
      have hp_k := hp.2
      dsimp [kOf] at hp_k
      have hi_lt : p.1.1 ≤ m - 1 := Nat.le_pred_of_lt p.1.2
      have hj_lt : p.2.1 ≤ m - 1 := Nat.le_pred_of_lt p.2.2
      rw [Finset.mem_union]
      by_cases hle : p.1.1 ≤ p.2.1
      · left
        rw [Finset.mem_image]
        refine ⟨⟨p.1.1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
        ext <;> simp [d]; omega
      · right
        rw [Finset.mem_image]
        refine ⟨⟨p.2.1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
        ext <;> simp [d]; omega
    have hcard_u : (S₁ ∪ S₂).card ≤ (k + 1) + (k + 1) := by
      refine (Finset.card_union_le _ _).trans ?_
      have hc1 : S₁.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
      have hc2 : S₂.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
      omega
    have hle := (Finset.card_le_card hsub).trans hcard_u
    omega
  have hgood_sum :
      ‖∑ p ∈ goodPairs, (cellApprox p.1 p.2 - cellInt p.1 p.2)‖ ≤
        832 * Real.pi ^ 2 / (m : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ goodPairs,
        ‖cellApprox p.1 p.2 - cellInt p.1 p.2‖ ≤
          (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) * (52 / (kOf p : ℝ)) := by
      intro p hp
      simp only [goodPairs, offPairs, badPred, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, not_or] at hp
      exact h_good_cell_norm p.1 p.2 hp.1 hp.2.1 hp.2.2
    calc ∑ p ∈ goodPairs, ‖cellApprox p.1 p.2 - cellInt p.1 p.2‖
        ≤ ∑ p ∈ goodPairs, (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) * (52 / (kOf p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) * ∑ p ∈ goodPairs, (52 / (kOf p : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) *
            ∑ k ∈ Finset.Icc 1 (m - 2), ∑ p ∈ goodPairs with kOf p = k, (52 / (kOf p : ℝ)) := by
          congr 1; exact (Finset.sum_fiberwise_of_maps_to hkOf_mem _).symm
      _ ≤ (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) *
            ∑ k ∈ Finset.Icc 1 (m - 2), (4 * (k : ℝ)) * (52 / (k : ℝ)) := by
          gcongr with k hk
          have hk_pos : (0 : ℝ) < k := by rw [Finset.mem_Icc] at hk; exact_mod_cast hk.1
          have hinner :
              (∑ p ∈ goodPairs with kOf p = k, (52 / (kOf p : ℝ))) =
                ((goodPairs.filter fun p ↦ kOf p = k).card : ℝ) * (52 / (k : ℝ)) := by
            have hcongr :
                (∑ p ∈ goodPairs with kOf p = k, (52 / (kOf p : ℝ))) =
                  ∑ _p ∈ goodPairs.filter (fun p ↦ kOf p = k), (52 / (k : ℝ)) :=
              Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hinner]
          have hcard_r : ((goodPairs.filter fun p ↦ kOf p = k).card : ℝ) ≤ 4 * (k : ℝ) := by
            exact_mod_cast hfiber_card k hk
          exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ ≤ (4 * Real.pi ^ 2 / (m : ℝ) ^ 2) * (208 * (m : ℝ)) := by
          gcongr
          have hterm_eq : ∀ k ∈ Finset.Icc 1 (m - 2), (4 * (k : ℝ)) * (52 / (k : ℝ)) = 208 := by
            intro k hk
            have hk_pos : (0 : ℝ) < k := by rw [Finset.mem_Icc] at hk; exact_mod_cast hk.1
            field_simp [hk_pos.ne']; norm_num
          rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard_le : ((m - 2 + 1 - 1 : ℕ) : ℝ) ≤ m := by
            exact_mod_cast (by omega : m - 2 + 1 - 1 ≤ m)
          nlinarith
      _ = 832 * Real.pi ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  rw [h_diff_split]
  refine (norm_sub_le _ _).trans ?_
  rw [hoff_eq]
  have hsplit_sum := Finset.sum_filter_add_sum_filter_not offPairs badPred
    (fun p ↦ cellApprox p.1 p.2 - cellInt p.1 p.2)
  rw [← hsplit_sum]
  have hbad_sum' :
      ‖∑ x ∈ offPairs with badPred x, (cellApprox x.1 x.2 - cellInt x.1 x.2)‖ ≤
        8 * Real.pi ^ 2 / (m : ℝ) := hbad_sum
  have hgood_sum' :
      ‖∑ x ∈ offPairs with ¬badPred x, (cellApprox x.1 x.2 - cellInt x.1 x.2)‖ ≤
        832 * Real.pi ^ 2 / (m : ℝ) := hgood_sum
  calc ‖(∑ x ∈ offPairs with badPred x, (cellApprox x.1 x.2 - cellInt x.1 x.2)) +
          ∑ x ∈ offPairs with ¬badPred x, (cellApprox x.1 x.2 - cellInt x.1 x.2)‖ +
        ‖∑ i : Fin m, cellInt i i‖
      ≤ (‖∑ x ∈ offPairs with badPred x, (cellApprox x.1 x.2 - cellInt x.1 x.2)‖ +
          ‖∑ x ∈ offPairs with ¬badPred x, (cellApprox x.1 x.2 - cellInt x.1 x.2)‖) +
          ‖∑ i : Fin m, cellInt i i‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (8 * Real.pi ^ 2 / (m : ℝ) + 832 * Real.pi ^ 2 / (m : ℝ)) +
          4 * Real.pi ^ 2 / (m : ℝ) := by gcongr
    _ = 844 * Real.pi ^ 2 / (m : ℝ) := by ring

end Papers.arxiv_2512_14251

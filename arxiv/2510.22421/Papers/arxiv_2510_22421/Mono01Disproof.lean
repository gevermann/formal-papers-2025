module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2510_22421.EquivFormulation
import Papers.arxiv_2510_22421.TechLemmas

/-!
# Counterexample to Theorem 3.7 Proof Step Bound (`arXiv:2510.22421`)

Formalizes a concrete counterexample to the intermediate step-size lower bound displayed in the
proof of Theorem 3.7 (`main.tex` line 1830) of Sayantan Choudhury and Nicolas Loizou,
*Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`), where
the exponent `2 ^ (-3 * α / 2)` is mistyped as `2 ^ (-3 / 2)`.

## Main declarations

- `Papers.arxiv_2510_22421.mono_alpha01_step_bound_disproof`: refutes
  `1 / claimedMono01Denom α L₀ L₁ ‖x₀ - xStar‖ ≤ stepMono01 F α L₀ L₁ x₀` on `E = ℝ` with
  `α = 1 / 10`, `L₀ = 0`, `L₁ = 1`, `F(y) = (9 / 10) ^ (10 / 9) * |y| ^ (1 / 9) * y`, `x_* = 0`,
  `x₀ = 1`.

## Source correspondence

- Appendix D.3 proof line 1830 (`main.tex`): `mono_alpha01_step_bound_disproof`.

## Formalization Notes

See `README.md#formalization-notes` and `Monotone.lean`: proof line 1830 omits `α` in
`2 ^ (-3 * α / 2)`; the
repaired theorem `mono_alpha01_rate` holds for all `α ∈ (0, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter Set
open scoped InnerProductSpace Topology

section Mono01Disproof

private lemma rpow_inv_le_one_add_div {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (1 / (k : ℝ)) ≤ 1 + 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ k := by
    have hge : (-2 : ℝ) ≤ 1 / (k : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have hb := one_add_mul_le_pow hge k
    have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
    linarith
  have hpow := Real.rpow_le_rpow (by norm_num) h1 (by positivity : 0 ≤ 1 / (k : ℝ))
  rw [← Real.rpow_natCast (1 + 1 / (k : ℝ)) k, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hpow
  exact hpow

private lemma three_rpow_inv_hundred_le : (3 : ℝ) ^ (1 / 100 : ℝ) ≤ 51 / 50 := by
  have h1 : (3 : ℝ) ≤ ((51 / 50 : ℝ)) ^ (100 : ℕ) := by
    have hb := one_add_mul_le_pow (a := (1 / 50 : ℝ)) (by norm_num) 100
    rw [show (1 + (1 / 50 : ℝ)) = 51 / 50 by norm_num] at hb
    linarith
  have hpow := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rw [← Real.rpow_natCast (51 / 50 : ℝ) 100, ← Real.rpow_mul (by norm_num)] at hpow
  norm_num at hpow
  exact hpow

private lemma three_rpow_inv_ten_le : (3 : ℝ) ^ (1 / 10 : ℝ) ≤ 6 / 5 := by
  have h1 : (3 : ℝ) ≤ ((6 / 5 : ℝ)) ^ (10 : ℕ) := by
    have hb := one_add_mul_le_pow (a := (1 / 5 : ℝ)) (by norm_num) 10
    rw [show (1 + (1 / 5 : ℝ)) = 6 / 5 by norm_num] at hb
    linarith
  have hpow := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [← Real.rpow_natCast (6 / 5 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at hpow
  norm_num at hpow
  exact hpow

/-- **Counterexample to Theorem 3.7 proof line 1830 (`main.tex`)**: on `E = ℝ` with `α = 1 / 10`,
`L₀ = 0`, `L₁ = 1`, `F(y) = (9 / 10) ^ (10 / 9) * |y| ^ (1 / 9) * y`, `x_* = 0`, `x₀ = 1`,
`F` is monotone and `(1/10)`-symmetric `(0, 1)`-Lipschitz with `F(0) = 0`, yet
`stepMono01 F (1 / 10) 0 1 1 < 1 / claimedMono01Denom (1 / 10) 0 1 1`. -/
theorem mono_alpha01_step_bound_disproof :
    ∃ (α L₀ L₁ : ℝ) (F : ℝ → ℝ) (xStar x₀ : ℝ),
      IsAlphaSymL0L1 α L₀ L₁ F ∧ 0 < α ∧ α < 1 ∧
      IsMonotoneOperator F ∧ F xStar = 0 ∧
      stepMono01 F α L₀ L₁ x₀ <
        1 / claimedMono01Denom α L₀ L₁ ‖x₀ - xStar‖ := by
  let α : ℝ := 1 / 10
  let p : ℝ := 10 / 9
  let c : ℝ := (9 / 10 : ℝ) ^ p
  let F : ℝ → ℝ := fun y ↦ c * (‖y‖ ^ (p - 1) * y)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hp_gt1 : 1 < p := by norm_num [p]
  have hp_sub : p - 1 = 1 / 9 := by norm_num [p]
  have hC1 : ContDiff ℝ 1 F := by
    have hcore : ContDiff ℝ 1 (fun y : ℝ ↦ ‖y‖ ^ (p - 1) • y) := contDiff_rpow_smul_self hp_gt1
    exact contDiff_const.mul hcore
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (c * (10 / 9) * |x| ^ (1 / 9 : ℝ)) x := by
    intro x
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hev : F =ᶠ[𝓝 x] fun y : ℝ ↦ -(c * (-y) ^ (10 / 9 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hx_neg] with y (hy : y < 0)
        have hyn : 0 < -y := neg_pos.mpr hy
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_neg hy, hp_sub]
        calc c * ((-y) ^ (1 / 9 : ℝ) * y)
            = -(c * ((-y) ^ (1 / 9 : ℝ) * (-y) ^ (1 : ℝ))) := by
              rw [Real.rpow_one]; ring
          _ = -(c * (-y) ^ (1 / 9 + 1 : ℝ)) := by rw [← Real.rpow_add hyn]
          _ = -(c * (-y) ^ (10 / 9 : ℝ)) := by norm_num
      have hneg_pos : -x ≠ 0 := neg_ne_zero.mpr hx_neg.ne
      have hpow := (Real.hasDerivAt_rpow_const (p := (10 / 9 : ℝ)) (Or.inl hneg_pos)).comp x
        (hasDerivAt_id x).neg
      have hmul := (hpow.const_mul c).neg
      refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hx_neg]
      norm_num [p]
      ring
    · have h0 : HasDerivAt F 0 (0 : ℝ) := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hev : (fun t : ℝ ↦ t⁻¹ • (F (0 + t) - F 0)) =ᶠ[𝓝[≠] 0]
            fun t : ℝ ↦ c * |t| ^ (1 / 9 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          simp only [F, zero_add, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, hp_sub]
          calc t⁻¹ * (c * (|t| ^ (1 / 9 : ℝ) * t))
              = (t⁻¹ * t) * (c * |t| ^ (1 / 9 : ℝ)) := by ring
            _ = c * |t| ^ (1 / 9 : ℝ) := by rw [inv_mul_cancel₀ ht, one_mul]
        have hlim : Tendsto (fun t : ℝ ↦ c * |t| ^ (1 / 9 : ℝ)) (𝓝 0) (𝓝 0) := by
          have h1 : Tendsto (fun s : ℝ ↦ c * s ^ (1 / 9 : ℝ)) (𝓝 0)
              (𝓝 (c * (0 : ℝ) ^ (1 / 9 : ℝ))) :=
            tendsto_const_nhds.mul ((Real.continuous_rpow_const (by norm_num)).tendsto 0)
          rw [Real.zero_rpow (by norm_num), mul_zero] at h1
          exact h1.comp (by simpa using continuous_abs.tendsto (0 : ℝ))
        exact (hlim.mono_left nhdsWithin_le_nhds).congr' hev.symm
      simpa using h0
    · have hev : F =ᶠ[𝓝 x] fun y : ℝ ↦ c * y ^ (10 / 9 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y (hy : 0 < y)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_pos hy, hp_sub]
        calc c * (y ^ (1 / 9 : ℝ) * y)
            = c * (y ^ (1 / 9 : ℝ) * y ^ (1 : ℝ)) := by rw [Real.rpow_one]
          _ = c * y ^ (1 / 9 + 1 : ℝ) := by rw [← Real.rpow_add hy]
          _ = c * y ^ (10 / 9 : ℝ) := by norm_num
      have hpow := Real.hasDerivAt_rpow_const (p := (10 / 9 : ℝ)) (Or.inl hx_pos.ne')
      have hmul := hpow.const_mul c
      refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hx_pos]
      norm_num [p]
      ring
  have hF_lip : IsAlphaSymL0L1 α 0 1 F := by
    rw [isAlphaSymL0L1_iff_norm_fderiv_le hC1]
    refine ⟨by norm_num [α], by norm_num [α], le_rfl, zero_le_one, fun x ↦ ?_⟩
    have hfd : fderiv ℝ F x =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (c * (10 / 9) * |x| ^ (1 / 9 : ℝ)) :=
      (hF_deriv x).hasFDerivAt.fderiv
    have hop : ‖fderiv ℝ F x‖ ≤ c * (10 / 9) * |x| ^ (1 / 9 : ℝ) := by
      rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
        smul_eq_mul, Real.norm_eq_abs, abs_mul]
      have hc1 : |c| = c := abs_of_pos hc_pos
      have hc2 : |(10 / 9 : ℝ)| = 10 / 9 := by norm_num
      have hc3 : |(|x| ^ (1 / 9 : ℝ))| = |x| ^ (1 / 9 : ℝ) :=
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
      rw [hc1, hc2, hc3]
      exact le_of_eq (by ring)
    have hrhs : 0 + 1 * ‖F x‖ ^ α = c * (10 / 9) * |x| ^ (1 / 9 : ℝ) := by
      have hFx_norm : ‖F x‖ = c * |x| ^ (10 / 9 : ℝ) := by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos, Real.norm_eq_abs, hp_sub, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · have hx_pos : 0 < |x| := abs_pos.mpr hx
          rw [show (10 / 9 : ℝ) = 1 / 9 + 1 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]
      have hpow_c : c ^ α = c * (10 / 9) := by
        dsimp only [c, α, p]
        rw [← Real.rpow_mul (by norm_num)]
        have h910 : (9 / 10 : ℝ) ^ (10 / 9 : ℝ) * (10 / 9 : ℝ) =
            (9 / 10 : ℝ) ^ (1 / 9 : ℝ) := by
          have hexp : (9 / 10 : ℝ) ^ (10 / 9 : ℝ) =
              (9 / 10 : ℝ) ^ (1 : ℝ) * (9 / 10 : ℝ) ^ (1 / 9 : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1; norm_num
          rw [hexp, Real.rpow_one]
          ring
        rw [h910]
        congr 1; norm_num
      have hexp : (10 / 9 : ℝ) * α = 1 / 9 := by norm_num [α]
      rw [zero_add, one_mul, hFx_norm, Real.mul_rpow hc_pos.le (Real.rpow_nonneg (abs_nonneg x) _),
        ← Real.rpow_mul (abs_nonneg x), hpow_c, hexp]
    exact hop.trans_eq hrhs.symm
  have hmono : IsMonotoneOperator F := by
    have hg_mono : Monotone (fun y : ℝ ↦ |y| ^ (1 / 9 : ℝ) * y) := by
      intro a b hab
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · have hpow : |a| ^ (1 / 9 : ℝ) ≤ |b| ^ (1 / 9 : ℝ) := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
          exact Real.rpow_le_rpow ha hab (by norm_num)
        exact mul_le_mul hpow hab ha (Real.rpow_nonneg (abs_nonneg b) _)
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        simp [ha0, hb0]
      · have h1 : |a| ^ (1 / 9 : ℝ) * a ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) ha
        have h2 : 0 ≤ |b| ^ (1 / 9 : ℝ) * b :=
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hb
        exact h1.trans h2
      · have hneg : -b ≤ -a := neg_le_neg hab
        have hpow : (-b) ^ (1 / 9 : ℝ) ≤ (-a) ^ (1 / 9 : ℝ) :=
          Real.rpow_le_rpow (neg_nonneg.mpr hb) hneg (by norm_num)
        have hprod : (-b) ^ (1 / 9 : ℝ) * (-b) ≤ (-a) ^ (1 / 9 : ℝ) * (-a) :=
          mul_le_mul hpow hneg (neg_nonneg.mpr hb) (Real.rpow_nonneg (neg_nonneg.mpr ha) _)
        dsimp only
        rw [abs_of_nonpos ha, abs_of_nonpos hb]
        linarith
    intro a b
    rw [RCLike.inner_apply, conj_trivial]
    have hF_mono : Monotone F := fun u v huv ↦ by
      dsimp only [F]; rw [hp_sub]
      exact mul_le_mul_of_nonneg_left (hg_mono huv) hc_pos.le
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr (hF_mono hab))
    · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (hF_mono hba))
  have hF0 : F 0 = 0 := by simp [F, show p - 1 ≠ 0 by linarith]
  refine ⟨α, 0, 1, F, 0, 1, hF_lip, by norm_num [α], by norm_num [α], hmono, hF0, ?_⟩
  have hnorm1 : ‖(1 : ℝ) - 0‖ = 1 := by simp
  have hF1_norm : ‖F 1‖ = c := by simp [F, hc_pos.le]
  have hK0 : propK0 α 0 = 0 := by simp [propK0_def]
  have hK1 : propK1 α 1 = (2 : ℝ) ^ (1 / 90 : ℝ) := by
    rw [propK1_def, one_mul]
    congr 1; norm_num [α]
  have hK2 : propK2 α 1 = (2 : ℝ) ^ (1 / 90 : ℝ) * (3 : ℝ) ^ (1 / 10 : ℝ) *
      (9 / 10 : ℝ) ^ (1 / 9 : ℝ) := by
    rw [propK2_def, Real.one_rpow, one_mul]
    congr 2 <;> norm_num [α]
  have hK2_910 : propK2 α 1 ^ (1 - α) =
      (2 : ℝ) ^ (1 / 100 : ℝ) * (3 : ℝ) ^ (9 / 100 : ℝ) * (9 / 10 : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hK2, show (1 - α : ℝ) = 9 / 10 by norm_num [α]]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hM : alphaNormBound α 0 1 1 =
      (2 : ℝ) ^ (1 / 900 : ℝ) * (3 : ℝ) ^ (1 / 100 : ℝ) * (9 / 10 : ℝ) ^ (1 / 90 : ℝ) := by
    rw [alphaNormBound_def, hK0, Real.one_rpow, mul_one, zero_add, hK2,
      show α = (1 / 10 : ℝ) from rfl]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hK1_ge : 1 ≤ propK1 α 1 := by
    rw [hK1]
    exact Real.one_le_rpow one_le_two (by norm_num)
  have hK1_le : propK1 α 1 ≤ 91 / 90 := by
    rw [hK1]
    exact (rpow_inv_le_one_add_div (k := 90) (by norm_num)).trans_eq (by norm_num)
  have hK2_910_ge : (9 / 10 : ℝ) ≤ propK2 α 1 ^ (1 - α) := by
    rw [hK2_910]
    have h1 : 1 ≤ (2 : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
    have h2 : 1 ≤ (3 : ℝ) ^ (9 / 100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h3 : (9 / 10 : ℝ) ≤ (9 / 10 : ℝ) ^ (1 / 10 : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by norm_num : (1 / 10 : ℝ) ≤ 1)
    have h12 : 1 ≤ (2 : ℝ) ^ (1 / 100 : ℝ) * (3 : ℝ) ^ (9 / 100 : ℝ) := by nlinarith
    have h123 := mul_le_mul h12 h3 (by norm_num) (by positivity)
    linarith
  have hK2_910_le : propK2 α 1 ^ (1 - α) ≤ 606 / 500 := by
    rw [hK2_910]
    have h1 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 101 / 100 :=
      (rpow_inv_le_one_add_div (k := 100) (by norm_num)).trans_eq (by norm_num)
    have h2 : (3 : ℝ) ^ (9 / 100 : ℝ) ≤ 6 / 5 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (9 / 100 : ℝ) ≤ 1 / 10)).trans
        three_rpow_inv_ten_le
    have h3 : (9 / 10 : ℝ) ^ (1 / 10 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h12 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    have h123 := mul_le_mul h12 h3 (by positivity) (by norm_num)
    linarith
  have hM_le : alphaNormBound α 0 1 1 ≤ 901 / 900 * (51 / 50) := by
    rw [hM]
    have h1 : (2 : ℝ) ^ (1 / 900 : ℝ) ≤ 901 / 900 :=
      (rpow_inv_le_one_add_div (k := 900) (by norm_num)).trans_eq (by norm_num)
    have h2 : (3 : ℝ) ^ (1 / 100 : ℝ) ≤ 51 / 50 := three_rpow_inv_hundred_le
    have h3 : (9 / 10 : ℝ) ^ (1 / 90 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h12 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    have h123 := mul_le_mul h12 h3 (by positivity) (by norm_num)
    linarith
  have hF1_pow_ge : (9 / 10 : ℝ) ≤ ‖F 1‖ ^ α := by
    rw [hF1_norm]
    dsimp only [c, α, p]
    rw [← Real.rpow_mul (by norm_num)]
    have hexp : (10 / 9 : ℝ) * (1 / 10) = 1 / 9 := by norm_num
    rw [hexp]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by norm_num : (1 / 9 : ℝ) ≤ 1)
  have h2_32 : 2 * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
    calc 2 * Real.sqrt 2 = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  have h2n32_le : (2 : ℝ) ^ (-(3 : ℝ) / 2) ≤ 5 / 14 := by
    have hpow : (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
      rw [show (-(3 : ℝ) / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg two_pos.le,
        ← one_div, h2_32]
    have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hpow, div_le_iff₀ (by positivity)]
    linarith
  have h2n320_ge : (5 / 6 : ℝ) ≤ (2 : ℝ) ^ (-3 * α / 2) := by
    have hpow : (2 : ℝ) ^ (-3 * α / 2) = 1 / (2 : ℝ) ^ (3 * α / 2) := by
      rw [show (-3 * α / 2 : ℝ) = -(3 * α / 2) by ring, Real.rpow_neg two_pos.le, one_div]
    have hpos : (2 : ℝ) ^ (3 * α / 2) ≤ 6 / 5 := by
      have h1 : (2 : ℝ) ^ (3 * α / 2) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [α])
      have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 / 5 := by
        have h4 : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ (4 : ℕ) := by norm_num
        have hr := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (6 / 5 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hr
        norm_num at hr
        exact hr
      exact h1.trans h2
    rw [hpow, le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    linarith
  have hclaimed_le :
      claimedMono01Denom α 0 1 ‖(1 : ℝ) - 0‖ ≤
        2 * Real.sqrt 2 * ((91 / 90 + (5 / 14) * (606 / 500)) * (901 / 900 * (51 / 50))) := by
    rw [hnorm1, claimedMono01Denom_def, hK0, mul_zero, zero_add]
    have hM_nn : 0 ≤ alphaNormBound α 0 1 1 :=
      alphaNormBound_nonneg (by norm_num [α]) le_rfl zero_le_one zero_le_one
    have hK2_nn : 0 ≤ propK2 α 1 ^ (1 - α) :=
      Real.rpow_nonneg (propK2_nonneg (by norm_num [α]) zero_le_one) _
    have hinner : (propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α)) *
        alphaNormBound α 0 1 1 ≤
        (91 / 90 + (5 / 14) * (606 / 500)) * (901 / 900 * (51 / 50)) := by
      exact mul_le_mul (add_le_add hK1_le (mul_le_mul h2n32_le hK2_910_le hK2_nn (by norm_num)))
        hM_le hM_nn (by norm_num)
    have heq : 2 * Real.sqrt 2 * (propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α)) *
        alphaNormBound α 0 1 1 =
        2 * Real.sqrt 2 * ((propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α)) *
          alphaNormBound α 0 1 1) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have hactual_ge :
      2 * Real.sqrt 2 * ((1 + (5 / 6) * (9 / 10)) * (9 / 10)) ≤
        2 * Real.sqrt 2 * propK0 α 0 +
          (2 * Real.sqrt 2 * propK1 α 1 + 2 ^ (3 * (1 - α) / 2) * propK2 α 1 ^ (1 - α)) *
            ‖F 1‖ ^ α := by
    rw [hK0, mul_zero, zero_add]
    have hpow_split : (2 : ℝ) ^ (3 * (1 - α) / 2) =
        2 * Real.sqrt 2 * (2 : ℝ) ^ (-3 * α / 2) := by
      rw [h2_32, ← Real.rpow_add two_pos]
      congr 1; ring
    rw [hpow_split]
    have hrew : (2 * Real.sqrt 2 * propK1 α 1 +
          2 * Real.sqrt 2 * (2 : ℝ) ^ (-3 * α / 2) * propK2 α 1 ^ (1 - α)) * ‖F 1‖ ^ α =
        2 * Real.sqrt 2 * ((propK1 α 1 + (2 : ℝ) ^ (-3 * α / 2) * propK2 α 1 ^ (1 - α)) *
          ‖F 1‖ ^ α) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul
      (add_le_add hK1_ge (mul_le_mul h2n320_ge hK2_910_ge (by norm_num) (by positivity)))
      hF1_pow_ge (by norm_num) (by positivity)
  have hden_lt :
      claimedMono01Denom α 0 1 ‖(1 : ℝ) - 0‖ <
        2 * Real.sqrt 2 * propK0 α 0 +
          (2 * Real.sqrt 2 * propK1 α 1 + 2 ^ (3 * (1 - α) / 2) * propK2 α 1 ^ (1 - α)) *
            ‖F 1‖ ^ α := by
    have hgap : ((91 / 90 : ℝ) + (5 / 14) * (606 / 500)) * (901 / 900 * (51 / 50)) <
        (1 + (5 / 6) * (9 / 10)) * (9 / 10) := by norm_num
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    exact hclaimed_le.trans_lt ((mul_lt_mul_of_pos_left hgap hpos).trans_le hactual_ge)
  have hclaim_pos : 0 < claimedMono01Denom α 0 1 ‖(1 : ℝ) - 0‖ := by
    rw [hnorm1, claimedMono01Denom_def, hK0, mul_zero, zero_add]
    have hM_pos : 0 < alphaNormBound α 0 1 1 := by
      rw [hM]; positivity
    have h2_pos : 0 < (2 : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
    have hK2_nn : 0 ≤ propK2 α 1 ^ (1 - α) :=
      Real.rpow_nonneg (propK2_nonneg (by norm_num [α]) zero_le_one) _
    have hbr_pos : 0 < propK1 α 1 + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α 1 ^ (1 - α) := by
      linarith [mul_nonneg h2_pos.le hK2_nn]
    positivity
  rw [stepMono01_apply]
  exact one_div_lt_one_div_of_lt hclaim_pos hden_lt

end Mono01Disproof

end Papers.arxiv_2510_22421

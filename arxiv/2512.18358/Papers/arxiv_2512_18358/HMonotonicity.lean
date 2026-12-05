module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.HFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Monotonicity of `H(η)` and Erratum on `d = 1, 2`

Formalization of Section 3.1, Lemma 3.1, Remark 3.1 (with concrete counterexample for `d = 2,
m = 1 / 2`), and Appendix B (direct hyperbolic substitution and strict Chebyshev inequality) of
`arXiv:2512.18358v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18358.cosh_div_sinh_gt_one`, `exists_beta_cosh_div_sinh_eq`,
  `integrableOn_cosh_mul_cosh_sub_cosh_rpow`, `thetaIntegral0_cosh_div_sinh`, `H3Expr`,
  `H1Expr_cosh_div_sinh`: direct hyperbolic substitution identity and Appendix B reduction.
* `Papers.arxiv_2512_18358.deriv_HFun_pos_of_A_neg`, `deriv_HFun_eq_zero_of_A_zero`,
  `deriv_HFun_neg_of_A_pos`, `HFun_strictMonoOn_Ioi`, `HFun_strictMonoOn_Ici`,
  `HFun_strictAntiOn_Ioi`, `HFun_strictAntiOn_Ici`, `HFun_const_on_Ioi`: Lemma 3.1.
* `Papers.arxiv_2512_18358.HFun_strictMonoOn_Ioi_of_le_two`, `not_strictAntiOn_HFun_d2_half`:
  strict monotonicity for `d ∈ {1, 2}` and disproof of Remark 3.1.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  `\label{lem:H-monotone}`, and `\label{appendix:H-monotone}`.

## Formalization Notes

* Remark 3.1 (`\label{rmk:d12}`, lines 677–680 of `arXiv:2512.18358v1`) claims that for `d = 1`
  and `d = 2`, `H(η)` is strictly decreasing for all `0 < m < 1`; in fact `A = 1 / (m - 1) +
  (d - 1) / 2 < 0`, so `H(η)` is strictly increasing on `(1, ∞)` (`HFun_strictMonoOn_Ioi_of_le_two`
  and `not_strictAntiOn_HFun_d2_half`), matching Figure 1(a) and Section 3.1 Case i.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-! ### Direct hyperbolic substitution identity and `H3Expr` (Appendix B) -/

/-- For `β > 0`, `coth β = cosh β / sinh β > 1`. -/
theorem cosh_div_sinh_gt_one {β : ℝ} (hβ : 0 < β) : 1 < Real.cosh β / Real.sinh β := by
  rw [one_lt_div (Real.sinh_pos_iff.mpr hβ)]
  have hsub : Real.cosh β - Real.sinh β = Real.exp (-β) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  linarith [Real.exp_pos (-β)]

/-- Surjectivity of `β ↦ cosh β / sinh β` from `(0, ∞)` onto `(1, ∞)`. -/
theorem exists_beta_cosh_div_sinh_eq {η : ℝ} (hη : 1 < η) :
    ∃ β > 0, Real.cosh β / Real.sinh β = η := by
  let β := Real.log ((η + 1) / (η - 1)) / 2
  have hgt : 1 < (η + 1) / (η - 1) := by rw [one_lt_div (by linarith)]; linarith
  refine ⟨β, half_pos (Real.log_pos hgt), ?_⟩
  have hsq : Real.exp β * Real.exp β = (η + 1) / (η - 1) := by
    rw [← Real.exp_add, ← two_mul]; dsimp only [β]
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  have he : Real.exp β ≠ 0 := (Real.exp_pos β).ne'
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg,
    show (Real.exp β + (Real.exp β)⁻¹) / 2 = (Real.exp β * Real.exp β + 1) / (2 * Real.exp β) by
      field_simp [he],
    show (Real.exp β - (Real.exp β)⁻¹) / 2 = (Real.exp β * Real.exp β - 1) / (2 * Real.exp β) by
      field_simp [he],
    div_div_div_cancel_right₀ (by positivity), hsq]
  field_simp [(by linarith : η - 1 ≠ 0)]; ring

private lemma strictMonoOn_cosh_Ici : StrictMonoOn Real.cosh (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun x hx ↦ by
    rw [(Real.hasDerivAt_cosh x).deriv]
    exact Real.sinh_pos_iff.mpr (by simpa [interior_Ici] using hx)

private lemma cosh_add_sinh_mul_cos_pos {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    0 < Real.cosh β + Real.sinh β * Real.cos θ := by
  have hsh := Real.sinh_pos_iff.mpr hβ
  have hsub : Real.cosh β - Real.sinh β = Real.exp (-β) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  nlinarith [Real.neg_one_le_cos θ, Real.exp_pos (-β)]

private lemma cosh_sub_cosh_pos_of_mem_Ioo {β u : ℝ} (hu : u ∈ Ioo (-β) β) :
    0 < Real.cosh β - Real.cosh u := by
  have hlt := strictMonoOn_cosh_Ici (mem_Ici.mpr (abs_nonneg u))
    (mem_Ici.mpr (by linarith [hu.1, hu.2])) (abs_lt.mpr hu)
  rw [Real.cosh_abs] at hlt; linarith

private lemma two_mul_exp_mul_cosh_sub_cosh {β θ : ℝ} (hβ : 0 < β) :
    2 * Real.exp (Real.log (Real.cosh β + Real.sinh β * Real.cos θ)) *
        (Real.cosh β - Real.cosh (Real.log (Real.cosh β + Real.sinh β * Real.cos θ))) =
      (Real.sinh β * Real.sin θ) ^ 2 := by
  set y := Real.cosh β + Real.sinh β * Real.cos θ
  have hy : 0 < y := cosh_add_sinh_mul_cos_pos hβ θ
  rw [Real.exp_log hy, Real.cosh_eq (Real.log y), Real.exp_log hy, Real.exp_neg, Real.exp_log hy,
    show 2 * y * (Real.cosh β - (y + y⁻¹) / 2) = 2 * Real.cosh β * y - y ^ 2 - 1 by
      field_simp [hy.ne']; ring]
  have hcs := Real.cosh_sq_sub_sinh_sq β; have hsc := Real.sin_sq_add_cos_sq θ
  dsimp only [y]; nlinarith

private lemma log_cosh_add_sinh_cos_image {β : ℝ} (hβ : 0 < β) :
    (fun θ ↦ Real.log (Real.cosh β + Real.sinh β * Real.cos θ)) '' Ioo (0 : ℝ) Real.pi =
      Ioo (-β) β := by
  have hsh := Real.sinh_pos_iff.mpr hβ
  have hadd : Real.cosh β + Real.sinh β = Real.exp β := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hsub : Real.cosh β - Real.sinh β = Real.exp (-β) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  ext u; constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hc1 : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
    have hc2 : -1 < Real.cos θ := by
      simpa using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ (right_mem_Icc.mpr Real.pi_pos.le) hθ.2
    exact ⟨(Real.log_exp (-β)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) (by nlinarith)),
      (Real.log_lt_log (cosh_add_sinh_mul_cos_pos hβ θ) (by nlinarith)).trans_eq (Real.log_exp β)⟩
  · intro hu
    let c := (Real.exp u - Real.cosh β) / Real.sinh β
    have hc_gt : -1 < c := by rw [lt_div_iff₀ hsh]; linarith [Real.exp_lt_exp.mpr hu.1]
    have hc_lt : c < 1 := by rw [div_lt_iff₀ hsh]; linarith [Real.exp_lt_exp.mpr hu.2]
    refine ⟨Real.arccos c, ⟨Real.arccos_pos.mpr hc_lt, Real.arccos_lt_pi.mpr hc_gt⟩, ?_⟩
    dsimp only; rw [Real.cos_arccos hc_gt.le hc_lt.le]
    dsimp only [c]; rw [mul_div_cancel₀ _ hsh.ne', add_sub_cancel, Real.log_exp]

private lemma log_cosh_add_sinh_cos_injOn {β : ℝ} (hβ : 0 < β) :
    InjOn (fun θ ↦ Real.log (Real.cosh β + Real.sinh β * Real.cos θ)) (Ioo (0 : ℝ) Real.pi) := by
  have hsh := Real.sinh_pos_iff.mpr hβ
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have h1 := Real.log_injOn_pos (cosh_add_sinh_mul_cos_pos hβ θ₁)
    (cosh_add_sinh_mul_cos_pos hβ θ₂) heq
  exact Real.strictAntiOn_cos.injOn ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩
    (mul_left_cancel₀ hsh.ne' (by linarith))

private lemma hasDerivAt_log_cosh_add_sinh_cos {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.log (Real.cosh β + Real.sinh β * Real.cos t))
      (-(Real.sinh β * Real.sin θ) / (Real.cosh β + Real.sinh β * Real.cos θ)) θ :=
  ((((Real.hasDerivAt_cos θ).const_mul (Real.sinh β)).const_add (Real.cosh β)).congr_deriv
    (by ring)).log (cosh_add_sinh_mul_cos_pos hβ θ).ne'

private lemma hyperbolic_sub_integrand_eq {d : ℕ} (hd : 1 ≤ d) (q : ℝ) {β θ : ℝ} (hβ : 0 < β)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    |-(Real.sinh β * Real.sin θ) / (Real.cosh β + Real.sinh β * Real.cos θ)| *
        (Real.exp ((q + (d : ℝ) / 2) * Real.log (Real.cosh β + Real.sinh β * Real.cos θ)) *
          (Real.cosh β - Real.cosh (Real.log (Real.cosh β + Real.sinh β * Real.cos θ))) ^
            (((d : ℝ) - 2) / 2)) =
      (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) * Real.sinh β ^ ((d : ℝ) - 1) *
        ((Real.cosh β + Real.sinh β * Real.cos θ) ^ q * Real.sin θ ^ (d - 1)) := by
  set y := Real.cosh β + Real.sinh β * Real.cos θ; set u := Real.log y
  have hy := cosh_add_sinh_mul_cos_pos hβ θ; have hsh := Real.sinh_pos_iff.mpr hβ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2; have hshsin := mul_pos hsh hsin
  have habs : |-(Real.sinh β * Real.sin θ) / y| = Real.sinh β * Real.sin θ / y := by
    rw [abs_div, abs_neg, abs_of_pos hshsin, abs_of_pos hy]
  have hdiff : Real.cosh β - Real.cosh u = (Real.sinh β * Real.sin θ) ^ 2 / (2 * y) := by
    have hkey := two_mul_exp_mul_cosh_sub_cosh (θ := θ) hβ; rw [Real.exp_log hy] at hkey
    rw [eq_div_iff (by positivity)]; linarith
  have hpow : (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2) =
      (Real.sinh β * Real.sin θ) ^ ((d : ℝ) - 2) * (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) *
        y ^ (-(((d : ℝ) - 2) / 2)) := by
    rw [hdiff, Real.div_rpow (sq_nonneg _) (by positivity), Real.mul_rpow two_pos.le hy.le,
      show ((Real.sinh β * Real.sin θ) ^ 2) ^ (((d : ℝ) - 2) / 2) =
        (Real.sinh β * Real.sin θ) ^ ((d : ℝ) - 2) by
        rw [← Real.rpow_natCast (Real.sinh β * Real.sin θ) 2, ← Real.rpow_mul hshsin.le]
        congr 1; push_cast; ring,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_neg hy.le]; ring
  have hexp : Real.exp ((q + (d : ℝ) / 2) * u) = y ^ (q + (d : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have hy_comb : y⁻¹ * y ^ (q + (d : ℝ) / 2) * y ^ (-(((d : ℝ) - 2) / 2)) = y ^ q := by
    rw [← Real.rpow_neg_one y, ← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  have hss_comb : (Real.sinh β * Real.sin θ) * (Real.sinh β * Real.sin θ) ^ ((d : ℝ) - 2) =
      Real.sinh β ^ ((d : ℝ) - 1) * Real.sin θ ^ (d - 1) := by
    rw [mul_comm (Real.sinh β * Real.sin θ), ← Real.rpow_add_one hshsin.ne',
      show (d : ℝ) - 2 + 1 = (d : ℝ) - 1 by ring, Real.mul_rpow hsh.le hsin.le,
      ← Real.rpow_natCast (Real.sin θ) (d - 1), Nat.cast_sub hd, Nat.cast_one]
  rw [habs, hexp, hpow, div_eq_mul_inv]
  calc (Real.sinh β * Real.sin θ * y⁻¹) * (y ^ (q + (d : ℝ) / 2) *
          ((Real.sinh β * Real.sin θ) ^ ((d : ℝ) - 2) * (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) *
            y ^ (-(((d : ℝ) - 2) / 2))))
      = (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) *
          ((Real.sinh β * Real.sin θ) * (Real.sinh β * Real.sin θ) ^ ((d : ℝ) - 2)) *
          (y⁻¹ * y ^ (q + (d : ℝ) / 2) * y ^ (-(((d : ℝ) - 2) / 2))) := by ring
    _ = _ := by rw [hss_comb, hy_comb]; ring

private lemma neg_image_Ioo (β : ℝ) : (fun u : ℝ ↦ -u) '' Ioo (0 : ℝ) β = Ioo (-β) 0 := by
  ext x; simp only [mem_image, mem_Ioo]; constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩

private lemma integrableOn_exp_mul_cosh_sub_cosh_rpow_sym {d : ℕ} (hd : 1 ≤ d) (q : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u ↦ Real.exp ((q + (d : ℝ) / 2) * u) *
        (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)) (Ioo (-β) β) := by
  rw [← log_cosh_add_sinh_cos_image hβ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (hasDerivAt_log_cosh_add_sinh_cos hβ θ).hasDerivWithinAt)
      (log_cosh_add_sinh_cos_injOn hβ)]
  have hcont : Continuous (fun θ : ℝ ↦ (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) *
      Real.sinh β ^ ((d : ℝ) - 1) *
      ((Real.cosh β + Real.sinh β * Real.cos θ) ^ q * Real.sin θ ^ (d - 1))) :=
    continuous_const.mul ((((continuous_const.add
      (continuous_const.mul Real.continuous_cos)).rpow_const fun θ ↦
      Or.inl (cosh_add_sinh_mul_cos_pos hβ θ).ne')).mul (by fun_prop))
  refine ((hcont.integrableOn_Icc (a := (0 : ℝ)) (b := Real.pi)).mono_set
    Ioo_subset_Icc_self).congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
  simpa only [smul_eq_mul] using (hyperbolic_sub_integrand_eq hd q hβ hθ).symm

private lemma integrableOn_exp_neg_mul_cosh_sub_cosh_rpow {d : ℕ} (hd : 1 ≤ d) (q : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u ↦ Real.exp (-((q + (d : ℝ) / 2) * u)) *
        (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)) (Ioo 0 β) := by
  have hneg := (integrableOn_exp_mul_cosh_sub_cosh_rpow_sym hd q hβ).mono_set
    (Ioo_subset_Ioo le_rfl hβ.le : Ioo (-β) 0 ⊆ Ioo (-β) β)
  rw [← neg_image_Ioo β, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt) neg_injective.injOn] at hneg
  refine hneg.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
  simp only [abs_neg, abs_one, one_smul, Real.cosh_neg, mul_neg]

/-- Integrability on `(0, β)` of `cosh ((q + d / 2) u) (cosh β - cosh u)^((d - 2) / 2)` for all
`d ≥ 1`, `q ∈ ℝ`, and `β > 0` (including the singular `d = 1` exponent `-1 / 2`). -/
theorem integrableOn_cosh_mul_cosh_sub_cosh_rpow {d : ℕ} (hd : 1 ≤ d) (q : ℝ) {β : ℝ}
    (hβ : 0 < β) :
    IntegrableOn (fun u ↦ Real.cosh ((q + (d : ℝ) / 2) * u) *
        (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)) (Ioo 0 β) := by
  have hpos := (integrableOn_exp_mul_cosh_sub_cosh_rpow_sym hd q hβ).mono_set
    (Ioo_subset_Ioo (by linarith) le_rfl : Ioo 0 β ⊆ Ioo (-β) β)
  refine IntegrableOn.congr_fun
    ((hpos.add (integrableOn_exp_neg_mul_cosh_sub_cosh_rpow hd q hβ)).const_mul (1 / 2 : ℝ))
    (fun u _ ↦ ?_) measurableSet_Ioo
  simp only [Pi.add_apply, Real.cosh_eq ((q + (d : ℝ) / 2) * u)]; ring

/-- Direct hyperbolic substitution identity for `thetaIntegral0` (Appendix B, bypassing Legendre
tables): for `d ≥ 1`, `q ∈ ℝ`, `β > 0`,
`I₀(d, q, coth β) = 2^(d / 2) sinh β ^ (-q - (d - 1)) ∫_0^β cosh ((q + d/2) u)
(cosh β - cosh u)^((d - 2) / 2) du`. -/
theorem thetaIntegral0_cosh_div_sinh {d : ℕ} (hd : 1 ≤ d) (q : ℝ) {β : ℝ} (hβ : 0 < β) :
    thetaIntegral0 d q (Real.cosh β / Real.sinh β) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.sinh β ^ (-q - ((d : ℝ) - 1)) *
        ∫ u in Ioo 0 β, Real.cosh ((q + (d : ℝ) / 2) * u) *
          (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2) := by
  have hsh := Real.sinh_pos_iff.mpr hβ
  have hrefl : thetaIntegral0 d q (Real.cosh β / Real.sinh β) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cosh β / Real.sinh β + Real.cos θ) ^ q * Real.sin θ ^ (d - 1) := by
    rw [thetaIntegral0_def]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun θ : ℝ ↦ (Real.cosh β / Real.sinh β - Real.cos θ) ^ q * Real.sin θ ^ (d - 1))
      (a := (0 : ℝ)) (b := Real.pi) Real.pi
    rw [sub_self, sub_zero] at hsub
    exact hsub.symm.trans (intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Real.cos_pi_sub, Real.sin_pi_sub, sub_neg_eq_add])
  let G : ℝ → ℝ := fun u ↦ Real.exp ((q + (d : ℝ) / 2) * u) *
    (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)
  have hchv : ∫ u in Ioo (-β) β, G u =
      (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) * Real.sinh β ^ ((d : ℝ) - 1) *
        ∫ θ in Ioo (0 : ℝ) Real.pi,
          (Real.cosh β + Real.sinh β * Real.cos θ) ^ q * Real.sin θ ^ (d - 1) := by
    rw [← log_cosh_add_sinh_cos_image hβ,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun θ _ ↦ (hasDerivAt_log_cosh_add_sinh_cos hβ θ).hasDerivWithinAt)
        (log_cosh_add_sinh_cos_injOn hβ), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    simpa only [smul_eq_mul, G] using hyperbolic_sub_integrand_eq hd q hβ hθ
  have hI0_eq : thetaIntegral0 d q (Real.cosh β / Real.sinh β) =
      (2 : ℝ) ^ (((d : ℝ) - 2) / 2) * Real.sinh β ^ (-q - ((d : ℝ) - 1)) *
        ∫ u in Ioo (-β) β, G u := by
    rw [hrefl, intervalIntegral.integral_of_le Real.pi_pos.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hfac : ∫ θ in Ioo (0 : ℝ) Real.pi,
        (Real.cosh β / Real.sinh β + Real.cos θ) ^ q * Real.sin θ ^ (d - 1) =
        Real.sinh β ^ (-q) * ∫ θ in Ioo (0 : ℝ) Real.pi,
          (Real.cosh β + Real.sinh β * Real.cos θ) ^ q * Real.sin θ ^ (d - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [show Real.cosh β / Real.sinh β + Real.cos θ =
            (Real.cosh β + Real.sinh β * Real.cos θ) / Real.sinh β by field_simp [hsh.ne'],
        Real.div_rpow (cosh_add_sinh_mul_cos_pos hβ θ).le hsh.le,
        div_eq_mul_inv, ← Real.rpow_neg hsh.le]; ring
    have h2 : (2 : ℝ) ^ (((d : ℝ) - 2) / 2) * (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hs : Real.sinh β ^ (-q - ((d : ℝ) - 1)) * Real.sinh β ^ ((d : ℝ) - 1) =
        Real.sinh β ^ (-q) := by rw [← Real.rpow_add hsh]; congr 1; ring
    rw [hfac, hchv]
    set J := ∫ θ in Ioo (0 : ℝ) Real.pi,
      (Real.cosh β + Real.sinh β * Real.cos θ) ^ q * Real.sin θ ^ (d - 1)
    calc Real.sinh β ^ (-q) * J = (1 * Real.sinh β ^ (-q)) * J := by ring
      _ = ((2 : ℝ) ^ (((d : ℝ) - 2) / 2) * (2 : ℝ) ^ (-(((d : ℝ) - 2) / 2))) *
            (Real.sinh β ^ (-q - ((d : ℝ) - 1)) * Real.sinh β ^ ((d : ℝ) - 1)) * J := by
          rw [h2, hs]
      _ = (2 : ℝ) ^ (((d : ℝ) - 2) / 2) * Real.sinh β ^ (-q - ((d : ℝ) - 1)) *
            ((2 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) * Real.sinh β ^ ((d : ℝ) - 1) * J) := by ring
  have hGint := integrableOn_exp_mul_cosh_sub_cosh_rpow_sym hd q hβ
  have hsplit : ∫ u in Ioo (-β) β, G u = (∫ u in Ioo (-β) 0, G u) + ∫ u in Ioo 0 β, G u := by
    have hae : (Ioo (-β) 0 ∪ Ioo 0 β : Set ℝ) =ᵐ[volume] Ioo (-β) β := by
      have hinc : Ioo (-β) 0 ∪ Ioo 0 β ⊆ Ioo (-β) β :=
        union_subset (Ioo_subset_Ioo le_rfl hβ.le) (Ioo_subset_Ioo (by linarith) le_rfl)
      have hsub : Ioo (-β) β \ (Ioo (-β) 0 ∪ Ioo 0 β) ⊆ {0} := fun x ⟨hx, hnot⟩ ↦ by
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        simp only [mem_singleton_iff]
        rcases hnot.1 with h | h
        · linarith [hx.1]
        · rcases hnot.2 with h' | h' <;> linarith [hx.2]
      rw [ae_eq_set]
      exact ⟨by rw [Set.sdiff_eq_empty.mpr hinc]; simp,
        measure_mono_null hsub (measure_singleton 0)⟩
    rw [← setIntegral_congr_set hae,
      setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Ioo (hGint.mono_set (Ioo_subset_Ioo le_rfl hβ.le))
        (hGint.mono_set (Ioo_subset_Ioo (by linarith) le_rfl))]
  have hfold : ∫ u in Ioo (-β) 0, G u =
      ∫ u in Ioo 0 β, Real.exp (-((q + (d : ℝ) / 2) * u)) *
        (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2) := by
    rw [← neg_image_Ioo β, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt) neg_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [abs_neg, abs_one, one_smul, Real.cosh_neg, mul_neg, G]
  have hsym : ∫ u in Ioo (-β) β, G u =
      2 * ∫ u in Ioo 0 β, Real.cosh ((q + (d : ℝ) / 2) * u) *
        (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2) := by
    rw [hsplit, hfold, ← integral_add (integrableOn_exp_neg_mul_cosh_sub_cosh_rpow hd q hβ)
        (hGint.mono_set (Ioo_subset_Ioo (by linarith) le_rfl : Ioo 0 β ⊆ Ioo (-β) β)),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [Real.cosh_eq ((q + (d : ℝ) / 2) * u)]; ring
  set K := ∫ u in Ioo 0 β, Real.cosh ((q + (d : ℝ) / 2) * u) *
    (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)
  rw [hI0_eq, hsym,
    show (2 : ℝ) ^ (((d : ℝ) - 2) / 2) * Real.sinh β ^ (-q - ((d : ℝ) - 1)) * (2 * K) =
        ((2 : ℝ) ^ (((d : ℝ) - 2) / 2) * 2) * Real.sinh β ^ (-q - ((d : ℝ) - 1)) * K by ring,
    ← Real.rpow_add_one two_pos.ne', show ((d : ℝ) - 2) / 2 + 1 = (d : ℝ) / 2 by ring]

/-- Reduced sign-determining expression `mathcal{H}_3(β, m, d)` from Appendix B (lines 1488–1510),
expressed directly in terms of `A = 1 / (m - 1) + (d - 1) / 2`. -/
def H3Expr (d : ℕ) (m β : ℝ) : ℝ :=
  (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2) * u) *
      (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)) *
    (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2) * u) *
      (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2)) -
  (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2) * u) *
      (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2)) *
    (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2) * u) *
      (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2))

theorem H3Expr_def (d : ℕ) (m β : ℝ) :
    H3Expr d m β =
      (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2) * u) *
          (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)) *
        (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2) * u) *
          (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2)) -
      (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2) * u) *
          (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2)) *
        (∫ u in Ioo 0 β, Real.cosh ((1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2) * u) *
          (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)) := by rfl

/-- Exact reduction of `H1Expr` at `η = coth β` to a positive multiple of `H3Expr` (Appendix B). -/
theorem H1Expr_cosh_div_sinh {d : ℕ} (hd : 1 ≤ d) {m β : ℝ} (hβ : 0 < β) :
    H1Expr d m (Real.cosh β / Real.sinh β) =
      (2 : ℝ) ^ ((d : ℝ) + 1) * Real.sinh β ^ (-(2 * (1 / (m - 1)) + 2 * (d : ℝ) - 2)) *
        H3Expr d m β := by
  have hd2 : 1 ≤ d + 2 := by omega
  have hsh := Real.sinh_pos_iff.mpr hβ; set p := 1 / (m - 1)
  rw [H1Expr_def, H3Expr_def,
    thetaIntegral0_cosh_div_sinh hd (p - 1) hβ, thetaIntegral0_cosh_div_sinh hd2 (p - 1) hβ,
    thetaIntegral0_cosh_div_sinh hd2 (p - 2) hβ, thetaIntegral0_cosh_div_sinh hd p hβ]
  have hcast : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; rfl
  simp only [hcast, show p - 1 + (d : ℝ) / 2 = p + ((d : ℝ) - 1) / 2 - 1 / 2 by ring,
    show p - 1 + ((d : ℝ) + 2) / 2 = p + ((d : ℝ) - 1) / 2 + 1 / 2 by ring,
    show p - 2 + ((d : ℝ) + 2) / 2 = p + ((d : ℝ) - 1) / 2 - 1 / 2 by ring,
    show p + (d : ℝ) / 2 = p + ((d : ℝ) - 1) / 2 + 1 / 2 by ring,
    show ((d : ℝ) + 2 - 2) / 2 = (d : ℝ) / 2 by ring]
  have h2a : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (((d : ℝ) + 2) / 2) =
      (2 : ℝ) ^ ((d : ℝ) + 1) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have hsa : Real.sinh β ^ (-(p - 1) - ((d : ℝ) - 1)) *
      Real.sinh β ^ (-(p - 1) - ((d : ℝ) + 2 - 1)) =
      Real.sinh β ^ (-(2 * p + 2 * (d : ℝ) - 2)) := by rw [← Real.rpow_add hsh]; congr 1; ring
  have hsb : Real.sinh β ^ (-(p - 2) - ((d : ℝ) + 2 - 1)) *
      Real.sinh β ^ (-p - ((d : ℝ) - 1)) =
      Real.sinh β ^ (-(2 * p + 2 * (d : ℝ) - 2)) := by rw [← Real.rpow_add hsh]; congr 1; ring
  set I1 := ∫ u in Ioo 0 β, Real.cosh ((p + ((d : ℝ) - 1) / 2 - 1 / 2) * u) *
    (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)
  set I2 := ∫ u in Ioo 0 β, Real.cosh ((p + ((d : ℝ) - 1) / 2 + 1 / 2) * u) *
    (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2)
  set I3 := ∫ u in Ioo 0 β, Real.cosh ((p + ((d : ℝ) - 1) / 2 - 1 / 2) * u) *
    (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2)
  set I4 := ∫ u in Ioo 0 β, Real.cosh ((p + ((d : ℝ) - 1) / 2 + 1 / 2) * u) *
    (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)
  calc ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.sinh β ^ (-(p - 1) - ((d : ℝ) - 1)) * I1) *
        ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) * Real.sinh β ^ (-(p - 1) - ((d : ℝ) + 2 - 1)) * I2) -
      ((2 : ℝ) ^ (((d : ℝ) + 2) / 2) * Real.sinh β ^ (-(p - 2) - ((d : ℝ) + 2 - 1)) * I3) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.sinh β ^ (-p - ((d : ℝ) - 1)) * I4)
      = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) *
          (Real.sinh β ^ (-(p - 1) - ((d : ℝ) - 1)) *
            Real.sinh β ^ (-(p - 1) - ((d : ℝ) + 2 - 1))) * (I1 * I2) -
        ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (((d : ℝ) + 2) / 2)) *
          (Real.sinh β ^ (-(p - 2) - ((d : ℝ) + 2 - 1)) *
            Real.sinh β ^ (-p - ((d : ℝ) - 1))) * (I3 * I4) := by ring
    _ = _ := by rw [h2a, hsa, hsb]; ring

/-! ### Strict Chebyshev inequality and Lemma 3.1 (`lem:H-monotone`) -/

private lemma chebyshev_strict_pos_of_anti_mono {β : ℝ} (hβ : 0 < β) {w f g : ℝ → ℝ}
    (hw_pos : ∀ u ∈ Ioo 0 β, 0 < w u)
    (hw : IntegrableOn w (Ioo 0 β)) (hwf : IntegrableOn (fun u ↦ w u * f u) (Ioo 0 β))
    (hwg : IntegrableOn (fun u ↦ w u * g u) (Ioo 0 β))
    (hwfg : IntegrableOn (fun u ↦ w u * f u * g u) (Ioo 0 β))
    (hf : StrictAntiOn f (Ioo 0 β)) (hg : StrictMonoOn g (Ioo 0 β)) :
    0 < (∫ u in Ioo 0 β, w u * f u) * (∫ u in Ioo 0 β, w u * g u) -
      (∫ u in Ioo 0 β, w u * f u * g u) * (∫ u in Ioo 0 β, w u) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 β)
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (w p.1 * f p.1) * (w p.2 * g p.2)) (μ.prod μ) :=
    hwf.mul_prod hwg
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (w p.1 * g p.1) * (w p.2 * f p.2)) (μ.prod μ) :=
    hwg.mul_prod hwf
  have h3 : Integrable (fun p : ℝ × ℝ ↦ (w p.1 * f p.1 * g p.1) * w p.2) (μ.prod μ) :=
    hwfg.mul_prod hw
  have h4 : Integrable (fun p : ℝ × ℝ ↦ w p.1 * (w p.2 * f p.2 * g p.2)) (μ.prod μ) :=
    hw.mul_prod hwfg
  have h12 : Integrable (fun p : ℝ × ℝ ↦
      (w p.1 * f p.1) * (w p.2 * g p.2) + (w p.1 * g p.1) * (w p.2 * f p.2)) (μ.prod μ) := h1.add h2
  have h34 : Integrable (fun p : ℝ × ℝ ↦
      (w p.1 * f p.1 * g p.1) * w p.2 + w p.1 * (w p.2 * f p.2 * g p.2)) (μ.prod μ) := h3.add h4
  let F : ℝ × ℝ → ℝ := fun p ↦ -(w p.1 * w p.2 * (f p.1 - f p.2) * (g p.1 - g p.2))
  have hF_eq : ∀ p : ℝ × ℝ, F p =
      ((w p.1 * f p.1) * (w p.2 * g p.2) + (w p.1 * g p.1) * (w p.2 * f p.2)) -
      ((w p.1 * f p.1 * g p.1) * w p.2 + w p.1 * (w p.2 * f p.2 * g p.2)) := fun _ ↦ by
    dsimp only [F]; ring
  have hF_int : Integrable F (μ.prod μ) :=
    (h12.sub h34).congr (Eventually.of_forall fun p ↦ (hF_eq p).symm)
  have hF_val : ∫ p, F p ∂(μ.prod μ) =
      2 * ((∫ u, w u * f u ∂μ) * (∫ u, w u * g u ∂μ) -
        (∫ u, w u * f u * g u ∂μ) * (∫ u, w u ∂μ)) := by
    rw [integral_congr_ae (Eventually.of_forall hF_eq), integral_sub h12 h34,
      integral_add h1 h2, integral_add h3 h4,
      integral_prod_mul (fun u ↦ w u * f u) (fun u ↦ w u * g u),
      integral_prod_mul (fun u ↦ w u * g u) (fun u ↦ w u * f u),
      integral_prod_mul (fun u ↦ w u * f u * g u) w,
      integral_prod_mul w (fun u ↦ w u * f u * g u)]; ring
  have hF_pos : 0 < ∫ p, F p ∂(μ.prod μ) := by
    have hnn : 0 ≤ᵐ[μ.prod μ] F := by
      have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ Ioo 0 β ×ˢ Ioo 0 β := by
        rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      refine hmem.mono fun p hp ↦ ?_
      change 0 ≤ -(w p.1 * w p.2 * (f p.1 - f p.2) * (g p.1 - g p.2))
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · have hpos := mul_pos (mul_pos (hw_pos p.1 hp.1) (hw_pos p.2 hp.2))
          (mul_pos (sub_pos.mpr (hf hp.1 hp.2 hlt)) (sub_pos.mpr (hg hp.1 hp.2 hlt)))
        linarith
      · simp [heq]
      · have hpos := mul_pos (mul_pos (hw_pos p.1 hp.1) (hw_pos p.2 hp.2))
          (mul_pos (sub_pos.mpr (hf hp.2 hp.1 hgt)) (sub_pos.mpr (hg hp.2 hp.1 hgt)))
        linarith
    rw [integral_pos_iff_support_of_nonneg_ae hnn hF_int]
    let S := Ioo (0 : ℝ) (β / 2) ×ˢ Ioo (β / 2) β
    have hS_sub : S ⊆ Function.support F := fun p hp ↦ by
      have hp1 : p.1 ∈ Ioo 0 β := ⟨hp.1.1, by linarith [hp.1.2]⟩
      have hp2 : p.2 ∈ Ioo 0 β := ⟨by linarith [hp.2.1], hp.2.2⟩
      have hlt : p.1 < p.2 := lt_trans hp.1.2 hp.2.1
      have hpos := mul_pos (mul_pos (hw_pos p.1 hp1) (hw_pos p.2 hp2))
        (mul_pos (sub_pos.mpr (hf hp1 hp2 hlt)) (sub_pos.mpr (hg hp1 hp2 hlt)))
      exact Function.mem_support.mpr (by dsimp only [F]; linarith)
    have hS_pos : 0 < (μ.prod μ) S := by
      rw [Measure.prod_prod]
      have h1m : μ (Ioo 0 (β / 2)) = ENNReal.ofReal (β / 2) := by
        dsimp only [μ]; rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo le_rfl (by linarith)), Real.volume_Ioo, sub_zero]
      have h2m : μ (Ioo (β / 2) β) = ENNReal.ofReal (β / 2) := by
        dsimp only [μ]; rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) le_rfl), Real.volume_Ioo,
          show β - β / 2 = β / 2 by ring]
      rw [h1m, h2m]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hβ)).ne'
        (ENNReal.ofReal_pos.mpr (half_pos hβ)).ne'
    exact hS_pos.trans_le (measure_mono hS_sub)
  linarith

private lemma chebyshev_strict_neg_of_anti_anti {β : ℝ} (hβ : 0 < β) {w f g : ℝ → ℝ}
    (hw_pos : ∀ u ∈ Ioo 0 β, 0 < w u)
    (hw : IntegrableOn w (Ioo 0 β)) (hwf : IntegrableOn (fun u ↦ w u * f u) (Ioo 0 β))
    (hwg : IntegrableOn (fun u ↦ w u * g u) (Ioo 0 β))
    (hwfg : IntegrableOn (fun u ↦ w u * f u * g u) (Ioo 0 β))
    (hf : StrictAntiOn f (Ioo 0 β)) (hg : StrictAntiOn g (Ioo 0 β)) :
    (∫ u in Ioo 0 β, w u * f u) * (∫ u in Ioo 0 β, w u * g u) -
      (∫ u in Ioo 0 β, w u * f u * g u) * (∫ u in Ioo 0 β, w u) < 0 := by
  have h := chebyshev_strict_pos_of_anti_mono hβ hw_pos hw hwf
    (hwg.neg.congr_fun (fun _ _ ↦ by simp only [Pi.neg_apply, mul_neg]) measurableSet_Ioo)
    (hwfg.neg.congr_fun (fun _ _ ↦ by simp only [Pi.neg_apply, mul_neg]) measurableSet_Ioo)
    hf (fun _ ha _ hb hab ↦ neg_lt_neg (hg ha hb hab))
  simp only [mul_neg, integral_neg] at h; linarith

private lemma strictMonoOn_mul_tanh {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (fun x : ℝ ↦ x * Real.tanh (x * u)) (Ici 0) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.tanh (t * u))
      (Real.tanh (x * u) + x * u / Real.cosh (x * u) ^ 2) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * u) u x := by
      simpa using (hasDerivAt_id x).mul_const u
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * u)) (Real.cosh (x * u) * u) x :=
      hlin.sinh
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (t * u)) (Real.sinh (x * u) * u) x :=
      hlin.cosh
    have ht : HasDerivAt (fun t : ℝ ↦ Real.tanh (t * u)) (u / Real.cosh (x * u) ^ 2) x := by
      refine ((h1.div h2 (Real.cosh_pos (x * u)).ne').congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ Real.tanh_eq_sinh_div_cosh (t * u))).congr_deriv ?_
      have hcs := Real.cosh_sq_sub_sinh_sq (x * u)
      field_simp [(Real.cosh_pos (x * u)).ne']; nlinarith
    exact ((hasDerivAt_id' x).mul ht).congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hderiv x).differentiableAt.continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [(hderiv x).deriv]
  have hxu : 0 < x * u := mul_pos hx hu
  have hth : 0 < Real.tanh (x * u) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hxu) (Real.cosh_pos _)
  linarith [div_pos hxu (sq_pos_of_pos (Real.cosh_pos (x * u)))]

private lemma cosh_div_cosh_strictMonoOn {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    StrictMonoOn (fun u : ℝ ↦ Real.cosh (a * u) / Real.cosh (b * u)) (Ioi 0) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ Real.cosh (a * t) / Real.cosh (b * t))
      ((Real.cosh (a * u) / Real.cosh (b * u)) *
        (a * Real.tanh (a * u) - b * Real.tanh (b * u))) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh (a * t)) (a * Real.sinh (a * u)) u := by
      have hl : HasDerivAt (fun t : ℝ ↦ a * t) a u := by simpa using (hasDerivAt_id u).const_mul a
      exact hl.cosh.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (b * t)) (b * Real.sinh (b * u)) u := by
      have hl : HasDerivAt (fun t : ℝ ↦ b * t) b u := by simpa using (hasDerivAt_id u).const_mul b
      exact hl.cosh.congr_deriv (by ring)
    refine (h1.div h2 (Real.cosh_pos _).ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (a * u)).ne', (Real.cosh_pos (b * u)).ne']
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u _ ↦ (hderiv u).differentiableAt.continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioi] at hu; rw [(hderiv u).deriv]
  exact mul_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))
    (sub_pos.mpr (strictMonoOn_mul_tanh hu hb (hb.trans hba.le) hba))

private lemma cosh_div_cosh_strictAntiOn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictAntiOn (fun u : ℝ ↦ Real.cosh (a * u) / Real.cosh (b * u)) (Ioi 0) :=
  fun _ hu _ hv huv ↦ by
    simpa only [inv_div] using inv_strictAnti₀ (div_pos (Real.cosh_pos _) (Real.cosh_pos _))
      (cosh_div_cosh_strictMonoOn ha hab hu hv huv)

private lemma cosh_abs_mul (c u : ℝ) : Real.cosh (|c| * u) = Real.cosh (c * u) :=
  (le_or_gt 0 c).elim (fun h ↦ by rw [abs_of_nonneg h])
    (fun h ↦ by rw [abs_of_neg h, neg_mul, Real.cosh_neg])

private lemma cosh_sub_cosh_rpow_mul {d : ℕ} {β u : ℝ} (hu : u ∈ Ioo 0 β) :
    (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2) * (Real.cosh β - Real.cosh u) =
      (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2) := by
  have hpos := cosh_sub_cosh_pos_of_mem_Ioo (β := β) ⟨by linarith [hu.1, hu.2], hu.2⟩
  rw [← Real.rpow_add_one hpos.ne']; congr 1; ring

private lemma H3Expr_eq_chebyshev {d : ℕ} (m β : ℝ) :
    let A := 1 / (m - 1) + ((d : ℝ) - 1) / 2
    let w : ℝ → ℝ := fun u ↦ Real.cosh (|A + 1 / 2| * u) *
      (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)
    let f : ℝ → ℝ := fun u ↦ Real.cosh β - Real.cosh u
    let g : ℝ → ℝ := fun u ↦ Real.cosh (|A - 1 / 2| * u) / Real.cosh (|A + 1 / 2| * u)
    H3Expr d m β = (∫ u in Ioo 0 β, w u * f u) * (∫ u in Ioo 0 β, w u * g u) -
      (∫ u in Ioo 0 β, w u * f u * g u) * (∫ u in Ioo 0 β, w u) := by
  intro A w f g
  have hI1 : ∫ u in Ioo 0 β, w u * g u = ∫ u in Ioo 0 β,
      Real.cosh ((A - 1 / 2) * u) * (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
      dsimp only [w, g]; rw [cosh_abs_mul, cosh_abs_mul]
      field_simp [(Real.cosh_pos ((A + 1 / 2) * u)).ne']
  have hI2 : ∫ u in Ioo 0 β, w u * f u = ∫ u in Ioo 0 β,
      Real.cosh ((A + 1 / 2) * u) * (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      dsimp only [w, f]; rw [cosh_abs_mul, mul_assoc, cosh_sub_cosh_rpow_mul hu]
  have hI3 : ∫ u in Ioo 0 β, w u * f u * g u = ∫ u in Ioo 0 β,
      Real.cosh ((A - 1 / 2) * u) * (Real.cosh β - Real.cosh u) ^ ((d : ℝ) / 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      dsimp only [w, f, g]; rw [cosh_abs_mul, cosh_abs_mul, ← cosh_sub_cosh_rpow_mul hu]
      field_simp [(Real.cosh_pos ((A + 1 / 2) * u)).ne']
  have hI4 : ∫ u in Ioo 0 β, w u = ∫ u in Ioo 0 β,
      Real.cosh ((A + 1 / 2) * u) * (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by dsimp only [w]; rw [cosh_abs_mul]
  rw [H3Expr_def, hI1, hI2, hI3, hI4]; ring

private lemma H3Expr_sign_setup {d : ℕ} (hd : 1 ≤ d) (m : ℝ) {β : ℝ} (hβ : 0 < β) :
    let A := 1 / (m - 1) + ((d : ℝ) - 1) / 2
    let w : ℝ → ℝ := fun u ↦ Real.cosh (|A + 1 / 2| * u) *
      (Real.cosh β - Real.cosh u) ^ (((d : ℝ) - 2) / 2)
    let f : ℝ → ℝ := fun u ↦ Real.cosh β - Real.cosh u
    let g : ℝ → ℝ := fun u ↦ Real.cosh (|A - 1 / 2| * u) / Real.cosh (|A + 1 / 2| * u)
    (∀ u ∈ Ioo 0 β, 0 < w u) ∧ IntegrableOn w (Ioo 0 β) ∧
    IntegrableOn (fun u ↦ w u * f u) (Ioo 0 β) ∧ IntegrableOn (fun u ↦ w u * g u) (Ioo 0 β) ∧
    IntegrableOn (fun u ↦ w u * f u * g u) (Ioo 0 β) ∧ StrictAntiOn f (Ioo 0 β) := by
  intro A w f g; have hd2 : 1 ≤ d + 2 := by omega
  have hcast : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; rfl
  refine ⟨fun u hu ↦ mul_pos (Real.cosh_pos _) (Real.rpow_pos_of_pos
      (cosh_sub_cosh_pos_of_mem_Ioo ⟨by linarith [hu.1, hu.2], hu.2⟩) _), ?_, ?_, ?_, ?_, ?_⟩
  · refine (integrableOn_cosh_mul_cosh_sub_cosh_rpow hd (1 / (m - 1)) hβ).congr_fun
      (fun u _ ↦ by dsimp only [w, A]; rw [cosh_abs_mul]; congr 2; ring) measurableSet_Ioo
  · refine (integrableOn_cosh_mul_cosh_sub_cosh_rpow hd2 (1 / (m - 1) - 1) hβ).congr_fun
      (fun u hu ↦ by
        dsimp only [w, f, A]; rw [cosh_abs_mul, mul_assoc, cosh_sub_cosh_rpow_mul hu, hcast]
        congr 2 <;> ring) measurableSet_Ioo
  · refine (integrableOn_cosh_mul_cosh_sub_cosh_rpow hd (1 / (m - 1) - 1) hβ).congr_fun
      (fun u _ ↦ by
        dsimp only [w, g, A]; rw [cosh_abs_mul, cosh_abs_mul,
          show (1 / (m - 1) - 1 + (d : ℝ) / 2) * u =
            (1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2) * u by ring]
        field_simp [(Real.cosh_pos _).ne']) measurableSet_Ioo
  · refine (integrableOn_cosh_mul_cosh_sub_cosh_rpow hd2 (1 / (m - 1) - 2) hβ).congr_fun
      (fun u hu ↦ by
        dsimp only [w, f, g, A]; rw [cosh_abs_mul, cosh_abs_mul, hcast,
          show (1 / (m - 1) - 2 + ((d : ℝ) + 2) / 2) * u =
            (1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2) * u by ring,
          show (((d : ℝ) + 2) - 2) / 2 = (d : ℝ) / 2 by ring, ← cosh_sub_cosh_rpow_mul hu]
        field_simp [(Real.cosh_pos _).ne']) measurableSet_Ioo
  · exact fun _ hu _ hv huv ↦ by
      dsimp only [f]; linarith [strictMonoOn_cosh_Ici hu.1.le hv.1.le huv]

/-- Strict positivity of `H3Expr d m β` when `A = 1 / (m - 1) + (d - 1) / 2 < 0`. -/
theorem H3Expr_pos_of_A_neg {d : ℕ} (hd : 1 ≤ d) {m β : ℝ} (hβ : 0 < β)
    (hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0) : 0 < H3Expr d m β := by
  have hlt : |1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2| <
      |1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2| := by rw [← sq_lt_sq]; nlinarith
  obtain ⟨hwp, hw, hwf, hwg, hwfg, hf⟩ := H3Expr_sign_setup hd m hβ
  rw [H3Expr_eq_chebyshev m β]
  exact chebyshev_strict_pos_of_anti_mono hβ hwp hw hwf hwg hwfg hf
    ((cosh_div_cosh_strictMonoOn (abs_nonneg _) hlt).mono fun _ h ↦ h.1)

/-- Vanishing of `H3Expr d m β` when `A = 1 / (m - 1) + (d - 1) / 2 = 0`. -/
theorem H3Expr_eq_zero_of_A_zero {d : ℕ} {m β : ℝ}
    (hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 = 0) : H3Expr d m β = 0 := by
  rw [H3Expr_eq_chebyshev m β]
  have habs : |1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2| =
      |1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2| := by rw [hA]; norm_num
  have hg1 : ∀ u : ℝ,
      Real.cosh (|1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2| * u) /
        Real.cosh (|1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2| * u) = 1 := fun u ↦ by
    rw [habs, div_self (Real.cosh_pos _).ne']
  simp only [hg1, mul_one]; ring

/-- Strict negativity of `H3Expr d m β` when `A = 1 / (m - 1) + (d - 1) / 2 > 0`. -/
theorem H3Expr_neg_of_A_pos {d : ℕ} (hd : 1 ≤ d) {m β : ℝ} (hβ : 0 < β)
    (hA : 0 < 1 / (m - 1) + ((d : ℝ) - 1) / 2) : H3Expr d m β < 0 := by
  have hlt : |1 / (m - 1) + ((d : ℝ) - 1) / 2 - 1 / 2| <
      |1 / (m - 1) + ((d : ℝ) - 1) / 2 + 1 / 2| := by rw [← sq_lt_sq]; nlinarith
  obtain ⟨hwp, hw, hwf, hwg, hwfg, hf⟩ := H3Expr_sign_setup hd m hβ
  rw [H3Expr_eq_chebyshev m β]
  exact chebyshev_strict_neg_of_anti_anti hβ hwp hw hwf hwg hwfg hf
    ((cosh_div_cosh_strictAntiOn (abs_nonneg _) hlt).mono fun _ h ↦ h.1)

private lemma deriv_HFun_prefactor_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hη : 1 < η) :
    0 < HFun d m η * ((m - 2) / (m - 1)) /
      (thetaIntegral0 (d + 2) (1 / (m - 1) - 1) η * thetaIntegral0 d (1 / (m - 1)) η) :=
  div_pos (mul_pos (HFun_pos hd hm₀ hm₁ hη) (div_pos_of_neg_of_neg (by linarith) (by linarith)))
    (mul_pos (thetaIntegral0_pos (d + 2) _ hη) (thetaIntegral0_pos d _ hη))

/-- Lemma 3.1 (derivative sign, `A < 0`): `H'(η) > 0` for `η > 1`. -/
theorem deriv_HFun_pos_of_A_neg {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0) (hη : 1 < η) :
    0 < deriv (HFun d m) η := by
  obtain ⟨β, hβ, rfl⟩ := exists_beta_cosh_div_sinh_eq hη
  rw [deriv_HFun_eq_mul_H1Expr hd hm₀ hm₁ hη, H1Expr_cosh_div_sinh hd hβ, mul_div_right_comm]
  exact mul_pos (deriv_HFun_prefactor_pos hd hm₀ hm₁ hη)
    (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hβ) _)) (H3Expr_pos_of_A_neg hd hβ hA))

/-- Lemma 3.1 (derivative sign, `A = 0`): `H'(η) = 0` for `η > 1`. -/
theorem deriv_HFun_eq_zero_of_A_zero {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 = 0) (hη : 1 < η) :
    deriv (HFun d m) η = 0 := by
  obtain ⟨β, hβ, rfl⟩ := exists_beta_cosh_div_sinh_eq hη
  rw [deriv_HFun_eq_mul_H1Expr hd hm₀ hm₁ hη, H1Expr_cosh_div_sinh hd hβ,
    H3Expr_eq_zero_of_A_zero hA, mul_zero, mul_zero, zero_div]

/-- Lemma 3.1 (derivative sign, `A > 0`): `H'(η) < 0` for `η > 1`. -/
theorem deriv_HFun_neg_of_A_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hA : 0 < 1 / (m - 1) + ((d : ℝ) - 1) / 2) (hη : 1 < η) :
    deriv (HFun d m) η < 0 := by
  obtain ⟨β, hβ, rfl⟩ := exists_beta_cosh_div_sinh_eq hη
  rw [deriv_HFun_eq_mul_H1Expr hd hm₀ hm₁ hη, H1Expr_cosh_div_sinh hd hβ, mul_div_right_comm]
  exact mul_neg_of_pos_of_neg (deriv_HFun_prefactor_pos hd hm₀ hm₁ hη)
    (mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hβ) _)) (H3Expr_neg_of_A_pos hd hβ hA))

private lemma A_neg_of_gt {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m)
    (hm₂ : m < 1) : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h2 : (1 - m) * ((d : ℝ) - 1) < 2 := (lt_div_iff₀ hd1).mp (by linarith)
  have h3 : 1 / (m - 1) < -(((d : ℝ) - 1) / 2) := by
    rw [div_lt_iff_of_neg (by linarith)]; linarith
  linarith

private lemma A_pos_of_lt {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    0 < 1 / (m - 1) + ((d : ℝ) - 1) / 2 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h2 : 2 < (1 - m) * ((d : ℝ) - 1) := (div_lt_iff₀ hd1).mp (by linarith)
  have h3 : -(((d : ℝ) - 1) / 2) < 1 / (m - 1) := by
    rw [lt_div_iff_of_neg (by linarith [div_pos two_pos hd1])]; linarith
  linarith

private lemma A_zero_of_eq {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : m = 1 - 2 / ((d : ℝ) - 1)) :
    1 / (m - 1) + ((d : ℝ) - 1) / 2 = 0 := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [hm]; field_simp [hd1]; ring

private lemma sub_two_div_pred_nonneg {d : ℕ} (hd : 3 ≤ d) : 0 ≤ 1 - 2 / ((d : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  linarith [(div_le_one (by linarith)).mpr h]

private lemma sub_two_div_pred_lt_sub_two_div {d : ℕ} (hd : 2 ≤ d) :
    1 - 2 / ((d : ℝ) - 1) < 1 - 2 / (d : ℝ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have : 2 / (d : ℝ) < 2 / ((d : ℝ) - 1) := by gcongr; linarith
  linarith

/-- Lemma 3.1: `H(η)` is strictly increasing on `(1, ∞)` whenever
`d ≥ 1`, `0 < m < 1`, and `1 / (m - 1) + (d - 1) / 2 < 0`. -/
theorem HFun_strictMonoOn_Ioi {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0) : StrictMonoOn (HFun d m) (Ioi 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm₁ hη).differentiableAt.continuousAt.continuousWithinAt)
    (fun _ hη ↦ deriv_HFun_pos_of_A_neg hd hm₀ hm₁ hA (by simpa [interior_Ioi] using hη))

/-- Lemma 3.1 on `[1, ∞)` in Case ii (`d ≥ 3`, `1 - 2 / (d - 1) < m < 1 - 2 / d`). -/
theorem HFun_strictMonoOn_Ici {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    StrictMonoOn (HFun d m) (Ici 1) := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ : 0 < m := lt_of_le_of_lt (sub_two_div_pred_nonneg hd) hm₁
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact strictMonoOn_of_deriv_pos (convex_Ici 1) (continuousOn_HFun_Ici hd1 hm₂) fun _ hη ↦
    deriv_HFun_pos_of_A_neg hd1 hm₀ hm_lt1 (A_neg_of_gt (by omega) hm₁ hm_lt1)
      (by simpa [interior_Ici] using hη)

/-- Lemma 3.1: `H(η)` is strictly decreasing on `(1, ∞)` for `d ≥ 3`,
`0 < m < 1 - 2 / (d - 1)`. -/
theorem HFun_strictAntiOn_Ioi {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : StrictAntiOn (HFun d m) (Ioi 1) := by
  have hd1 : 1 ≤ d := by omega
  have hm_lt1 : m < 1 := lt_trans (lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega)))
    (by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))])
  exact strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm_lt1 hη).differentiableAt.continuousAt.continuousWithinAt)
    (fun _ hη ↦ deriv_HFun_neg_of_A_pos hd1 hm₀ hm_lt1 (A_pos_of_lt (by omega) hm)
      (by simpa [interior_Ioi] using hη))

/-- Lemma 3.1 on `[1, ∞)` in Case iii (`d ≥ 3`, `0 < m < 1 - 2 / (d - 1)`). -/
theorem HFun_strictAntiOn_Ici {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : StrictAntiOn (HFun d m) (Ici 1) := by
  have hd1 : 1 ≤ d := by omega
  have hm_lt : m < 1 - 2 / (d : ℝ) := lt_trans hm (sub_two_div_pred_lt_sub_two_div (by omega))
  have hm_lt1 : m < 1 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd1 : (0 : ℝ) < (d : ℝ))]
  exact strictAntiOn_of_deriv_neg (convex_Ici 1) (continuousOn_HFun_Ici hd1 hm_lt) fun _ hη ↦
    deriv_HFun_neg_of_A_pos hd1 hm₀ hm_lt1 (A_pos_of_lt (by omega) hm)
      (by simpa [interior_Ici] using hη)

/-- Lemma 3.1 (`\label{lem:H-monotone}`, critical exponent `m = 1 - 2 / (d - 1)` for `d ≥ 4`):
`H(η)` is constant on `(1, ∞)` and equals `κ₁⁻¹`. -/
theorem HFun_const_on_Ioi {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm : m = 1 - 2 / ((d : ℝ) - 1)) :
    ∀ η ∈ Ioi 1, HFun d m η = (kappa1 d m)⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_gt : (2 : ℝ) < (d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hm₀ : 0 < m := by rw [hm]; linarith [(div_lt_one (by linarith)).mpr hd_gt]
  have hm₁ : m < 1 := by rw [hm]; linarith [div_pos two_pos (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
  have hcont : ContinuousOn (HFun d m) (Ioi 1) :=
    fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm₁ hη).differentiableAt.continuousAt.continuousWithinAt
  have hmono : MonotoneOn (HFun d m) (Ioi 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 1) hcont
      (fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm₁
        (by simpa [interior_Ioi] using hη)).differentiableAt.differentiableWithinAt)
      (fun _ hη ↦ le_of_eq (deriv_HFun_eq_zero_of_A_zero hd1 hm₀ hm₁ (A_zero_of_eq hd2 hm)
        (by simpa [interior_Ioi] using hη)).symm)
  have hanti : AntitoneOn (HFun d m) (Ioi 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 1) hcont
      (fun _ hη ↦ (hasDerivAt_HFun d hm₀ hm₁
        (by simpa [interior_Ioi] using hη)).differentiableAt.differentiableWithinAt)
      (fun _ hη ↦ le_of_eq (deriv_HFun_eq_zero_of_A_zero hd1 hm₀ hm₁ (A_zero_of_eq hd2 hm)
        (by simpa [interior_Ioi] using hη)))
  have hconst : ∀ x ∈ Ioi (1 : ℝ), ∀ y ∈ Ioi (1 : ℝ), HFun d m x = HFun d m y := fun x hx y hy ↦ by
    rcases le_total x y with h | h
    · exact le_antisymm (hmono hx hy h) (hanti hx hy h)
    · exact le_antisymm (hanti hy hx h) (hmono hy hx h)
  intro η hη
  have hev : (fun x : ℝ ↦ HFun d m x) =ᶠ[atTop] fun _ ↦ HFun d m η := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx; exact hconst x hx η hη
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) (tendsto_HFun_atTop hd1 hm₀ hm₁)

/-! ### Erratum 1: Strict monotonicity for `d ∈ {1, 2}` and disproof of Remark 3.1 -/

/-- For `d ∈ {1, 2}` and every `0 < m < 1`, `H(η)` is strictly increasing on `(1, ∞)`. -/
theorem HFun_strictMonoOn_Ioi_of_le_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {m : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) : StrictMonoOn (HFun d m) (Ioi 1) := by
  have hd_le : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
  have h1 : 1 / (m - 1) < -1 := by rw [div_lt_iff_of_neg (by linarith : m - 1 < 0)]; linarith
  exact HFun_strictMonoOn_Ioi hd1 hm₀ hm₁ (by linarith)

/-- Concrete disproof of Remark 3.1: at `d = 2`, `m = 1 / 2`, `H` is not
strictly decreasing on `(1, ∞)`. -/
theorem not_strictAntiOn_HFun_d2_half : ¬ StrictAntiOn (HFun 2 (1 / 2)) (Ioi 1) := by
  intro hanti
  have hmono := HFun_strictMonoOn_Ioi_of_le_two (d := 2) (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := hmono (by norm_num : (2 : ℝ) ∈ Ioi 1) (by norm_num : (3 : ℝ) ∈ Ioi 1) (by norm_num)
  have h2 := hanti (by norm_num : (2 : ℝ) ∈ Ioi 1) (by norm_num : (3 : ℝ) ∈ Ioi 1) (by norm_num)
  linarith


end Papers.arxiv_2512_18358

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Factorization
public import Papers.arxiv_2510_17329.Enhancement
public import Papers.arxiv_2510_17329.WienerHopf
public import Papers.arxiv_2510_17329.Survival
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Pollaczek--Spitzer Contour Integral Representations

Formalizes Section 2.4 (`\ref{Fcontour}`--`\ref{ggcontour}`, equations `(2.35)`--`(2.40)`) of
`paper.tex` (`arXiv:2510.17329v1`): unit-disk nonvanishing and
factorization `(2.35)`, contour sum formula (`\ref{Fcontour}`, `(2.36)`), Cauchy principal-value
integration by parts `(2.37)`, and Pollaczek--Spitzer representations of `ĝ(z)` (`\ref{gcontour}`,
`(2.38)`) and `Ĝ(z)` (`\ref{ggcontour}`, `(2.40)`).

## Main declarations

* `Papers.«arxiv-2510.17329».survivalGenFun_ne_zero`,
  `Papers.«arxiv-2510.17329».exp_neg_contour_of_survivalGenFun`,
  `Papers.«arxiv-2510.17329».log_ratio_survivalGenFun_of_real`: unit-disk nonvanishing and
  logarithmic root factorization of `ℰ^2 / ĝ(z)`.
* `Papers.«arxiv-2510.17329».contourSum_formula`,
  `Papers.«arxiv-2510.17329».contourSum_formula_pv`: symmetrized and principal-value unit-circle
  contour integral identities for `F(1) + ∑_a F(-z_a)`.
* `Papers.«arxiv-2510.17329».contour_log_ibp`: principal-value integration by parts on the unit
  circle for `log (1 - z y)` against `ϕ'(y) / ϕ(y)`.
* `Papers.«arxiv-2510.17329».survivalGenFun_eq_contour`,
  `Papers.«arxiv-2510.17329».homWienerHopfGenFun_eq_contour`: discrete Pollaczek--Spitzer
  contour integral formulas for `ĝ(z)` and `Ĝ(z)`.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.4 (`\ref{Fcontour}`--`\ref{ggcontour}`, eqs. `(2.35)`--`(2.40)`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Unit-Disk Nonvanishing and Exponential-Logarithmic Product Identity -/

private lemma one_sub_mul_re_pos {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    0 < (1 - z * w).re := by
  have hzw : ‖z * w‖ < 1 := (norm_mul_le z w).trans_lt <| by nlinarith [norm_nonneg z]
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.abs_re_le_norm (z * w), le_abs_self (z * w).re]

private lemma one_sub_mul_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) : 1 - z * w ≠ 0 :=
  fun h ↦ lt_irrefl 0 <| by simpa [h] using one_sub_mul_re_pos hz hw

private lemma one_add_mul_re_pos {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    0 < (1 + z * w).re := by
  simpa [sub_eq_add_neg, mul_neg] using one_sub_mul_re_pos hz (by simpa using hw : ‖-w‖ ≤ 1)

private lemma one_add_mul_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) : 1 + z * w ≠ 0 :=
  fun h ↦ lt_irrefl 0 <| by simpa [h] using one_add_mul_re_pos hz hw

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  simpa using one_sub_mul_ne_zero hz (by simp : ‖(1 : ℂ)‖ ≤ 1)

private lemma enhancementFactor_ne_zero_complex {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : (enhancementFactor hρ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by linarith [one_le_enhancementFactor hρ])

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero]

private lemma inv_two_pi_I_mul_I :
    (1 / (2 * Real.pi * Complex.I)) * Complex.I = (1 / (2 * Real.pi) : ℂ) := by
  field_simp [two_pi_I_ne_zero]

/-- Nonvanishing of the survival generating series `ĝ(z)` on the open unit disk. -/
theorem survivalGenFun_ne_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    survivalGenFun hρ z ≠ 0 := by
  rcases exists_rootFactorization hρ with ⟨rf⟩; rw [survivalGenFun_eq hρ rf hz]
  exact div_ne_zero (pow_ne_zero 2 (enhancementFactor_ne_zero_complex hρ)) <| mul_ne_zero
    (one_sub_ne_zero_of_norm_lt_one hz)
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ one_add_mul_ne_zero hz (rf.norm_lt_one a).le)

/-- Exponential-logarithmic factorization of `ℰ^2 / ĝ(z)` on the open unit disk. -/
theorem exp_neg_contour_of_survivalGenFun {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (Complex.log (1 - z) + ∑ a : Fin (K - 1), Complex.log (1 + z * rf.roots a)) =
      (enhancementFactor hρ ^ 2 : ℂ) / survivalGenFun hρ z := by
  have h1z := one_sub_ne_zero_of_norm_lt_one hz
  have hza : ∀ a, 1 + z * rf.roots a ≠ 0 := fun a ↦ one_add_mul_ne_zero hz (rf.norm_lt_one a).le
  rw [Complex.exp_add, Complex.exp_sum, Complex.exp_log h1z,
    Finset.prod_congr rfl (fun a _ ↦ Complex.exp_log (hza a)), survivalGenFun_eq hρ rf hz]
  field_simp [enhancementFactor_ne_zero_complex hρ, h1z,
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ hza a]

/-- Principal-branch logarithm of `ℰ^2 / ĝ(x)` for real `x` in the open unit interval. -/
theorem log_ratio_survivalGenFun_of_real {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) {x : ℝ} (hx : |x| < 1) :
    Complex.log ((enhancementFactor hρ ^ 2 : ℂ) / survivalGenFun hρ (x : ℂ)) =
      Complex.log (1 - (x : ℂ)) + ∑ a : Fin (K - 1), Complex.log (1 + (x : ℂ) * rf.roots a) := by
  have hxz : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  rw [← exp_neg_contour_of_survivalGenFun hρ rf hxz]
  have him1 : (Complex.log (1 - (x : ℂ))).im = 0 := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, Complex.log_im,
      Complex.arg_ofReal_of_nonneg (by linarith [abs_lt.mp hx])]
  have him2 : (∑ a : Fin (K - 1), Complex.log (1 + (x : ℂ) * rf.roots a)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, starRingEnd_apply, star_sum]
    have hconj : ∀ a : Fin (K - 1), star (Complex.log (1 + (x : ℂ) * rf.roots a)) =
        Complex.log (1 + (x : ℂ) * star (rf.roots a)) := fun a ↦ by
      have harg : (1 + (x : ℂ) * rf.roots a).arg ≠ Real.pi := fun hpi ↦ by
        linarith [abs_le.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
          (Or.inl (one_add_mul_re_pos hxz (rf.norm_lt_one a).le))).le, Real.pi_pos]
      rw [← starRingEnd_apply, ← Complex.log_conj _ harg]
      congr 1; simp only [map_add, map_one, map_mul, Complex.conj_ofReal]; rfl
    simp_rw [hconj, Finset.sum_eq_multiset_sum]
    have hmap1 :
        Multiset.map (fun a : Fin (K - 1) ↦ Complex.log (1 + (x : ℂ) * star (rf.roots a)))
          Finset.univ.val =
          Multiset.map (fun w : ℂ ↦ Complex.log (1 + (x : ℂ) * w))
            (Multiset.map star (Multiset.map rf.roots Finset.univ.val)) := by
      simp [Function.comp_def]
    rw [hmap1, rootFactorization_conj_symm hρ rf, Multiset.map_map]
    rfl
  have hSim : (Complex.log (1 - (x : ℂ)) +
      ∑ a : Fin (K - 1), Complex.log (1 + (x : ℂ) * rf.roots a)).im = 0 := by
    simp only [Complex.add_im, him1, him2, add_zero]
  exact Complex.log_exp (by linarith [Real.pi_pos, hSim]) (by linarith [Real.pi_pos, hSim])

/-! ### Logarithmic Derivative of `ϕ` and Contour Sum Formula (`\ref{Fcontour}`) -/

private lemma charLaurent_logDeriv {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {y : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hy_in : ∀ a : Fin (K - 1), y + rf.roots a ≠ 0)
    (hy_out : ∀ a : Fin (K - 1), y + (rf.roots a)⁻¹ ≠ 0) :
    charLaurent K ρ y ≠ 0 ∧ deriv (charLaurent K ρ) y / charLaurent K ρ y + (K : ℂ) / y =
      2 / (y - 1) + ∑ a : Fin (K - 1), (1 / (y + rf.roots a) + 1 / (y + (rf.roots a)⁻¹)) := by
  let P : ℂ → ℂ := fun w ↦ ∏ a : Fin (K - 1), ((w + rf.roots a) * (w + (rf.roots a)⁻¹))
  let F : ℂ → ℂ := fun w ↦ (-(ρ K : ℂ)) / w ^ K * ((w - 1) ^ 2 * P w)
  have hchar : ∀ w : ℂ, w ≠ 0 → charLaurent K ρ w = F w := fun w hw ↦ by
    rw [charLaurent_eq_prod₁ K ρ rf hw]; dsimp [F, P]; ring
  have hP_ne : P y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ mul_ne_zero (hy_in a) (hy_out a)
  have hρK : -(ρ K : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hρ.pos_range.ne')
  have h1_ne : (y - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hy1)
  have hyK_ne : y ^ K ≠ 0 := pow_ne_zero K hy0
  refine ⟨by
      rw [hchar y hy0]; exact mul_ne_zero (div_ne_zero hρK hyK_ne) (mul_ne_zero h1_ne hP_ne),
    ?_⟩
  have hld_eq := (logDeriv_congr_nhds
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds hy0) hchar)).self_of_nhds
  have hF_ld : logDeriv F y = logDeriv (fun w : ℂ ↦ (-(ρ K : ℂ)) / w ^ K) y +
      logDeriv (fun w : ℂ ↦ (w - 1) ^ 2 * P w) y :=
    logDeriv_fun_mul y (div_ne_zero hρK hyK_ne) (mul_ne_zero h1_ne hP_ne)
      ((differentiableAt_const _).div (differentiableAt_pow K) hyK_ne) (by dsimp [P]; fun_prop)
  have h1_ld : logDeriv (fun w : ℂ ↦ (-(ρ K : ℂ)) / w ^ K) y = -((K : ℂ) / y) := by
    rw [logDeriv_fun_div (f := fun _ : ℂ ↦ -(ρ K : ℂ)) (g := fun w : ℂ ↦ w ^ K) y hρK hyK_ne
      (differentiableAt_const _) (by fun_prop), logDeriv_const,
      logDeriv_fun_pow (f := fun w : ℂ ↦ w) differentiableAt_id K, logDeriv_id']
    simp [div_eq_mul_inv]
  have h2_ld : logDeriv (fun w : ℂ ↦ (w - 1) ^ 2 * P w) y = 2 / (y - 1) + logDeriv P y := by
    rw [logDeriv_fun_mul y h1_ne hP_ne (by fun_prop) (by dsimp [P]; fun_prop),
      logDeriv_fun_pow (by fun_prop) 2, logDeriv_apply,
      ((hasDerivAt_id' y).sub_const (1 : ℂ)).deriv, mul_one_div]; simp
  have hP_ld : logDeriv P y =
      ∑ a : Fin (K - 1), (1 / (y + rf.roots a) + 1 / (y + (rf.roots a)⁻¹)) := by
    rw [logDeriv_fun_prod (s := Finset.univ)
      (f := fun a w ↦ (w + rf.roots a) * (w + (rf.roots a)⁻¹))
      (fun a _ ↦ mul_ne_zero (hy_in a) (hy_out a)) fun a _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [logDeriv_fun_mul y (hy_in a) (hy_out a) (by fun_prop) (by fun_prop), logDeriv_apply,
      logDeriv_apply, ((hasDerivAt_id' y).add_const _).deriv,
      ((hasDerivAt_id' y).add_const _).deriv]
  rw [← logDeriv_apply, hld_eq, hF_ld, h1_ld, h2_ld, hP_ld]; ring

private lemma exp_I_mul_norm (α : ℝ) : ‖Complex.exp (Complex.I * α)‖ = 1 := by
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_I_mul_norm (α : ℝ) : ‖Complex.exp (-(Complex.I * α))‖ = 1 := by
  simpa [mul_neg] using exp_I_mul_norm (-α)

private lemma exp_I_mul_mem_sphere (α : ℝ) :
    Complex.exp (Complex.I * α) ∈ Metric.sphere (0 : ℂ) 1 :=
  Metric.mem_sphere.mpr (by rw [dist_zero_right, exp_I_mul_norm])

private lemma exp_neg_I_mul_mem_sphere (α : ℝ) :
    Complex.exp (-(Complex.I * α)) ∈ Metric.sphere (0 : ℂ) 1 :=
  Metric.mem_sphere.mpr (by rw [dist_zero_right, exp_neg_I_mul_norm])

private lemma exp_I_two_pi_sub (α : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi - α : ℝ) : ℂ)) = Complex.exp (-(Complex.I * α)) := by
  rw [show Complex.I * ((2 * Real.pi - α : ℝ) : ℂ) = -(Complex.I * α) + 2 * Real.pi * Complex.I
    by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_I_mul_ne_one {α : ℝ} (h0 : 0 < α) (h2pi : α < 2 * Real.pi) :
    Complex.exp (Complex.I * α) ≠ 1 := fun h1 ↦ by
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
  have him := congrArg Complex.im hn; simp [Complex.mul_im, Complex.mul_re] at him
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
    nlinarith [Real.pi_pos]

private lemma exp_neg_I_mul_ne_one {α : ℝ} (h0 : 0 < α) (hpi : α ≤ Real.pi) :
    Complex.exp (-(Complex.I * α)) ≠ 1 := by
  rw [← exp_I_two_pi_sub]; exact exp_I_mul_ne_one (by linarith [Real.pi_pos]) (by linarith)

private lemma add_root_ne_zero_of_norm_eq_one {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    {y : ℂ} (hy : ‖y‖ = 1) (a : Fin (K - 1)) : y + rf.roots a ≠ 0 := fun h0 ↦ by
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
  rw [norm_neg, hy] at hn; linarith [rf.norm_lt_one a]

private lemma add_inv_root_ne_zero {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    {y : ℂ} (hy : ‖y‖ ≤ 1) (a : Fin (K - 1)) : y + (rf.roots a)⁻¹ ≠ 0 := fun h0 ↦ by
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0); rw [norm_neg] at hn
  linarith [(one_lt_inv₀ (rf.norm_pos a)).mpr (rf.norm_lt_one a), (norm_inv (rf.roots a)).symm]

private lemma continuousOn_sphere_of_diffContOnCl {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) : ContinuousOn F (Metric.sphere 0 1) :=
  hF.continuousOn.mono <| by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact Metric.sphere_subset_closedBall

private lemma integral_symm_two_pi_sub {f : ℝ → ℂ} {ε : ℝ}
    (hleft : IntervalIntegrable f volume ε Real.pi)
    (hright : IntervalIntegrable f volume Real.pi (2 * Real.pi - ε)) :
    ∫ α in ε..(2 * Real.pi - ε), f α = ∫ α in ε..Real.pi, (f α + f (2 * Real.pi - α)) := by
  have hsub : ∫ α in Real.pi..(2 * Real.pi - ε), f α = ∫ α in ε..Real.pi, f (2 * Real.pi - α) := by
    have h := (intervalIntegral.integral_comp_sub_left (a := ε) (b := Real.pi) f (2 * Real.pi)).symm
    rwa [show 2 * Real.pi - Real.pi = Real.pi by ring] at h
  have hright' : IntervalIntegrable (fun α ↦ f (2 * Real.pi - α)) volume ε Real.pi := by
    have h := (hright.comp_sub_left (2 * Real.pi)).symm
    rwa [show 2 * Real.pi - (2 * Real.pi - ε) = ε by ring,
      show 2 * Real.pi - Real.pi = Real.pi by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hsub,
    intervalIntegral.integral_add hleft hright']

private lemma circleIntegral_unit_eq_symm {h : ℂ → ℂ} (hh : ContinuousOn h (Metric.sphere 0 1)) :
    (1 / (2 * Real.pi * Complex.I)) * (∮ z in C(0, 1), h z) =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..Real.pi,
        (h (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α) +
          h (Complex.exp (-(Complex.I * α))) * Complex.exp (-(Complex.I * α))) := by
  let g : ℝ → ℂ := fun α ↦ h (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α)
  have hg : Continuous g :=
    (hh.comp_continuous (by fun_prop) exp_I_mul_mem_sphere).mul (by fun_prop)
  have hcircle : (∮ z in C(0, 1), h z) = Complex.I * ∫ α in (0 : ℝ)..(2 * Real.pi), g α := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    simp only [deriv_circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul, g]
    rw [mul_comm (α : ℂ) Complex.I]; ring
  have hsymm := integral_symm_two_pi_sub (ε := 0) (hg.intervalIntegrable 0 Real.pi)
    (by simpa using hg.intervalIntegrable Real.pi (2 * Real.pi))
  simp only [sub_zero] at hsymm
  rw [hcircle, hsymm, ← mul_assoc, inv_two_pi_I_mul_I]
  congr 1; exact intervalIntegral.integral_congr fun α _ ↦ by dsimp [g]; rw [exp_I_two_pi_sub]

private lemma diffContOnCl_slope_one {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1))
    (hF1 : DifferentiableAt ℂ F 1) :
    DiffContOnCl ℂ (Function.update (fun y ↦ (F y - F 1) / (y - 1)) 1 (deriv F 1))
      (Metric.ball 0 1) := by
  let g : ℂ → ℂ := Function.update (fun y ↦ (F y - F 1) / (y - 1)) 1 (deriv F 1)
  have hne1 : ∀ y ∈ Metric.ball (0 : ℂ) 1, y ≠ 1 := fun y hy h ↦ by
    rw [Metric.mem_ball, dist_zero_right, h, norm_one] at hy; exact lt_irrefl 1 hy
  refine ⟨((hF.differentiableOn.sub (differentiableOn_const _)).div
      (differentiableOn_id.sub (differentiableOn_const _)) fun y hy h0 ↦
        hne1 y hy (sub_eq_zero.mp h0)).congr fun y hy ↦ Function.update_of_ne (hne1 y hy) _ _, ?_⟩
  have hF_cl := hF.continuousOn; rw [closure_ball (0 : ℂ) one_ne_zero] at hF_cl ⊢; intro y hy
  by_cases hy1 : y = 1
  · subst hy1
    have htend : Tendsto g (nhdsWithin 1 {1}ᶜ) (nhds (g 1)) := by
      rw [show g 1 = deriv F 1 from Function.update_self 1 _ _]
      refine (hasDerivAt_iff_tendsto_slope.mp hF1.hasDerivAt).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      dsimp [g]; rw [slope_def_field, Function.update_of_ne (hw : w ≠ 1)]
    exact ContinuousAt.continuousWithinAt <| by
      rw [ContinuousAt, ← nhdsNE_sup_pure]; exact htend.sup (tendsto_pure_nhds g 1)
  · refine (((hF_cl y hy).sub continuousWithinAt_const).div
      (continuousWithinAt_id.sub continuousWithinAt_const)
      (sub_ne_zero.mpr hy1)).congr_of_eventuallyEq ?_ (Function.update_of_ne hy1 _ _)
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hy1)] with w hw
    exact Function.update_of_ne hw _ _

private lemma tendsto_intervalIntegral_sub_endpoints {k : ℝ → ℂ}
    (hk : IntervalIntegrable k volume 0 (2 * Real.pi)) :
    Tendsto (fun ε : ℝ ↦ ∫ α in ε..(2 * Real.pi - ε), k α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ α in (0 : ℝ)..(2 * Real.pi), k α)) := by
  let P : ℝ → ℂ := fun x ↦ ∫ α in (0 : ℝ)..x, k α
  have hP : ContinuousOn P (Set.Icc 0 (2 * Real.pi)) := by
    simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using
      intervalIntegral.continuousOn_primitive_interval' hk (Set.left_mem_uIcc (a := (0 : ℝ)))
  have hI : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo 0 Real.pi :=
    Ioo_mem_nhdsGT Real.pi_pos
  have hL : Tendsto P (nhdsWithin 0 (Set.Ioi 0)) (nhds (P 0)) :=
    (hP 0 (Set.left_mem_Icc.mpr (by positivity))).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
        hI.mono fun ε hε ↦ ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩⟩
  have hR0 : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 2 * Real.pi - ε) 0 := by fun_prop
    simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ε : ℝ ↦ P (2 * Real.pi - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P (2 * Real.pi))) :=
    (hP (2 * Real.pi) (Set.right_mem_Icc.mpr (by positivity))).tendsto.comp <|
      tendsto_nhdsWithin_iff.mpr ⟨hR0,
        hI.mono fun ε hε ↦ ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩⟩
  have hsub := hR.sub hL; simp only [P, intervalIntegral.integral_same, sub_zero] at hsub
  have hu : Set.uIcc 0 (2 * Real.pi) = Set.Icc 0 (2 * Real.pi) := Set.uIcc_of_le (by positivity)
  refine hsub.congr' (hI.mono fun ε hε ↦ intervalIntegral.integral_interval_sub_left
    (hk.mono_set (by rw [Set.uIcc_of_le (by linarith [hε.2, Real.pi_pos]), hu]
                     exact Set.Icc_subset_Icc_right (by linarith [hε.1])))
    (hk.mono_set (by rw [Set.uIcc_of_le hε.1.le, hu]
                     exact Set.Icc_subset_Icc_right (by linarith [hε.2, Real.pi_pos]))))

private noncomputable def contourRegPart {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    (F : ℂ → ℂ) (y : ℂ) : ℂ :=
  2 * Function.update (fun w ↦ (F w - F 1) / (w - 1)) 1 (deriv F 1) y +
    ∑ a : Fin (K - 1), (F y / (y + rf.roots a) + F y / (y + (rf.roots a)⁻¹))

private noncomputable def contourRegIntegrand {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    (F : ℂ → ℂ) (α : ℝ) : ℂ :=
  2 * F 1 + (contourRegPart rf F (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α) +
    contourRegPart rf F (Complex.exp (-(Complex.I * α))) * Complex.exp (-(Complex.I * α)))

private lemma continuousOn_logDeriv_shifted_Icc {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 Real.pi) :
    ContinuousOn (fun α : ℝ ↦ let y := Complex.exp (Complex.I * α)
      deriv (charLaurent K ρ) y / charLaurent K ρ y + (K : ℂ) / y) (Set.Icc ε (2 * Real.pi - ε)) :=
  ContinuousOn.congr (ContinuousOn.add
    (continuousOn_const.div ((Continuous.continuousOn (by fun_prop)).sub continuousOn_const)
      fun α hα ↦ sub_ne_zero.mpr (exp_I_mul_ne_one (lt_of_lt_of_le hε.1 hα.1)
        (lt_of_le_of_lt hα.2 (by linarith [hε.1]))))
    (continuousOn_finsetSum Finset.univ fun a _ ↦
      (continuousOn_const.div ((Continuous.continuousOn (by fun_prop)).add continuousOn_const)
        fun α _ ↦ add_root_ne_zero_of_norm_eq_one rf (exp_I_mul_norm α) a).add
      (continuousOn_const.div ((Continuous.continuousOn (by fun_prop)).add continuousOn_const)
        fun α _ ↦ add_inv_root_ne_zero rf (exp_I_mul_norm α).le a)))
    fun α hα ↦ (charLaurent_logDeriv hρ rf (Complex.exp_ne_zero _)
      (exp_I_mul_ne_one (lt_of_lt_of_le hε.1 hα.1) (lt_of_le_of_lt hα.2 (by linarith [hε.1])))
      (add_root_ne_zero_of_norm_eq_one rf (exp_I_mul_norm α))
      (add_inv_root_ne_zero rf (exp_I_mul_norm α).le)).2

private lemma continuousOn_contourIntegrand_Icc {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 Real.pi) :
    ContinuousOn (fun α : ℝ ↦ let y := Complex.exp (Complex.I * α)
      F y * (deriv (charLaurent K ρ) y / charLaurent K ρ y + (K : ℂ) / y) * y)
      (Set.Icc ε (2 * Real.pi - ε)) :=
  (((continuousOn_sphere_of_diffContOnCl hF).comp_continuous (by fun_prop)
    exp_I_mul_mem_sphere).continuousOn.mul (continuousOn_logDeriv_shifted_Icc hρ rf hε)).mul
    (by fun_prop)

private lemma contourSum_regular_piece {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) (hF1 : DifferentiableAt ℂ F 1) :
    Continuous (contourRegIntegrand rf F) ∧
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..Real.pi, contourRegIntegrand rf F α =
        F 1 + ∑ a : Fin (K - 1), F (-rf.roots a) := by
  let g₁ := Function.update (fun y ↦ (F y - F 1) / (y - 1)) 1 (deriv F 1)
  have hg₁ := diffContOnCl_slope_one hF hF1
  have hF_sph := continuousOn_sphere_of_diffContOnCl hF
  have hg₁_sph := continuousOn_sphere_of_diffContOnCl hg₁
  have hc_in : ∀ a : Fin (K - 1), ContinuousOn (fun z ↦ F z / (z + rf.roots a))
      (Metric.sphere 0 1) := fun a ↦ hF_sph.div (continuousOn_id.add continuousOn_const)
    fun y hy ↦ add_root_ne_zero_of_norm_eq_one rf
      (by rwa [Metric.mem_sphere, dist_zero_right] at hy) a
  have hc_out : ∀ a : Fin (K - 1), ContinuousOn (fun z ↦ F z / (z + (rf.roots a)⁻¹))
      (Metric.sphere 0 1) := fun a ↦ hF_sph.div (continuousOn_id.add continuousOn_const)
    fun y hy ↦ add_inv_root_ne_zero rf
      (by rw [Metric.mem_sphere, dist_zero_right] at hy; exact hy.le) a
  have hS_sph : ContinuousOn (contourRegPart rf F) (Metric.sphere 0 1) :=
    (hg₁_sph.const_mul 2).add
      (continuousOn_finsetSum Finset.univ fun a _ ↦ (hc_in a).add (hc_out a))
  have hS_cont : Continuous (fun α : ℝ ↦
      contourRegPart rf F (Complex.exp (Complex.I * α)) * Complex.exp (Complex.I * α) +
        contourRegPart rf F (Complex.exp (-(Complex.I * α))) * Complex.exp (-(Complex.I * α))) :=
    ((hS_sph.comp_continuous (by fun_prop) exp_I_mul_mem_sphere).mul (by fun_prop)).add
      ((hS_sph.comp_continuous (by fun_prop) exp_neg_I_mul_mem_sphere).mul (by fun_prop))
  refine ⟨continuous_const.add hS_cont, ?_⟩
  change (1 / (2 * Real.pi : ℂ)) * ∫ α in (0 : ℝ)..Real.pi, (2 * F 1 + _) = _
  rw [intervalIntegral.integral_add intervalIntegrable_const (hS_cont.intervalIntegrable _ _),
    mul_add, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    show (1 / (2 * Real.pi : ℂ)) * ((Real.pi : ℂ) * (2 * F 1)) = F 1 by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; field_simp [hpi],
    ← circleIntegral_unit_eq_symm hS_sph]
  have hci_sum : ∀ a, CircleIntegrable
      (fun z ↦ F z / (z + rf.roots a) + F z / (z + (rf.roots a)⁻¹)) 0 1 := fun a ↦
    ((hc_in a).circleIntegrable zero_le_one).add ((hc_out a).circleIntegrable zero_le_one)
  have hcirc_add : (∮ z in C(0, 1), contourRegPart rf F z) = (∮ z in C(0, 1), 2 * g₁ z) +
      ∑ a : Fin (K - 1), ((∮ z in C(0, 1), F z / (z + rf.roots a)) +
        ∮ z in C(0, 1), F z / (z + (rf.roots a)⁻¹)) := by
    rw [show contourRegPart rf F = fun z ↦ 2 * g₁ z +
          ∑ a : Fin (K - 1), (F z / (z + rf.roots a) + F z / (z + (rf.roots a)⁻¹)) from rfl,
      circleIntegral.integral_add ((hg₁_sph.const_mul 2).circleIntegrable zero_le_one)
        (CircleIntegrable.fun_sum _ fun a _ ↦ hci_sum a),
      circleIntegral.integral_fun_sum fun a _ ↦ hci_sum a]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦
      circleIntegral.integral_add ((hc_in a).circleIntegrable zero_le_one)
        ((hc_out a).circleIntegrable zero_le_one)
  have hg_zero : (∮ z in C(0, 1), 2 * g₁ z) = 0 := by
    simpa [smul_eq_mul] using (hg₁.const_smul (2 : ℂ)).circleIntegral_eq_zero zero_le_one
  have hout_zero : ∀ a : Fin (K - 1), (∮ z in C(0, 1), F z / (z + (rf.roots a)⁻¹)) = 0 := fun a ↦ by
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z + (rf.roots a)⁻¹ ≠ 0 := fun z hz ↦
      add_inv_root_ne_zero rf (by rwa [Metric.mem_closedBall, dist_zero_right] at hz) a
    have hc := hF.continuousOn; rw [closure_ball (0 : ℂ) one_ne_zero] at hc
    exact (DiffContOnCl.mk
      (hF.differentiableOn.div (differentiableOn_id.add (differentiableOn_const _))
        fun z hz ↦ hne z (Metric.ball_subset_closedBall hz))
      (by rw [closure_ball (0 : ℂ) one_ne_zero]
          exact hc.div (continuousOn_id.add continuousOn_const) hne)).circleIntegral_eq_zero
      zero_le_one
  have hin_val : ∀ a : Fin (K - 1), (∮ z in C(0, 1), F z / (z + rf.roots a)) =
      (2 * Real.pi * Complex.I) * F (-rf.roots a) := fun a ↦ by
    have hci' := hF.circleIntegral_sub_inv_smul (by
      rw [Metric.mem_ball, dist_zero_right, norm_neg]; exact rf.norm_lt_one a)
    rwa [show (fun z : ℂ ↦ (z - (-rf.roots a))⁻¹ • F z) = fun z ↦ F z / (z + rf.roots a) from
      funext fun z ↦ by rw [sub_neg_eq_add, smul_eq_mul, inv_mul_eq_div], smul_eq_mul] at hci'
  rw [hcirc_add, hg_zero, zero_add]; simp_rw [hout_zero, add_zero, hin_val, ← Finset.mul_sum]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

private lemma contourSum_integrand_eq_regular {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    (F : ℂ → ℂ) {α : ℝ} (h0 : 0 < α) (hpi : α ≤ Real.pi) :
    let y₁ := Complex.exp (Complex.I * α); let y₂ := Complex.exp (-(Complex.I * α))
    F y₁ * (deriv (charLaurent K ρ) y₁ / charLaurent K ρ y₁ + (K : ℂ) / y₁) * y₁ +
        F y₂ * (deriv (charLaurent K ρ) y₂ / charLaurent K ρ y₂ + (K : ℂ) / y₂) * y₂ =
      contourRegIntegrand rf F α := by
  intro y₁ y₂
  have hy₁_0 : y₁ ≠ 0 := Complex.exp_ne_zero _
  have hy₁_1 : y₁ ≠ 1 := exp_I_mul_ne_one h0 (lt_of_le_of_lt hpi (by linarith [Real.pi_pos]))
  have hy₂_1 : y₂ ≠ 1 := exp_neg_I_mul_ne_one h0 hpi
  have hd₁ := (charLaurent_logDeriv hρ rf hy₁_0 hy₁_1
    (add_root_ne_zero_of_norm_eq_one rf (exp_I_mul_norm α))
    (add_inv_root_ne_zero rf (exp_I_mul_norm α).le)).2
  have hd₂ := (charLaurent_logDeriv hρ rf (Complex.exp_ne_zero _) hy₂_1
    (add_root_ne_zero_of_norm_eq_one rf (exp_neg_I_mul_norm α))
    (add_inv_root_ne_zero rf (exp_neg_I_mul_norm α).le)).2
  have hpole : y₁ / (y₁ - 1) + y₂ / (y₂ - 1) = 1 := by
    have hy₂_inv : y₂ = y₁⁻¹ := by dsimp [y₁, y₂]; rw [Complex.exp_neg]
    have hy₁_inv_sub : y₁⁻¹ - 1 ≠ 0 := by rw [← hy₂_inv]; exact sub_ne_zero.mpr hy₂_1
    rw [hy₂_inv]; field_simp [hy₁_0, sub_ne_zero.mpr hy₁_1, hy₁_inv_sub]; ring
  have hid : ∀ y : ℂ, y ≠ 1 → F y * (2 / (y - 1) +
        ∑ a : Fin (K - 1), (1 / (y + rf.roots a) + 1 / (y + (rf.roots a)⁻¹))) * y =
      2 * F 1 * (y / (y - 1)) + contourRegPart rf F y * y := fun y hy1 ↦ by
    dsimp [contourRegPart]; rw [Function.update_of_ne hy1]
    have h1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
    rw [mul_add, add_mul, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      show F y * (2 / (y - 1)) * y =
        2 * F 1 * (y / (y - 1)) + 2 * ((F y - F 1) / (y - 1)) * y by field_simp [h1]; ring,
      Finset.sum_congr rfl fun a _ ↦ show F y * (1 / (y + rf.roots a) + 1 / (y + (rf.roots a)⁻¹)) *
        y = (F y / (y + rf.roots a) + F y / (y + (rf.roots a)⁻¹)) * y by ring]
    ring
  rw [hd₁, hd₂, hid y₁ hy₁_1, hid y₂ hy₂_1]; dsimp [contourRegIntegrand]
  linear_combination (2 * F 1) * hpole

private lemma contourSum_integrand_ae_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (F : ℂ → ℂ) :
    ∀ᵐ α : ℝ, α ∈ Set.uIoc 0 Real.pi →
      (let y₁ := Complex.exp (Complex.I * α); let y₂ := Complex.exp (-(Complex.I * α))
       F y₁ * (deriv (charLaurent K ρ) y₁ / charLaurent K ρ y₁ + (K : ℂ) / y₁) * y₁ +
         F y₂ * (deriv (charLaurent K ρ) y₂ / charLaurent K ρ y₂ + (K : ℂ) / y₂) * y₂) =
        contourRegIntegrand rf F α := by
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with α _ hmem
  rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
  exact contourSum_integrand_eq_regular hρ rf F hmem.1 hmem.2

/-- Symmetrized unit-circle contour integral representation of `F(1) + ∑_a F(-z_a)`. -/
theorem contourSum_formula {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) (hF1 : DifferentiableAt ℂ F 1) :
    (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..Real.pi,
      (let y₁ := Complex.exp (Complex.I * α)
       let y₂ := Complex.exp (-(Complex.I * α))
       F y₁ * (deriv (charLaurent K ρ) y₁ / charLaurent K ρ y₁ + (K : ℂ) / y₁) * y₁ +
         F y₂ * (deriv (charLaurent K ρ) y₂ / charLaurent K ρ y₂ + (K : ℂ) / y₂) * y₂) =
      F 1 + ∑ a : Fin (K - 1), F (-rf.roots a) := by
  rw [← (contourSum_regular_piece rf hF hF1).2]; congr 1
  exact intervalIntegral.integral_congr_ae (contourSum_integrand_ae_eq hρ rf F)

/-- Cauchy principal-value contour integral representation of `F(1) + ∑_a F(-z_a)`. -/
theorem contourSum_formula_pv {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) (hF1 : DifferentiableAt ℂ F 1) :
    Tendsto (fun ε : ℝ ↦
      (1 / (2 * Real.pi * Complex.I)) * ∫ α in ε..(2 * Real.pi - ε),
        let y := Complex.exp (Complex.I * α)
        F y * (deriv (charLaurent K ρ) y / charLaurent K ρ y + (K : ℂ) / y) * (Complex.I * y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 1 + ∑ a : Fin (K - 1), F (-rf.roots a))) := by
  rcases contourSum_regular_piece rf hF hF1 with ⟨hreg_cont, hreg⟩
  have hPc : Continuous (fun x : ℝ ↦ ∫ α in x..Real.pi, contourRegIntegrand rf F α) := by
    rw [show (fun x : ℝ ↦ ∫ α in x..Real.pi, contourRegIntegrand rf F α) =
      fun x ↦ -(∫ α in Real.pi..x, contourRegIntegrand rf F α) from
        funext fun x ↦ by rw [intervalIntegral.integral_symm]]
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hreg_cont.intervalIntegrable a b) _).neg
  have hlim : Tendsto (fun ε : ℝ ↦
      (1 / (2 * Real.pi)) * ∫ α in ε..Real.pi, contourRegIntegrand rf F α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 1 + ∑ a : Fin (K - 1), F (-rf.roots a))) := by
    rw [← hreg]; exact (hPc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  let k : ℝ → ℂ := fun α ↦ let y := Complex.exp (Complex.I * α)
    F y * (deriv (charLaurent K ρ) y / charLaurent K ρ y + (K : ℂ) / y) * y
  have hk_cont := continuousOn_contourIntegrand_Icc hρ rf hF hε
  have hint_l : IntervalIntegrable k volume ε Real.pi := (hk_cont.mono (Set.uIcc_subset_Icc
    ⟨le_rfl, by linarith [hε.2]⟩ ⟨hε.2.le, by linarith [hε.2]⟩)).intervalIntegrable
  have hint_r : IntervalIntegrable k volume Real.pi (2 * Real.pi - ε) := (hk_cont.mono
    (Set.uIcc_subset_Icc ⟨hε.2.le, by linarith [hε.2]⟩
      ⟨by linarith [hε.2], le_rfl⟩)).intervalIntegrable
  have hmul : (∫ α in ε..(2 * Real.pi - ε), let y := Complex.exp (Complex.I * α)
      F y * (deriv (charLaurent K ρ) y / charLaurent K ρ y + (K : ℂ) / y) * (Complex.I * y)) =
      Complex.I * ∫ α in ε..(2 * Real.pi - ε), k α := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun α _ ↦ by dsimp [k]; ring
  have hcongr : ∫ α in ε..Real.pi, (k α + k (2 * Real.pi - α)) =
      ∫ α in ε..Real.pi, contourRegIntegrand rf F α := intervalIntegral.integral_congr fun α hα ↦ by
    rw [Set.uIcc_of_le hε.2.le] at hα; dsimp [k]; rw [exp_I_two_pi_sub]
    exact contourSum_integrand_eq_regular hρ rf F (lt_of_lt_of_le hε.1 hα.1) hα.2
  rw [hmul, integral_symm_two_pi_sub hint_l hint_r, hcongr, ← mul_assoc, inv_two_pi_I_mul_I]

private lemma contour_K_terms_zero {K : ℕ} {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1))
    (hF0 : F 0 = 0) :
    (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..Real.pi,
      ((K : ℂ) * F (Complex.exp (Complex.I * α)) +
        (K : ℂ) * F (Complex.exp (-(Complex.I * α)))) = 0 ∧
    (1 / (2 * Real.pi * Complex.I)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
      (K : ℂ) * Complex.I * F (Complex.exp (Complex.I * α)) = 0 := by
  have hh_sph : ContinuousOn (fun y : ℂ ↦ (K : ℂ) * F y / y) (Metric.sphere 0 1) :=
    ((continuousOn_sphere_of_diffContOnCl hF).const_mul (K : ℂ)).div continuousOn_id
      fun y hy h0 ↦ by
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy; exact zero_ne_one hy
  have hci0 : (1 / (2 * Real.pi * Complex.I)) * ∮ z in C(0, 1), ((K : ℂ) * F z / z) = 0 := by
    have hci := hF.circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one)
    rw [show (fun z : ℂ ↦ (K : ℂ) * F z / z) = fun z ↦ (K : ℂ) • ((z - 0)⁻¹ • F z) from
      funext fun z ↦ by simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]; ring,
      circleIntegral.integral_smul, hci, hF0, smul_zero, smul_zero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [← hci0, circleIntegral_unit_eq_symm hh_sph]; congr 1
    exact intervalIntegral.integral_congr fun α _ ↦ by
      field_simp [Complex.exp_ne_zero (Complex.I * α), Complex.exp_ne_zero (-(Complex.I * α))]
  · rw [← hci0]; congr 1; rw [circleIntegral]; refine intervalIntegral.integral_congr fun α _ ↦ ?_
    simp only [deriv_circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]
    rw [mul_comm (α : ℂ) Complex.I]; field_simp [Complex.exp_ne_zero (Complex.I * α)]

/-- Symmetrized unit-circle contour integral representation of `F(1) + ∑_a F(-z_a)` when
`F 0 = 0`. -/
theorem contourSum_formula_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) (hF1 : DifferentiableAt ℂ F 1)
    (hF0 : F 0 = 0) :
    (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..Real.pi,
      (let y₁ := Complex.exp (Complex.I * α)
       let y₂ := Complex.exp (-(Complex.I * α))
       F y₁ * (deriv (charLaurent K ρ) y₁ / charLaurent K ρ y₁) * y₁ +
         F y₂ * (deriv (charLaurent K ρ) y₂ / charLaurent K ρ y₂) * y₂) =
      F 1 + ∑ a : Fin (K - 1), F (-rf.roots a) := by
  let fK : ℝ → ℂ := fun α ↦
    (K : ℂ) * F (Complex.exp (Complex.I * α)) + (K : ℂ) * F (Complex.exp (-(Complex.I * α)))
  have hF_sph := continuousOn_sphere_of_diffContOnCl hF
  have hK_cont : Continuous fK :=
    ((hF_sph.comp_continuous (by fun_prop) exp_I_mul_mem_sphere).const_mul _).add
      ((hF_sph.comp_continuous (by fun_prop) exp_neg_I_mul_mem_sphere).const_mul _)
  have hint_full := ((contourSum_regular_piece rf hF hF1).1.intervalIntegrable 0 Real.pi).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr
      ((contourSum_integrand_ae_eq hρ rf F).mono fun _ h hmem ↦ (h hmem).symm))
  have hsub := congrArg₂ (· - ·)
    (contourSum_formula hρ rf hF hF1) (contour_K_terms_zero (K := K) hF hF0).1
  rw [sub_zero, ← mul_sub, ← intervalIntegral.integral_sub hint_full
    (hK_cont.intervalIntegrable 0 Real.pi)] at hsub
  rw [← hsub]; congr 1; refine intervalIntegral.integral_congr fun α _ ↦ ?_
  dsimp [fK]
  field_simp [Complex.exp_ne_zero (Complex.I * α), Complex.exp_ne_zero (-(Complex.I * α))]; ring

/-- Cauchy principal-value contour integral representation of `F(1) + ∑_a F(-z_a)` when
`F 0 = 0`. -/
theorem contourSum_formula_zero_pv {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) (hF1 : DifferentiableAt ℂ F 1)
    (hF0 : F 0 = 0) :
    Tendsto (fun ε : ℝ ↦
      (1 / (2 * Real.pi * Complex.I)) * ∫ α in ε..(2 * Real.pi - ε),
        let y := Complex.exp (Complex.I * α)
        F y * (deriv (charLaurent K ρ) y / charLaurent K ρ y) * (Complex.I * y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 1 + ∑ a : Fin (K - 1), F (-rf.roots a))) := by
  let gK : ℝ → ℂ := fun α ↦ (K : ℂ) * Complex.I * F (Complex.exp (Complex.I * α))
  have hkF_cont : Continuous gK :=
    ((continuousOn_sphere_of_diffContOnCl hF).comp_continuous (by fun_prop)
      exp_I_mul_mem_sphere).const_mul _
  have hK_pv : Tendsto
      (fun ε : ℝ ↦ (1 / (2 * Real.pi * Complex.I)) * ∫ α in ε..(2 * Real.pi - ε), gK α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := (tendsto_intervalIntegral_sub_endpoints
      (hkF_cont.intervalIntegrable 0 (2 * Real.pi))).const_mul (1 / (2 * Real.pi * Complex.I))
    rwa [(contour_K_terms_zero hF hF0).2] at ht
  have hsub := (contourSum_formula_pv hρ rf hF hF1).sub hK_pv
  rw [sub_zero] at hsub; refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have hy_cont : ContinuousOn (fun α : ℝ ↦ let y := Complex.exp (Complex.I * α)
      F y * (deriv (charLaurent K ρ) y / charLaurent K ρ y + (K : ℂ) / y) * (Complex.I * y))
      (Set.uIcc ε (2 * Real.pi - ε)) := by
    rw [Set.uIcc_of_le (by linarith [hε.2])]
    exact ((continuousOn_contourIntegrand_Icc hρ rf hF hε).const_mul Complex.I).congr
      fun α _ ↦ by dsimp only; ring
  rw [← mul_sub, ← intervalIntegral.integral_sub hy_cont.intervalIntegrable
    (hkF_cont.intervalIntegrable ε (2 * Real.pi - ε))]
  congr 1; refine intervalIntegral.integral_congr fun α _ ↦ ?_
  dsimp only [gK]; field_simp [Complex.exp_ne_zero (Complex.I * α)]; ring

/-! ### Integration by Parts and Pollaczek--Spitzer Contour Integrals -/

private lemma one_sub_cos_ge_sq_div_pi_sq {α : ℝ} (hα1 : -Real.pi ≤ α) (hα2 : α ≤ Real.pi) :
    2 / Real.pi ^ 2 * α ^ 2 ≤ 1 - Real.cos α := by
  have hhalf : |α / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2), abs_le]; exact ⟨hα1, hα2⟩
  have hcos : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul (α / 2); have hsq := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h; linarith
  have hsq : (2 / Real.pi * |α / 2|) ^ 2 ≤ Real.sin (α / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2))]
    exact pow_le_pow_left₀ (by positivity) (Real.mul_abs_le_abs_sin hhalf) 2
  rw [hcos, show 2 / Real.pi ^ 2 * α ^ 2 = 2 * (2 / Real.pi * |α / 2|) ^ 2 by
    rw [mul_pow, sq_abs, div_pow]; ring]; linarith

private lemma stepFourier_two_pi_sub (K : ℕ) (ρ : ℤ → ℝ) (α : ℝ) :
    stepFourier K ρ (2 * Real.pi - α) = stepFourier K ρ α := by
  simp only [stepFourier_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (k : ℝ) * (2 * Real.pi - α) = -(k : ℝ) * α + (k : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, neg_mul, Real.cos_neg]

private lemma log_one_sub_stepFourier_bounds {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {α : ℝ} (h0 : 0 < α) (hpi : α ≤ Real.pi) :
    0 < 1 - stepFourier K ρ α ∧
      Real.log (2 * ρ 1 * (2 / Real.pi ^ 2)) + 2 * Real.log α ≤
        Real.log (1 - stepFourier K ρ α) ∧
      Real.log (1 - stepFourier K ρ α) ≤ Real.log 2 := by
  have hπ := Real.pi_pos; have hρ1 := hρ.pos_one
  have hsq_pos : 0 < 2 * ρ 1 * (2 / Real.pi ^ 2) * α ^ 2 := by positivity
  have hsq_le : 2 * ρ 1 * (2 / Real.pi ^ 2) * α ^ 2 ≤ 1 - stepFourier K ρ α := by
    have := one_sub_cos_ge_sq_div_pi_sq (by linarith) hpi
    have := one_sub_stepFourier_ge hρ α; nlinarith
  have hpos := lt_of_lt_of_le hsq_pos hsq_le
  have hlow := Real.log_le_log hsq_pos hsq_le
  rw [Real.log_mul (by positivity) (sq_pos_of_ne_zero h0.ne').ne', Real.log_pow] at hlow
  exact ⟨hpos, by simpa using hlow, Real.log_le_log hpos
    (by linarith [neg_abs_le (stepFourier K ρ α), abs_stepFourier_le_one hρ α])⟩

private lemma one_sub_stepFourier_pos_of_Ioo {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {α : ℝ} (h0 : 0 < α) (h2pi : α < 2 * Real.pi) :
    0 < 1 - stepFourier K ρ α := by
  rcases le_or_gt α Real.pi with hle | hgt
  · exact (log_one_sub_stepFourier_bounds hρ h0 hle).1
  · rw [← stepFourier_two_pi_sub]
    exact (log_one_sub_stepFourier_bounds hρ (by linarith) (by linarith)).1

private lemma intervalIntegrable_complex_log_one_sub_stepFourier {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    IntervalIntegrable (fun α : ℝ ↦ (Real.log (1 - stepFourier K ρ α) : ℂ))
      volume 0 (2 * Real.pi) := by
  have hint1 : IntervalIntegrable (fun α : ℝ ↦ Real.log (1 - stepFourier K ρ α))
      volume 0 Real.pi := by
    have hdom : IntervalIntegrable (fun α : ℝ ↦
        |Real.log (2 * ρ 1 * (2 / Real.pi ^ 2))| + 2 * |Real.log α| + Real.log 2)
        volume 0 Real.pi :=
      (intervalIntegrable_const.add
        ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := Real.pi)).abs.const_mul
          2)).add intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hdom ⊢
    refine hdom.mono' (Measurable.aestronglyMeasurable (by
      rw [show (fun α : ℝ ↦ Real.log (1 - stepFourier K ρ α)) = fun α ↦ Real.log (1 -
        ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α)) from
        funext fun α ↦ by rw [stepFourier_def]]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    obtain ⟨_, hlow, hhigh⟩ := log_one_sub_stepFourier_bounds hρ hα.1 hα.2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (2 * ρ 1 * (2 / Real.pi ^ 2))),
        neg_abs_le (Real.log α), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
      by linarith [abs_nonneg (Real.log (2 * ρ 1 * (2 / Real.pi ^ 2))), abs_nonneg (Real.log α)]⟩
  have hint2 : IntervalIntegrable (fun α : ℝ ↦ Real.log (1 - stepFourier K ρ α))
      volume Real.pi (2 * Real.pi) := by
    have hcomp := (hint1.comp_sub_left (2 * Real.pi)).symm
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    exact hcomp.congr fun α _ ↦ by rw [stepFourier_two_pi_sub]
  have hr := hint1.trans hint2
  exact ⟨Complex.ofRealCLM.integrable_comp hr.1, Complex.ofRealCLM.integrable_comp hr.2⟩

private lemma exp_I_add_exp_neg_I (α : ℝ) :
    Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) = 2 * (Real.cos α : ℂ) := by
  rw [mul_comm Complex.I (α : ℂ),
    show -(↑α * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos]; ring

private lemma poisson_denom_eq (z : ℂ) (α : ℝ) : 1 - 2 * z * Real.cos α + z ^ 2 =
    (1 - z * Complex.exp (Complex.I * α)) * (1 - z * Complex.exp (-(Complex.I * α))) := by
  have hmul : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [show (1 - z * Complex.exp (Complex.I * α)) * (1 - z * Complex.exp (-(Complex.I * α))) =
      1 - z * (Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α))) +
        z ^ 2 * (Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α))) by ring,
    exp_I_add_exp_neg_I, hmul]; ring

private lemma poisson_denom_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (α : ℝ) :
    1 - 2 * z * Real.cos α + z ^ 2 ≠ 0 := by
  rw [poisson_denom_eq]
  exact mul_ne_zero (one_sub_mul_ne_zero hz (exp_I_mul_norm α).le)
    (one_sub_mul_ne_zero hz (exp_neg_I_mul_norm α).le)

/-- Integrability of the symmetrized Pollaczek--Spitzer Fourier kernel against
`log(1 - ρ̃(α))`. -/
theorem intervalIntegrable_pollaczekSpitzer {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    IntervalIntegrable
      (fun α : ℝ ↦
        ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
          (Real.log (1 - stepFourier K ρ α) : ℂ))
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_complex_log_one_sub_stepFourier hρ).continuousOn_mul
    (((continuous_const.sub (by fun_prop)).div
      ((continuous_const.sub (continuous_const.mul (by fun_prop))).add continuous_const)
      (poisson_denom_ne_zero hz)).continuousOn)

/-- Integrability of the exponential Pollaczek--Spitzer kernel `e^{i α} / (1 - z e^{i α})`
against `log(1 - ρ̃(α))`. -/
theorem intervalIntegrable_pollaczekSpitzer_exp {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    IntervalIntegrable
      (fun α : ℝ ↦
        (Complex.exp (Complex.I * α) / (1 - z * Complex.exp (Complex.I * α))) *
          (Real.log (1 - stepFourier K ρ α) : ℂ))
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_complex_log_one_sub_stepFourier hρ).continuousOn_mul
    (((by fun_prop : Continuous (fun α : ℝ ↦ Complex.exp (Complex.I * α))).div
      (continuous_const.sub (continuous_const.mul (by fun_prop))) fun α ↦
        one_sub_mul_ne_zero hz (exp_I_mul_norm α).le).continuousOn)

private lemma hasDerivAt_exp_c_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  convert h.cexp using 1; ring

private lemma hasDerivAt_log_one_sub_mul_exp {z : ℂ} (hz : ‖z‖ < 1) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.log (1 - z * Complex.exp ((c : ℂ) * Complex.I * (s : ℂ))))
      ((-z * ((c : ℂ) * Complex.I * Complex.exp ((c : ℂ) * Complex.I * t))) /
        (1 - z * Complex.exp ((c : ℂ) * Complex.I * t))) t := by
  have hnorm : ‖Complex.exp ((c : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
    rw [show (c : ℂ) * Complex.I * (t : ℂ) = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hre : 0 < (1 - z * Complex.exp ((c : ℂ) * Complex.I * t)).re := by
    simpa using one_sub_mul_re_pos hz hnorm.le
  have hd_arg : HasDerivAt (fun s : ℝ ↦ 1 - z * Complex.exp ((c : ℂ) * Complex.I * (s : ℂ)))
      (-z * ((c : ℂ) * Complex.I * Complex.exp ((c : ℂ) * Complex.I * t))) t := by
    convert ((hasDerivAt_exp_c_mul ((c : ℂ) * Complex.I) t).const_mul z).const_sub (1 : ℂ) using 1
    ring
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
    (Complex.hasDerivAt_log (Or.inl hre)).comp t hd_arg

private lemma hasDerivAt_log_one_sub_stepFourier {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {α : ℝ} (h0 : 0 < α) (h2pi : α < 2 * Real.pi) :
    HasDerivAt (fun t : ℝ ↦ (Real.log (1 - stepFourier K ρ t) : ℂ))
      (deriv (charLaurent K ρ) (Complex.exp (Complex.I * α)) /
        charLaurent K ρ (Complex.exp (Complex.I * α)) *
        (Complex.I * Complex.exp (Complex.I * α))) α := by
  let φ : ℝ → ℝ := fun t ↦ 1 - stepFourier K ρ t
  have hφ_diff : Differentiable ℝ φ := by
    rw [show φ = fun t : ℝ ↦ (1 : ℝ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        ρ k * Real.cos ((k : ℝ) * t) from funext fun t ↦ by dsimp [φ]; rw [stepFourier_def]]
    fun_prop
  have hd_cast := (by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_log (ne_of_gt (one_sub_stepFourier_pos_of_Ioo hρ h0 h2pi))).comp α
        (hφ_diff α).hasDerivAt :
      HasDerivAt (fun t ↦ Real.log (φ t)) (deriv φ α / φ α) α).ofReal_comp
  have hchar_diff : DifferentiableAt ℂ (charLaurent K ρ) (Complex.exp (Complex.I * α)) := by
    rw [show charLaurent K ρ = fun w : ℂ ↦
        (1 : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (ρ k : ℂ) * w ^ k from
      funext fun w ↦ by rw [charLaurent_def, stepGenFun_def]]
    exact (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_zpow.mpr (Or.inl (Complex.exp_ne_zero _))).const_mul (ρ k : ℂ))
  have hd_eq := (hφ_diff α).hasDerivAt.ofReal_comp.unique
    ((hchar_diff.hasDerivAt.comp α (hasDerivAt_exp_c_mul Complex.I α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (charLaurent_exp_I_mul hρ t).symm))
  rw [Complex.ofReal_div, hd_eq, (charLaurent_exp_I_mul hρ α).symm] at hd_cast
  simpa [div_mul_eq_mul_div] using hd_cast

private lemma tendsto_eps_mul_log_one_sub_stepFourier {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (1 - stepFourier K ρ ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlow : Tendsto (fun ε : ℝ ↦
      ε * Real.log (2 * ρ 1 * (2 / Real.pi ^ 2)) + 2 * (ε * Real.log ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (hid.mul_const (Real.log (2 * ρ 1 * (2 / Real.pi ^ 2)))).add (hmul_log.const_mul 2)
  have hhigh : Tendsto (fun ε : ℝ ↦ ε * Real.log 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hid.mul_const (Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have hle := (log_one_sub_stepFourier_bounds hρ hε.1 hε.2.le).2.1
    linarith [mul_le_mul_of_nonneg_left hle hε.1.le]
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact mul_le_mul_of_nonneg_left (log_one_sub_stepFourier_bounds hρ hε.1 hε.2.le).2.2 hε.1.le

/-- Cauchy principal-value integration by parts on the unit circle for `log(1 - z y)`. -/
theorem contour_log_ibp {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun ε : ℝ ↦
      (1 / (2 * Real.pi * Complex.I)) * ∫ α in ε..(2 * Real.pi - ε),
        let y := Complex.exp (Complex.I * α)
        Complex.log (1 - z * y) *
          (deriv (charLaurent K ρ) y / charLaurent K ρ y) * (Complex.I * y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (z * (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (Complex.I * α) / (1 - z * Complex.exp (Complex.I * α))) *
          (Real.log (1 - stepFourier K ρ α) : ℂ))) := by
  let kern : ℝ → ℂ := fun α ↦
    (Complex.exp (Complex.I * α) / (1 - z * Complex.exp (Complex.I * α))) *
      (Real.log (1 - stepFourier K ρ α) : ℂ)
  let ld : ℝ → ℂ := fun α ↦ let y := Complex.exp (Complex.I * α)
    Complex.log (1 - z * y) * (deriv (charLaurent K ρ) y / charLaurent K ρ y) * (Complex.I * y)
  let H : ℝ → ℂ := fun α ↦
    Complex.log (1 - z * Complex.exp (Complex.I * α)) * (Real.log (1 - stepFourier K ρ α) : ℂ)
  let g₁ : ℝ → ℂ := fun ε ↦ Complex.log (1 - z * Complex.exp ((-Complex.I) * ε)) -
    Complex.log (1 - z * Complex.exp (Complex.I * ε))
  have hg₁_deriv : DifferentiableAt ℝ g₁ 0 :=
    (HasDerivAt.differentiableAt (by simpa using hasDerivAt_log_one_sub_mul_exp hz (-1) 0)).sub
      (HasDerivAt.differentiableAt (by simpa using hasDerivAt_log_one_sub_mul_exp hz 1 0))
  have hslope_lim : Tendsto (fun ε : ℝ ↦ g₁ ε / (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv g₁ 0)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hg₁_deriv.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun ε hε ↦ ne_of_gt hε)).congr fun ε ↦ ?_
    simp [slope_def_module, Complex.real_smul, show g₁ 0 = 0 by simp [g₁], inv_mul_eq_div]
  have hbdy_lim : Tendsto (fun ε : ℝ ↦ (1 / (2 * Real.pi * Complex.I)) *
      (H (2 * Real.pi - ε) - H ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have heps_log : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * (Real.log (1 - stepFourier K ρ ε) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_eps_mul_log_one_sub_stepFourier hρ)).congr fun ε ↦ Complex.ofReal_mul _ _
    have hprod := (hslope_lim.mul heps_log).const_mul (1 / (2 * Real.pi * Complex.I))
    rw [mul_zero, mul_zero] at hprod; refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    dsimp [H, g₁]; rw [exp_I_two_pi_sub, stepFourier_two_pi_sub, neg_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hε.1.ne']
  have htot := hbdy_lim.add ((tendsto_intervalIntegral_sub_endpoints
    (intervalIntegrable_pollaczekSpitzer_exp hρ hz)).const_mul (z * (1 / (2 * Real.pi))))
  rw [zero_add] at htot; refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  rcases exists_rootFactorization hρ with ⟨rf⟩; have hle : ε ≤ 2 * Real.pi - ε := by linarith [hε.2]
  have hH_deriv : ∀ α ∈ Set.uIcc ε (2 * Real.pi - ε),
      HasDerivAt H ((-z * Complex.I) * kern α + ld α) α := fun α hα ↦ by
    rw [Set.uIcc_of_le hle] at hα
    have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.log (1 - z * Complex.exp (Complex.I * (s : ℂ))))
        ((-z * (Complex.I * Complex.exp (Complex.I * α))) /
          (1 - z * Complex.exp (Complex.I * α))) α := by
      simpa using hasDerivAt_log_one_sub_mul_exp hz 1 α
    convert hd1.mul (hasDerivAt_log_one_sub_stepFourier hρ (lt_of_lt_of_le hε.1 hα.1)
      (lt_of_le_of_lt hα.2 (by linarith [hε.1]))) using 1
    dsimp [kern, ld]; ring
  have h_log_y_cont : Continuous (fun α : ℝ ↦ Complex.log (1 - z * Complex.exp (Complex.I * α))) :=
    continuous_iff_continuousAt.mpr fun α ↦ ContinuousAt.comp (g := Complex.log)
      (Complex.hasDerivAt_log (Or.inl (by
        simpa using one_sub_mul_re_pos hz (exp_I_mul_norm α).le))).continuousAt
      (Continuous.continuousAt (by fun_prop))
  have h1_int : IntervalIntegrable (fun α : ℝ ↦ (-z * Complex.I) * kern α)
      volume ε (2 * Real.pi - ε) :=
    ((intervalIntegrable_pollaczekSpitzer_exp hρ hz).mono_set (by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc hε.1.le (by linarith [hε.1]))).const_mul _
  have hc_exp : Continuous (fun α : ℝ ↦ Complex.exp (Complex.I * α)) := by fun_prop
  have h2_int : IntervalIntegrable ld volume ε (2 * Real.pi - ε) := by
    have hlog_u : ContinuousOn (fun α : ℝ ↦
        let y := Complex.exp (Complex.I * α); deriv (charLaurent K ρ) y / charLaurent K ρ y)
        (Set.Icc ε (2 * Real.pi - ε)) :=
      ((continuousOn_logDeriv_shifted_Icc hρ rf hε).sub
        (continuousOn_const.div hc_exp.continuousOn fun α _ ↦ Complex.exp_ne_zero _)).congr
        fun α _ ↦ by dsimp only [Pi.sub_apply, Pi.div_apply]; ring
    exact (by rw [Set.uIcc_of_le hle]; exact ((h_log_y_cont.continuousOn.mul hlog_u).mul
      (hc_exp.continuousOn.const_mul Complex.I)).congr fun α _ ↦ by dsimp [ld] :
      ContinuousOn ld (Set.uIcc ε (2 * Real.pi - ε))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (h1_int.add h2_int)
  rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul] at hftc
  have hsolve : ∫ α in ε..(2 * Real.pi - ε), ld α =
      (H (2 * Real.pi - ε) - H ε) + (z * Complex.I) * ∫ α in ε..(2 * Real.pi - ε), kern α := by
    linear_combination hftc
  change _ = (1 / (2 * Real.pi * Complex.I)) * ∫ α in ε..(2 * Real.pi - ε), ld α
  rw [hsolve, mul_add]; congr 1
  rw [← mul_assoc, show (1 / (2 * Real.pi * Complex.I)) * (z * Complex.I) =
      z * (1 / (2 * Real.pi)) by rw [mul_left_comm, inv_two_pi_I_mul_I, mul_comm]]

/-- Symmetrization of the Pollaczek--Spitzer contour integral on `[0, 2π]`. -/
theorem pollaczekSpitzer_integral_symm {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * α) / (1 - z * Complex.exp (Complex.I * α))) *
        (Real.log (1 - stepFourier K ρ α) : ℂ) =
      -(1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
          (Real.log (1 - stepFourier K ρ α) : ℂ) := by
  let f : ℝ → ℂ := fun α ↦ (Complex.exp (Complex.I * α) / (1 - z * Complex.exp (Complex.I * α))) *
    (Real.log (1 - stepFourier K ρ α) : ℂ)
  have hf_int := intervalIntegrable_pollaczekSpitzer_exp hρ hz
  have hf_sub : IntervalIntegrable (fun α : ℝ ↦ f (2 * Real.pi - α)) volume 0 (2 * Real.pi) := by
    have hcomp := (hf_int.comp_sub_left (2 * Real.pi)).symm; rwa [sub_zero, sub_self] at hcomp
  have href : ∫ α in (0 : ℝ)..(2 * Real.pi), f α =
      ∫ α in (0 : ℝ)..(2 * Real.pi), f (2 * Real.pi - α) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := 2 * Real.pi) f (2 * Real.pi)
    rw [sub_zero, sub_self] at hcomp; exact hcomp.symm
  have hkern : ∀ α : ℝ, f α + f (2 * Real.pi - α) = (-2 : ℂ) *
      (((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
        (Real.log (1 - stepFourier K ρ α) : ℂ)) := fun α ↦ by
    dsimp [f]; rw [exp_I_two_pi_sub, stepFourier_two_pi_sub]
    have hne1 := one_sub_mul_ne_zero hz (exp_I_mul_norm α).le
    have hne2 := one_sub_mul_ne_zero hz (exp_neg_I_mul_norm α).le
    have hmul : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ hne1 hne2, ← poisson_denom_eq,
      show (-2 : ℂ) * (((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
          (Real.log (1 - stepFourier K ρ α) : ℂ)) =
        ((-2 : ℂ) * (z - Real.cos α) * (Real.log (1 - stepFourier K ρ α) : ℂ)) /
          (1 - 2 * z * Real.cos α + z ^ 2) by ring]
    congr 1; linear_combination (Real.log (1 - stepFourier K ρ α) : ℂ) * (exp_I_add_exp_neg_I α) -
      (2 * z * (Real.log (1 - stepFourier K ρ α) : ℂ)) * hmul
  have havg' : (2 : ℂ) * ∫ α in (0 : ℝ)..(2 * Real.pi), f α = (-2 : ℂ) *
      ∫ α in (0 : ℝ)..(2 * Real.pi), ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
        (Real.log (1 - stepFourier K ρ α) : ℂ) := by
    rw [two_mul, show (∫ α in (0 : ℝ)..(2 * Real.pi), f α) + ∫ α in (0 : ℝ)..(2 * Real.pi), f α =
        ∫ α in (0 : ℝ)..(2 * Real.pi), (f α + f (2 * Real.pi - α)) by
          rw [intervalIntegral.integral_add hf_int hf_sub, ← href],
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun α _ ↦ hkern α
  have hint_eq : ∫ α in (0 : ℝ)..(2 * Real.pi), f α = -(∫ α in (0 : ℝ)..(2 * Real.pi),
      ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
        (Real.log (1 - stepFourier K ρ α) : ℂ)) := by linear_combination havg' / 2
  change (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), f α = _; rw [hint_eq]; ring

/-- Logarithmic contour integral identity relating `log(1 - z) + ∑_a log(1 + z z_a)` to the
Pollaczek--Spitzer Fourier integral. -/
theorem log_one_sub_add_sum_log_roots_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.log (1 - z) + ∑ a : Fin (K - 1), Complex.log (1 + z * rf.roots a) =
      -z * (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
          (Real.log (1 - stepFourier K ρ α) : ℂ) := by
  let F : ℂ → ℂ := fun y ↦ Complex.log (1 - z * y)
  have hR_ex : ∃ R : ℝ, 1 < R ∧ ∀ y ∈ Metric.ball (0 : ℂ) R, ‖z * y‖ < 1 := by
    by_cases hz0 : z = 0
    · exact ⟨2, one_lt_two, fun y _ ↦ by simp [hz0]⟩
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hgt : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hpos).mpr hz
      refine ⟨(1 + ‖z‖⁻¹) / 2, by linarith, fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hy; rw [norm_mul]
      calc ‖z‖ * ‖y‖ < ‖z‖ * ((1 + ‖z‖⁻¹) / 2) := mul_lt_mul_of_pos_left hy hpos
        _ < ‖z‖ * ‖z‖⁻¹ := mul_lt_mul_of_pos_left (by linarith) hpos
        _ = 1 := mul_inv_cancel₀ hpos.ne'
  rcases hR_ex with ⟨R, hR, hzy⟩
  have hF_diff : ∀ y ∈ Metric.ball (0 : ℂ) R, DifferentiableAt ℂ F y := fun y hy ↦
    DifferentiableAt.comp (g := Complex.log) y (Complex.hasDerivAt_log (Or.inl (by
      simpa using one_sub_mul_re_pos (hzy y hy) (by simp : ‖(1 : ℂ)‖ ≤ 1)))).differentiableAt
      ((differentiableAt_id.const_mul z).const_sub (1 : ℂ))
  have hsub := Metric.closedBall_subset_ball (x := (0 : ℂ)) hR
  have hF_dc : DiffContOnCl ℂ F (Metric.ball 0 1) :=
    ⟨fun y hy ↦ (hF_diff y (hsub (Metric.ball_subset_closedBall hy))).differentiableWithinAt,
     by rw [closure_ball (0 : ℂ) one_ne_zero]
        exact fun y hy ↦ (hF_diff y (hsub hy)).continuousAt.continuousWithinAt⟩
  have hF1 : DifferentiableAt ℂ F 1 :=
    hF_diff 1 (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hR)
  have hlim := tendsto_nhds_unique (contourSum_formula_zero_pv hρ rf hF_dc hF1 (by simp [F]))
    (contour_log_ibp hρ hz)
  rw [show F 1 + ∑ a : Fin (K - 1), F (-rf.roots a) =
      Complex.log (1 - z) + ∑ a : Fin (K - 1), Complex.log (1 + z * rf.roots a) by
    simp [F, mul_neg, sub_neg_eq_add]] at hlim
  rw [hlim, mul_assoc, pollaczekSpitzer_integral_symm hρ hz]; ring

/-! ### Pollaczek--Spitzer Contour Formulas for `ĝ(z)` and `Ĝ(z)` -/

/-- Pollaczek--Spitzer contour integral representation of the survival generating series
`ĝ(z)`. -/
theorem survivalGenFun_eq_contour {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    survivalGenFun hρ z =
      (enhancementFactor hρ ^ 2 : ℂ) * Complex.exp (z * (1 / (2 * Real.pi)) *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
            (Real.log (1 - stepFourier K ρ α) : ℂ)) := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  set J : ℂ := z * (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
    ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
      (Real.log (1 - stepFourier K ρ α) : ℂ)
  have hexp := exp_neg_contour_of_survivalGenFun hρ rf hz
  rw [log_one_sub_add_sum_log_roots_eq hρ rf hz,
    show -z * (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
      ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
        (Real.log (1 - stepFourier K ρ α) : ℂ) = -J by dsimp [J]; ring,
    Complex.exp_neg] at hexp
  have hs := survivalGenFun_ne_zero hρ hz; have he := Complex.exp_ne_zero J
  field_simp [hs, he] at hexp; rw [hexp, mul_comm]

/-- Pollaczek--Spitzer contour integral representation of the homogeneous Wiener--Hopf
generating series `Ĝ(z)`. -/
theorem homWienerHopfGenFun_eq_contour {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    homWienerHopfGenFun (homWienerHopfSeq rf) z =
      (1 - z)⁻¹ * Complex.exp (z * (1 / (2 * Real.pi)) *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
            (Real.log (1 - stepFourier K ρ α) : ℂ)) := by
  have hrel := survivalGenFun_eq_mul_homWienerHopfGenFun hρ rf hz
  rw [survivalGenFun_eq_contour hρ hz] at hrel
  have hcancel : (1 - z) * homWienerHopfGenFun (homWienerHopfSeq rf) z =
      Complex.exp (z * (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
        ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
          (Real.log (1 - stepFourier K ρ α) : ℂ)) :=
    mul_left_cancel₀ (pow_ne_zero 2 (enhancementFactor_ne_zero_complex hρ))
      (by linear_combination -hrel)
  exact (eq_inv_mul_iff_mul_eq₀ (one_sub_ne_zero_of_norm_lt_one hz)).mpr hcancel

end

end Papers.arxiv_2510_17329

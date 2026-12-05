module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16554.CharacteristicConvergence
public import Papers.arxiv_2507_16554.Defs
public import Papers.arxiv_2507_16554.DirectProblem
public import Papers.arxiv_2507_16554.InverseProblem
public import Papers.arxiv_2507_16554.NsbfConvergence

import PaperLib.Analysis.SingularSturmLiouville.GoursatKernel
import PaperLib.Analysis.SingularSturmLiouville.NeumannBesselSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2507_16554.ConstOneKernelBounds
import Papers.arxiv_2507_16554.Examples
import Papers.arxiv_2507_16554.LegendreIbpBounds
import Papers.arxiv_2507_16554.LiouvilleTransform

/-!
# Explicit Counterexamples to Source Discrepancies in `arXiv:2507.16554v1`

This module constructs compiling counterexamples under all standing assumptions of the paper,
disproving the intermediate sign, scaling, recursion, and unsigned-series claims identified in the
source preprint `arXiv:2507.16554v1`:

1. `eqCharEq2_rhs_counterexample_const_four`: at the uniform admissible refractive index
   `n(r) ≡ 4` and `k = π / 2`, the unnegated right-hand side of `eq:CharEq2` (TeX line 281)
   evaluates to `2 / π`, whereas `charFuncD0 (fun _ ↦ 4) (π / 2) = -2 / π`.
2. `eqNewCharEq_rhs_counterexample_const_four`: at `n(r) ≡ 4` and `k = π / 2`, the unscaled
   right-hand side `a(k) φ(k, δ) + b(k) S(k, δ)` of Proposition `CharEq` / `eq:NewCharEq`
   (TeX line 290, missing `n(0)^{-1/4} = 1 / √2`) evaluates to `-2 √2 / π ≠ -2 / π`.
3. `nsbfRecCoeffG_ne_slNsbfCosCoeff_const_one`: for the constant Sturm–Liouville potential
   `q(x) ≡ 1` on `[0, 1]` and `x = 1 / 1024` (with `f = φ(0, ·) = cosh`), the recursive
   procedure of Remark `recursive` (TeX lines 180–188) yields `g₁^{rec}(x) < 0`, whereas the
   exact NSBF coefficient `g₁(x) = slNsbfCosCoeff 1 (fun _ ↦ 1) x 1` has `g₁(x).re > 0`.
4. `eqsn_cos_counterexample` and `eqsn_sin_counterexample`: for `q(x) ≡ 1` on `[0, 1]` and
   `x = 1 / 1024`, neither the unsigned cosine series `∑_{m=0}^∞ g_m(x) / x` nor the unsigned sine
   series `∑_{m=0}^∞ s_m(x) / x` of `Eqsn` (TeX line 203) converges to `ω(x) = x / 2`.
5. `remarkEpsilon_indicator1_counterexample`: at `q(x) ≡ 1` and `x = 1 / 1024`, the unsigned
   direct indicator `ε_{1,N}` (`nsbfIndicator1`, Remark `RemarkEpsilon` / `IndDirect`, TeX
   lines 347–356) fails to tend to `0` as `N → ∞`.
6. `remarkEpsilonAtDelta_counterexample`: for the admissible refractive index
   `n(r) = 1 / (2 r + 2048)²` (constant Liouville potential `p ≡ 1`, `δ ∈ (0, 1 / 1000]`), the
   unsigned endpoint indicator `ε_{1,N}(δ)` (`nsbfIndicator1AtDelta`, Remark
   `RemarkEpsilonAtDelta`, TeX lines 455–464) fails to tend to `0` as `N → ∞`.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Remark `recursive` (lines 180–188), Equation `Eqsn` (line 203),
  Equation `eq:CharEq2` (line 281), Proposition `CharEq` / Equation `eq:NewCharEq` (line 290),
  Remark `RemarkEpsilon` / `IndDirect` (lines 347–356), and Remark `RemarkEpsilonAtDelta`
  (lines 455–464).
-/

open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2507_16554

public section

/-! ### Errata 1 & 2: Sign Error in `eq:CharEq2` and Missing `n(0)^{-1/4}` in `eq:NewCharEq` -/

/-- Counterexample to `eq:CharEq2` (TeX line 281) at the admissible refractive index `n(r) ≡ 4`
and `k = π / 2`: the unnegated right-hand side evaluates to `+2 / π`, whereas
`charFuncD0 (fun _ ↦ 4) (π / 2) = -2 / π`. -/
theorem eqCharEq2_rhs_counterexample_const_four :
    let n : ℝ → ℝ := fun _ ↦ 4
    let k : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
    let rhs : ℂ :=
      (Complex.cos k / ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) +
        ((derivWithin n (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ) * complexSinc k /
          (4 * ((Real.rpow (n 1) (5 / 4 : ℝ) : ℝ) : ℂ))) *
        liouvilleTransformedSol n k 0 +
      ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) * complexSinc k *
        derivWithin (liouvilleTransformedSol n k) (Icc 0 (liouvilleDelta n)) 0
    IsAdmissibleRefractiveIndex n ∧ rhs ≠ charFuncD0 n k := by
  have hn := isAdmissibleRefractiveIndex_const (by norm_num : (0 : ℝ) < 4)
  refine ⟨hn, ?_⟩
  dsimp only
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [← neg_neg (_ * liouvilleTransformedSol _ _ _ + _), ← charFuncD0_eq_endpoint hn,
    charFuncD0_const_four_pi_div_two]
  intro heq
  have h4 : (4 : ℂ) / (Real.pi : ℂ) = 0 := by linear_combination heq
  exact div_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hpi h4

/-- Counterexample to Proposition `CharEq` / `eq:NewCharEq` (TeX line 290) at the admissible
refractive index `n(r) ≡ 4` and `k = π / 2`: omitting `n(0)^{-1/4} = 1 / √2` gives `-2 √2 / π`
instead of `D₀(π / 2) = -2 / π`. -/
theorem eqNewCharEq_rhs_counterexample_const_four :
    let n : ℝ → ℝ := fun _ ↦ 4
    let k : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
    let δ : ℝ := liouvilleDelta n
    let p : ℝ → ℝ := liouvillePotential n
    let rhs : ℂ := charCoeffA n k * slPhi δ p k δ + charCoeffB n k * slS δ p k δ
    IsAdmissibleRefractiveIndex n ∧ rhs ≠ charFuncD0 n k := by
  have hn := isAdmissibleRefractiveIndex_const (by norm_num : (0 : ℝ) < 4)
  refine ⟨hn, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hrpow : Real.rpow (4 : ℝ) (-(1 / 4 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    have h4 : (4 : ℝ) = (Real.sqrt 2) ^ ((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt zero_le_two]
      norm_num
    change (4 : ℝ) ^ (-(1 / 4 : ℝ)) = (Real.sqrt 2)⁻¹
    conv_lhs => arg 1; rw [h4]
    rw [← Real.rpow_mul (Real.sqrt_nonneg 2)]
    norm_num
    exact Real.rpow_neg_one _
  have hrpowC : ((Real.rpow (4 : ℝ) (-(1 / 4 : ℝ)) : ℝ) : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [hrpow, Complex.ofReal_inv]
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt_ne_one : Real.sqrt 2 ≠ 1 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt zero_le_two, one_pow] at hsq
    norm_num at hsq
  intro heq
  have hfund := charFuncD0_eq_fundamental hn ((Real.pi / 2 : ℝ) : ℂ)
  rw [hrpowC, heq, charFuncD0_const_four_pi_div_two] at hfund
  have hmul := congrArg ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ) * ·) hfund
  have hcancel : (Real.sqrt 2 : ℂ) = 1 := by
    field_simp [hsqrt_ne, hpi] at hmul
    linear_combination -hmul
  have hre := congrArg Complex.re hcancel
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  exact hsqrt_ne_one hre

/-! ### Erratum 3a: Recursive Sign Discrepancy in Remark `recursive` for `q(x) ≡ 1` -/

private lemma slPhi_const_one_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slPhi 1 (fun _ ↦ 1) 0 t = Complex.cosh (t : ℂ) := by
  have hw : Complex.I ^ 2 = (0 : ℂ) ^ 2 - ((1 : ℝ) : ℂ) := by simp
  rw [slPhi_const_potential zero_le_one hw ht, mul_comm Complex.I, Complex.cos_mul_I]

private lemma nsbfRecSigma_const_one_three {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    nsbfRecSigma (slPhi 1 (fun _ ↦ 1) 0) 3 x =
      ((5 / 4 * x * (3 * Real.sinh x - x * Real.cosh x - 2 * x) : ℝ) : ℂ) := by
  let f := slPhi 1 (fun _ ↦ 1) 0
  let eta : ℝ → ℂ := fun t ↦
    ∫ u in (0 : ℝ)..t, ((u : ℂ) * deriv f u + (((2 : ℕ) : ℂ) - 1) * f u) *
      nsbfRecSigma f 1 u
  let theta : ℝ → ℂ := fun t ↦
    ∫ u in (0 : ℝ)..t, (1 / f u ^ 2) * (eta u - (u : ℂ) * f u * nsbfRecSigma f 1 u)
  have hf_eq : EqOn f (fun t ↦ Complex.cosh (t : ℂ)) (Icc 0 1) := fun _ ht ↦
    slPhi_const_one_zero ht
  have hf_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (Complex.sinh (t : ℂ)) t := fun t ht ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ Complex.cosh (s : ℂ)) (Complex.sinh (t : ℂ)) t :=
      (Complex.hasDerivAt_cosh (t : ℂ)).comp_ofReal
    exact hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hf_eq)
  have heta_val : ∀ u ∈ Icc (0 : ℝ) x,
      eta u = ((u * Real.cosh u ^ 2 / 4 + Real.sinh u * Real.cosh u / 8 + u / 8 -
        u * Real.cosh u / 2 : ℝ) : ℂ) := fun u hu ↦ by
    let E : ℝ → ℝ := fun s ↦
      s * Real.cosh s ^ 2 / 4 + Real.sinh s * Real.cosh s / 8 + s / 8 - s * Real.cosh s / 2
    let g : ℝ → ℝ := fun s ↦ (s * Real.sinh s + Real.cosh s) * ((Real.cosh s - 1) / 2)
    have hE_d : ∀ s : ℝ, HasDerivAt E (g s) s := fun s ↦ by
      have d1 := ((hasDerivAt_id' s).fun_mul ((Real.hasDerivAt_cosh s).fun_pow 2)).div_const 4
      have d2 := ((Real.hasDerivAt_sinh s).fun_mul (Real.hasDerivAt_cosh s)).div_const 8
      have d3 := (hasDerivAt_id' s).div_const 8
      have d4 := ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).div_const 2
      refine (((d1.fun_add d2).fun_add d3).fun_sub d4).congr_deriv ?_
      have hsq : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
      dsimp only [g]
      linear_combination -(1 / 8 : ℝ) * hsq
    have hE0 : E 0 = 0 := by simp [E]
    have hcongr : ∫ s in (0 : ℝ)..u,
        ((s : ℂ) * deriv f s + (((2 : ℕ) : ℂ) - 1) * f s) * nsbfRecSigma f 1 s =
        ((∫ s in (0 : ℝ)..u, g s : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hsu
      rw [uIoc_of_le hu.1] at hsu
      have hs_ioo : s ∈ Ioo 0 1 := ⟨hsu.1, hsu.2.trans_lt (hu.2.trans_lt hx.2)⟩
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs_ioo
      rw [nsbfRecSigma_one, (hf_d s hs_ioo).deriv, hf_eq hs_icc]
      dsimp only [g]
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      push_cast
      ring
    have hg_c : Continuous g := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (fun s _ ↦ hE_d s) (hg_c.intervalIntegrable 0 u)
    rw [hE0, sub_zero] at hftc
    dsimp only [eta]
    rw [hcongr, hftc]
  have htheta_val : theta x =
      ((-(x ^ 2 / 8) + x * Real.sinh x / (8 * Real.cosh x) : ℝ) : ℂ) := by
    let T : ℝ → ℝ := fun s ↦ -(s ^ 2 / 8) + s * Real.sinh s / (8 * Real.cosh s)
    let h : ℝ → ℝ := fun s ↦
      -(s / 4) + Real.sinh s / (8 * Real.cosh s) + s / (8 * Real.cosh s ^ 2)
    have hT_d : ∀ s : ℝ, HasDerivAt T (h s) s := fun s ↦ by
      have hcosh : 8 * Real.cosh s ≠ 0 := mul_ne_zero (by norm_num) (Real.cosh_pos s).ne'
      have d1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 8)) (-(s / 4)) s := by
        have hd := (((hasDerivAt_id' s).fun_pow 2).div_const 8).neg
        refine hd.congr_deriv ?_; ring
      have dnum := (hasDerivAt_id' s).fun_mul (Real.hasDerivAt_sinh s)
      have dden := (Real.hasDerivAt_cosh s).const_mul (8 : ℝ)
      refine (d1.fun_add (dnum.fun_div dden hcosh)).congr_deriv ?_
      have hsq : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
      dsimp only [h]
      field_simp [hcosh, (Real.cosh_pos s).ne']
      linear_combination (4 : ℝ) * s * hsq
    have hT0 : T 0 = 0 := by simp [T]
    have hcongr : ∫ u in (0 : ℝ)..x,
        (1 / f u ^ 2) * (eta u - (u : ℂ) * f u * nsbfRecSigma f 1 u) =
        ((∫ u in (0 : ℝ)..x, h u : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [uIoc_of_le hx.1.le] at hu
      have hu_icc0x : u ∈ Icc (0 : ℝ) x := Ioc_subset_Icc_self hu
      have hu_icc01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu_icc0x.1, hu_icc0x.2.trans hx.2.le⟩
      have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
      rw [heta_val u hu_icc0x, nsbfRecSigma_one, hf_eq hu_icc01]
      dsimp only [h]
      rw [← Complex.ofReal_cosh]
      norm_cast
      field_simp [hcosh]
      ring
    have hh_c : Continuous h :=
      ((continuous_id.div_const 4).neg.add
        (Real.continuous_sinh.div (continuous_const.mul Real.continuous_cosh)
          fun s ↦ mul_ne_zero (by norm_num) (Real.cosh_pos s).ne')).add
        (continuous_id.div (continuous_const.mul (Real.continuous_cosh.pow 2))
          fun s ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (Real.cosh_pos s).ne'))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
      (fun s _ ↦ hT_d s) (hh_c.intervalIntegrable 0 x)
    rw [hT0, sub_zero] at hftc
    dsimp only [theta]
    rw [hcongr, hftc]
  conv_lhs => rw [show (3 : ℕ) = 1 + 2 by norm_num, nsbfRecSigma_succ_succ]
  dsimp only
  simp only [show (1 : ℕ) + 1 = 2 by norm_num, OfNat.ofNat_ne_one, ↓reduceIte]
  change (2 * (2 : ℂ) + 1) / (2 * (2 : ℂ) - 3) *
      ((x : ℂ) ^ 2 * nsbfRecSigma f 1 x + 2 * (2 * (2 : ℂ) - 1) * f x * theta x) = _
  rw [show (2 * (2 : ℂ) + 1) / (2 * (2 : ℂ) - 3) = ((5 : ℝ) : ℂ) by norm_num,
    show 2 * (2 * (2 : ℂ) - 1) = ((6 : ℝ) : ℂ) by norm_num]
  rw [htheta_val, nsbfRecSigma_one, hf_eq (Ioo_subset_Icc_self hx)]
  dsimp only
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [← Complex.ofReal_cosh]
  norm_cast
  field_simp [hcosh]
  ring

private lemma three_mul_sinh_sub_lt_zero {x : ℝ} (hx : 0 < x) :
    3 * Real.sinh x - x * Real.cosh x - 2 * x < 0 := by
  let h : ℝ → ℝ := fun t ↦ 3 * Real.sinh t - t * Real.cosh t - 2 * t
  let h1 : ℝ → ℝ := fun t ↦ 2 * Real.cosh t - t * Real.sinh t - 2
  let h2 : ℝ → ℝ := fun t ↦ Real.sinh t - t * Real.cosh t
  let h3 : ℝ → ℝ := fun t ↦ -(t * Real.sinh t)
  have hh_d : ∀ t : ℝ, HasDerivAt h (h1 t) t := fun t ↦ by
    have d := ((Real.hasDerivAt_sinh t).const_mul 3).fun_sub
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)) |>.fun_sub
      ((hasDerivAt_id' t).const_mul 2)
    refine d.congr_deriv ?_; dsimp only [h1]; ring
  have hh1_d : ∀ t : ℝ, HasDerivAt h1 (h2 t) t := fun t ↦ by
    have d := ((Real.hasDerivAt_cosh t).const_mul 2).fun_sub
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_sinh t)) |>.fun_sub
      (hasDerivAt_const t (2 : ℝ))
    refine d.congr_deriv ?_; dsimp only [h2]; ring
  have hh2_d : ∀ t : ℝ, HasDerivAt h2 (h3 t) t := fun t ↦ by
    have d := (Real.hasDerivAt_sinh t).fun_sub ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t))
    refine d.congr_deriv ?_; dsimp only [h3]; ring
  have hh2_anti : StrictAntiOn h2 (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) (fun _ _ ↦ (hh2_d _).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hh2_d t).deriv]
        dsimp only [h3]
        exact neg_lt_zero.mpr (mul_pos ht (Real.sinh_pos_iff.mpr ht))
  have hh1_anti : StrictAntiOn h1 (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) (fun _ _ ↦ (hh1_d _).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hh1_d t).deriv]
        have hlt := hh2_anti (le_refl (0 : ℝ)) ht.le ht
        simpa [h2] using hlt
  have hh_anti : StrictAntiOn h (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) (fun _ _ ↦ (hh_d _).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hh_d t).deriv]
        have hlt := hh1_anti (le_refl (0 : ℝ)) ht.le ht
        simpa [h1] using hlt
  have hlt := hh_anti (le_refl (0 : ℝ)) hx.le hx
  simpa [h] using hlt

private lemma nsbfRecCoeffG_const_one_re_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (nsbfRecCoeffG (slPhi 1 (fun _ ↦ 1) 0) 1 x).re < 0 := by
  rw [nsbfRecCoeffG_apply, show 2 * (1 : ℕ) + 1 = 3 by norm_num,
    show 2 * (1 : ℕ) = 2 by norm_num, nsbfRecSigma_const_one_three hx]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hval : (2 * ((5 / 4 * x * (3 * Real.sinh x - x * Real.cosh x - 2 * x) : ℝ) : ℂ) /
      (x : ℂ) ^ 2) =
      (((5 / 2) * (3 * Real.sinh x - x * Real.cosh x - 2 * x) / x : ℝ) : ℂ) := by
    push_cast; field_simp [hxc]; ring
  rw [hval, Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
    (three_mul_sinh_sub_lt_zero hx.1)) hx.1

/-- Counterexample to Remark `recursive` (TeX lines 180–188): for `L = 1`, `q(x) ≡ 1`, and
`f = slPhi 1 (fun _ ↦ 1) 0`, `nsbfRecCoeffG f 1 (1 / 1024)` has strictly negative real part
whereas `slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) 1` has strictly positive real part. -/
theorem nsbfRecCoeffG_ne_slNsbfCosCoeff_const_one :
    nsbfRecCoeffG (slPhi 1 (fun _ ↦ 1) 0) 1 (1 / 1024) ≠
      slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) 1 := by
  have hx : (1 / 1024 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg := nsbfRecCoeffG_const_one_re_neg hx
  have happrox := slNsbfCosCoeff_const_one_one_approx (Ioo_subset_Ioc_self hx)
  have hpos_div : 0 < (slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) 1 / ((1 / 1024 : ℝ) : ℂ)).re := by
    have hb := (abs_le.mp happrox).1
    have hnum : (0 : ℝ) < (1 / 1024 : ℝ) ^ 3 / 24 - 5 / 9 * (1 / 1024 : ℝ) ^ 4 := by norm_num
    linarith
  have hpos : 0 < (slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) 1).re := by
    have hmul : slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) 1 =
        (slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) 1 / ((1 / 1024 : ℝ) : ℂ)) *
          ((1 / 1024 : ℝ) : ℂ) := by
      field_simp
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    positivity
  intro heq
  rw [heq] at hneg
  linarith

/-! ### Erratum 3b: Counterexamples to Unsigned `Eqsn` (TeX line 203) -/

/-- Counterexample to the unsigned cosine identity in `Eqsn` (TeX line 203) at `L = 1`,
`q(x) ≡ 1`, and `x = 1 / 1024`: `∑_{m < N} g_m(x) / x` does not converge to `ω(x) = x / 2`. -/
theorem eqsn_cos_counterexample :
    ¬ Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) m /
        ((1 / 1024 : ℝ) : ℂ))
      atTop (nhds (nsbfOmega (fun _ ↦ 1) (1 / 1024))) := by
  have hx : (1 / 1024 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxs : (1 / 1024 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hsigned := tendsto_signed_slNsbfCosCoeff_div_eq_omega zero_le_one
    (memLp_const (1 : ℝ)) hx
  intro huns
  have h2 : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hdiff := (huns.comp h2).sub (hsigned.comp h2)
  rw [sub_self] at hdiff
  have hre : Tendsto
      (fun K : ℕ ↦ ((∑ m ∈ Finset.range (2 * K),
          slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) m / ((1 / 1024 : ℝ) : ℂ)) -
        ∑ m ∈ Finset.range (2 * K),
          (-1 : ℂ) ^ m * (slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) m /
            ((1 / 1024 : ℝ) : ℂ))).re)
      atTop (nhds 0) := by
    have hre' := (Complex.continuous_re.tendsto 0).comp hdiff
    simp only [Complex.zero_re] at hre'
    refine hre'.congr fun K ↦ ?_
    dsimp only [Function.comp_def]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hbd : ∀ K ≥ 1,
      (2 * ((1 / 1024 : ℝ) ^ 3 / 24) - 4 * (16 / 5 * (1 / 1024 : ℝ) ^ 4)) ≤
        ((∑ m ∈ Finset.range (2 * K),
            slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) m / ((1 / 1024 : ℝ) : ℂ)) -
          ∑ m ∈ Finset.range (2 * K),
            (-1 : ℂ) ^ m * (slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) m /
              ((1 / 1024 : ℝ) : ℂ))).re := by
    intro K hK
    have ha1 := (slNsbfCosCoeff_const_one_one_approx hx).trans
      (show (5 / 9 : ℝ) * (1 / 1024 : ℝ) ^ 4 ≤ 16 / 5 * (1 / 1024 : ℝ) ^ 4 by norm_num)
    exact diff_signed_odd_bound
      (fun m ↦ slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024) m / ((1 / 1024 : ℝ) : ℂ))
      ha1 (tail_cos_const_one_bound hxs) hK
  have hlim_ge :
      (2 * ((1 / 1024 : ℝ) ^ 3 / 24) - 4 * (16 / 5 * (1 / 1024 : ℝ) ^ 4)) ≤ 0 :=
    ge_of_tendsto hre (eventually_ge_atTop 1 |>.mono hbd)
  norm_num at hlim_ge

/-- Counterexample to the unsigned sine identity in `Eqsn` (TeX line 203) at `L = 1`, `q(x) ≡ 1`,
and `x = 1 / 1024`: `∑_{m < N} s_m(x) / x` does not converge to `ω(x) = x / 2`. -/
theorem eqsn_sin_counterexample :
    ¬ Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024) m /
        ((1 / 1024 : ℝ) : ℂ))
      atTop (nhds (nsbfOmega (fun _ ↦ 1) (1 / 1024))) := by
  have hx : (1 / 1024 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxs : (1 / 1024 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hsigned := tendsto_signed_slNsbfSinCoeff_div_eq_omega zero_le_one
    (memLp_const (1 : ℝ)) hx
  intro huns
  have h2 : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hdiff := (huns.comp h2).sub (hsigned.comp h2)
  rw [sub_self] at hdiff
  have hre : Tendsto
      (fun K : ℕ ↦ ((∑ m ∈ Finset.range (2 * K),
          slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024) m / ((1 / 1024 : ℝ) : ℂ)) -
        ∑ m ∈ Finset.range (2 * K),
          (-1 : ℂ) ^ m * (slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024) m /
            ((1 / 1024 : ℝ) : ℂ))).re)
      atTop (nhds 0) := by
    have hre' := (Complex.continuous_re.tendsto 0).comp hdiff
    simp only [Complex.zero_re] at hre'
    refine hre'.congr fun K ↦ ?_
    dsimp only [Function.comp_def]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hbd : ∀ K ≥ 1,
      (2 * ((1 / 1024 : ℝ) ^ 3 / 40) - 4 * (16 / 5 * (1 / 1024 : ℝ) ^ 4)) ≤
        ((∑ m ∈ Finset.range (2 * K),
            slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024) m / ((1 / 1024 : ℝ) : ℂ)) -
          ∑ m ∈ Finset.range (2 * K),
            (-1 : ℂ) ^ m * (slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024) m /
              ((1 / 1024 : ℝ) : ℂ))).re := by
    intro K hK
    have ha1 := (slNsbfSinCoeff_const_one_one_approx hx).trans
      (show (7 / 9 : ℝ) * (1 / 1024 : ℝ) ^ 4 ≤ 16 / 5 * (1 / 1024 : ℝ) ^ 4 by norm_num)
    exact diff_signed_odd_bound
      (fun m ↦ slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024) m / ((1 / 1024 : ℝ) : ℂ))
      ha1 (tail_sin_const_one_bound hxs) hK
  have hlim_ge :
      (2 * ((1 / 1024 : ℝ) ^ 3 / 40) - 4 * (16 / 5 * (1 / 1024 : ℝ) ^ 4)) ≤ 0 :=
    ge_of_tendsto hre (eventually_ge_atTop 1 |>.mono hbd)
  norm_num at hlim_ge

/-! ### Erratum 4: Counterexamples to Unsigned Indicators -/

private lemma nsbfIndicator1_const_one_not_tendsto_zero {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (1 / 1000)) :
    ¬ Tendsto
      (fun N : ℕ ↦
        nsbfIndicator1 N (slNsbfCosCoeff 1 (fun _ ↦ 1) x)
          (slNsbfSinCoeff 1 (fun _ ↦ 1) x))
      atTop (nhds 0) := by
  have hx1 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hxs : x ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hx.1, hx.2.trans (by norm_num)⟩
  let g : ℕ → ℂ := slNsbfCosCoeff 1 (fun _ ↦ 1) x
  let s : ℕ → ℂ := slNsbfSinCoeff 1 (fun _ ↦ 1) x
  let a : ℕ → ℂ := fun m ↦ g m / (x : ℂ) - s m / (x : ℂ)
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hsg := tendsto_signed_slNsbfCosCoeff_div_eq_omega zero_le_one (memLp_const (1 : ℝ)) hx1
  have hss := tendsto_signed_slNsbfSinCoeff_div_eq_omega zero_le_one (memLp_const (1 : ℝ)) hx1
  have hsigned : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * a m) atTop (nhds 0) := by
    have hsub := hsg.sub hss
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [a]; ring
  intro huns
  have hdiff0 : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, g m - ∑ m ∈ Finset.range N, s m)
      atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [nsbfIndicator1_apply] using huns)
  have huns_div : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, a m) atTop (nhds 0) := by
    have hdiv := hdiff0.div_const (x : ℂ)
    rw [zero_div] at hdiv
    refine hdiv.congr fun N ↦ ?_
    rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  have h2 : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hdiff := (huns_div.comp h2).sub (hsigned.comp h2)
  rw [sub_self] at hdiff
  have hre : Tendsto
      (fun K : ℕ ↦ ((∑ m ∈ Finset.range (2 * K), a m) -
        ∑ m ∈ Finset.range (2 * K), (-1 : ℂ) ^ m * a m).re) atTop (nhds 0) := by
    have hre' := (Complex.continuous_re.tendsto 0).comp hdiff
    simpa only [Function.comp_def, Complex.zero_re] using hre'
  have ha1 : |(a 1).re - x ^ 3 / 60| ≤ 32 / 5 * x ^ 4 := by
    have hg1 := slNsbfCosCoeff_const_one_one_approx hx1
    have hs1 := slNsbfSinCoeff_const_one_one_approx hx1
    have heq : (a 1).re - x ^ 3 / 60 =
        ((g 1 / (x : ℂ)).re - x ^ 3 / 24) - ((s 1 / (x : ℂ)).re - x ^ 3 / 40) := by
      simp only [a, Complex.sub_re]
      ring
    rw [heq]
    calc |((g 1 / (x : ℂ)).re - x ^ 3 / 24) - ((s 1 / (x : ℂ)).re - x ^ 3 / 40)|
        ≤ |(g 1 / (x : ℂ)).re - x ^ 3 / 24| + |(s 1 / (x : ℂ)).re - x ^ 3 / 40| := abs_sub _ _
      _ ≤ 5 / 9 * x ^ 4 + 7 / 9 * x ^ 4 := add_le_add hg1 hs1
      _ ≤ 32 / 5 * x ^ 4 := by
        have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx.1.le 4
        linarith
  have htail : ∀ N : ℕ, ∑ m ∈ Finset.Ico 2 N, ‖a m‖ ≤ 32 / 5 * x ^ 4 := fun N ↦ by
    have h1 := tail_cos_const_one_bound hxs N
    have h2' := tail_sin_const_one_bound hxs N
    calc ∑ m ∈ Finset.Ico 2 N, ‖a m‖
        ≤ ∑ m ∈ Finset.Ico 2 N, (‖g m / (x : ℂ)‖ + ‖s m / (x : ℂ)‖) :=
          Finset.sum_le_sum fun m _ ↦ norm_sub_le _ _
      _ = (∑ m ∈ Finset.Ico 2 N, ‖g m / (x : ℂ)‖) + ∑ m ∈ Finset.Ico 2 N, ‖s m / (x : ℂ)‖ :=
          Finset.sum_add_distrib
      _ ≤ 16 / 5 * x ^ 4 + 16 / 5 * x ^ 4 := add_le_add h1 h2'
      _ = 32 / 5 * x ^ 4 := by ring
  have hbd : ∀ K ≥ 1,
      2 * (x ^ 3 / 60) - 4 * (32 / 5 * x ^ 4) ≤
        ((∑ m ∈ Finset.range (2 * K), a m) -
          ∑ m ∈ Finset.range (2 * K), (-1 : ℂ) ^ m * a m).re := fun K hK ↦
    diff_signed_odd_bound a ha1 htail hK
  have hlim_ge : 2 * (x ^ 3 / 60) - 4 * (32 / 5 * x ^ 4) ≤ 0 :=
    ge_of_tendsto hre (eventually_ge_atTop 1 |>.mono hbd)
  have hpos : 0 < 2 * (x ^ 3 / 60) - 4 * (32 / 5 * x ^ 4) := by
    have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
    have hfac : 2 * (x ^ 3 / 60) - 4 * (32 / 5 * x ^ 4) = x ^ 3 * (1 / 30 - 128 / 5 * x) := by
      ring
    rw [hfac]
    exact mul_pos hx3 (by linarith [hx.2])
  linarith

/-- Counterexample to Remark `RemarkEpsilon` / Equation `IndDirect` (TeX lines 347–356):
at `L = 1`, `q(x) ≡ 1`, and `x = 1 / 1024`, the unsigned direct truncation indicator
`ε_{1,N} = ‖∑_{m < N} g_m(x) - ∑_{m < N} s_m(x)‖` fails to tend to `0` as `N → ∞`. -/
theorem remarkEpsilon_indicator1_counterexample :
    ¬ Tendsto
      (fun N : ℕ ↦
        nsbfIndicator1 N (slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024))
          (slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024)))
      atTop (nhds 0) :=
  nsbfIndicator1_const_one_not_tendsto_zero ⟨by norm_num, by norm_num⟩

private lemma goursatPicard_eq_const_one_of_eqOn {δ : ℝ} (hδ1 : δ ≤ 1) {p : ℝ → ℝ}
    (hp : ∀ ζ ∈ Icc 0 δ, p ζ = 1) (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ δ) :
    SingularSturmLiouville.goursatPicard
        (Set.indicator (Ioc 0 δ) (fun t ↦ (p t : ℂ))) k (u, v) =
      SingularSturmLiouville.goursatPicard
        (Set.indicator (Ioc 0 1) (fun _ ↦ (1 : ℂ))) k (u, v) := by
  induction k generalizing u v with
  | zero =>
    rw [SingularSturmLiouville.goursatPicard_zero, SingularSturmLiouville.goursatPicard_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hu] at hs
    have hsδ : s ∈ Ioc 0 δ := ⟨hs.1, hs.2.trans (by linarith)⟩
    have hs1 : s ∈ Ioc 0 1 := ⟨hsδ.1, hsδ.2.trans hδ1⟩
    rw [Set.indicator_of_mem hsδ, Set.indicator_of_mem hs1, hp s (Ioc_subset_Icc_self hsδ),
      Complex.ofReal_one]
  | succ k ih =>
    rw [SingularSturmLiouville.goursatPicard_succ, SingularSturmLiouville.goursatPicard_succ]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun α hα ↦ ?_)
    rw [uIoc_of_le hu] at hα
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun β hβ ↦ ?_)
    rw [uIoc_of_le hv] at hβ
    have hmemδ : α + β ∈ Ioc 0 δ := ⟨add_pos hα.1 hβ.1, by linarith [hα.2, hβ.2, huv]⟩
    have hmem1 : α + β ∈ Ioc 0 1 := ⟨hmemδ.1, hmemδ.2.trans hδ1⟩
    rw [Set.indicator_of_mem hmemδ, Set.indicator_of_mem hmem1,
      hp (α + β) (Ioc_subset_Icc_self hmemδ), Complex.ofReal_one,
      ih hα.1.le hβ.1.le (by linarith [hα.2, hβ.2, huv])]

/-- Counterexample to Remark `RemarkEpsilonAtDelta` (TeX lines 455–464): for the admissible
refractive index `n(r) = 1 / (2 r + 2048)²`, the transformed potential is `p ≡ 1` with
`δ = (1 / 2) log(2050 / 2048) ∈ (0, 1 / 1000]`, and the unsigned endpoint indicator `ε_{1,N}(δ)`
fails to tend to `0` as `N → ∞`. -/
theorem remarkEpsilonAtDelta_counterexample :
    let n : ℝ → ℝ := fun r ↦ 1 / (2 * r + 2048) ^ 2
    IsAdmissibleRefractiveIndex n ∧
      ¬ Tendsto (fun N : ℕ ↦ nsbfIndicator1AtDelta N (tepCosCoeff n) (tepSinCoeff n))
        atTop (nhds 0) := by
  let n : ℝ → ℝ := fun r ↦ 1 / (2 * r + 2048) ^ 2
  have hn_pos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < n r := fun r hr ↦
    div_pos one_pos (pow_pos (by linarith [hr.1]) 2)
  have hn : IsAdmissibleRefractiveIndex n := by
    refine isAdmissibleRefractiveIndex_of_contDiffOn hn_pos ?_
    have hfun : EqOn n (fun r : ℝ ↦ 1 / (2 * r + 2048) ^ 2) (Icc 0 1) := fun _ _ ↦ rfl
    exact ((contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1)).div
      (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).pow 2)
      fun r hr ↦ pow_ne_zero 2 (by linarith [hr.1] : 2 * r + 2048 ≠ 0)).congr hfun
  refine ⟨hn, ?_⟩
  set δ : ℝ := liouvilleDelta n
  have hδ_eq : δ = (1 / 2) * Real.log (2050 / 2048) := by
    let F : ℝ → ℝ := fun t ↦ -(1 / 2) * Real.log (2 * t + 2048)
    have hF_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (-Real.sqrt (n t)) t := fun t ht ↦ by
      have hu : 2 * t + 2048 ≠ 0 := by linarith [ht.1]
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s + 2048) 2 t := by
        simpa using ((hasDerivAt_id' t).const_mul 2).fun_add (hasDerivAt_const t (2048 : ℝ))
      have hd := ((Real.hasDerivAt_log hu).comp t hlin).const_mul (-(1 / 2 : ℝ))
      refine hd.congr_deriv ?_
      have hsqrt : Real.sqrt (n t) = 1 / (2 * t + 2048) := by
        dsimp only [n]
        rw [show (1 : ℝ) / (2 * t + 2048) ^ 2 = (1 / (2 * t + 2048)) ^ 2 by rw [div_pow, one_pow],
          Real.sqrt_sq (div_nonneg zero_le_one (by linarith [ht.1]))]
      rw [hsqrt]
      field_simp [hu]
    have hint : IntervalIntegrable (fun t ↦ -Real.sqrt (n t)) volume 0 1 :=
      (hn.continuousOn.sqrt.neg).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hF_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF_d t (Ioo_subset_Icc_self ht)) hint
    rw [intervalIntegral.integral_neg, ← liouvilleDelta_def] at hftc
    have hF1 : F 1 = -(1 / 2) * Real.log 2050 := by norm_num [F]
    have hF0 : F 0 = -(1 / 2) * Real.log 2048 := by norm_num [F]
    rw [hF1, hF0] at hftc
    rw [Real.log_div (by norm_num) (by norm_num)]
    change δ = _
    linarith
  have hδ_pos : 0 < δ := liouvilleDelta_pos hn
  have hδ_le : δ ≤ 1 / 1000 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2050 / 2048)
    rw [hδ_eq]
    linarith
  have hδ_mem : δ ∈ Ioc (0 : ℝ) (1 / 1000) := ⟨hδ_pos, hδ_le⟩
  have hδ1 : δ ≤ 1 := hδ_le.trans (by norm_num)
  have hp_r : ∀ r ∈ Icc (0 : ℝ) 1, liouvillePotentialOfRadius n r = 1 := fun r hr ↦ by
    let u : ℝ → ℝ := fun t ↦ 2 * t + 2048
    let f1 : ℝ → ℝ := fun t ↦ -4 / u t ^ 3
    let f2 : ℝ → ℝ := fun t ↦ 24 / u t ^ 4
    have hu_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < u t := fun t ht ↦ by dsimp only [u]; linarith [ht.1]
    have hu_d : ∀ t : ℝ, HasDerivAt u 2 t := fun t ↦
      (((hasDerivAt_id' t).const_mul 2).fun_add (hasDerivAt_const t (2048 : ℝ))).congr_deriv
        (by ring)
    have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt n (f1 t) t := fun t ht ↦ by
      have hd := (hasDerivAt_const t (1 : ℝ)).fun_div ((hu_d t).fun_pow 2)
        (pow_ne_zero 2 (hu_pos t ht).ne')
      refine hd.congr_deriv ?_
      dsimp only [f1]; field_simp [(hu_pos t ht).ne']; ring
    have hf1_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t ht ↦ by
      have hd := (hasDerivAt_const t (-4 : ℝ)).fun_div ((hu_d t).fun_pow 3)
        (pow_ne_zero 3 (hu_pos t ht).ne')
      refine hd.congr_deriv ?_
      dsimp only [f2]; field_simp [(hu_pos t ht).ne']; ring
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin n (Icc (0 : ℝ) 1) t = f1 t := fun t ht ↦
      (hf_d t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have h2 : derivWithin (derivWithin n (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) r = f2 r := by
      have hd : HasDerivWithinAt (derivWithin n (Icc (0 : ℝ) 1)) (f2 r) (Icc (0 : ℝ) 1) r :=
        ((hf1_d r hr).hasDerivWithinAt).congr h1 (h1 r hr)
      exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
    rw [liouvillePotentialOfRadius_apply, h1 r hr, h2]
    dsimp only [n, f1, f2]
    have hun : u r ≠ 0 := (hu_pos r hr).ne'
    change (24 / u r ^ 4) / (4 * (1 / u r ^ 2) ^ 2) -
        5 * (-4 / u r ^ 3) ^ 2 / (16 * (1 / u r ^ 2) ^ 3) = 1
    field_simp [hun]
    ring
  have hp : ∀ ζ ∈ Icc 0 δ, liouvillePotential n ζ = 1 := fun ζ hζ ↦ by
    rw [liouvillePotential_apply]
    exact hp_r _ (liouvilleRadius_mem_Icc hn hζ)
  have hker : ∀ s ∈ Icc (-1 : ℝ) 1,
      SingularSturmLiouville.transmutationKernel δ (fun t ↦ (liouvillePotential n t : ℂ))
          δ (δ * s) =
        SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) δ (δ * s) := fun s hs ↦ by
    have hu : 0 ≤ (δ + δ * s) / 2 := by nlinarith [hδ_pos, hs.1]
    have hv : 0 ≤ (δ - δ * s) / 2 := by nlinarith [hδ_pos, hs.2]
    have huv : (δ + δ * s) / 2 + (δ - δ * s) / 2 ≤ δ := by linarith
    rw [SingularSturmLiouville.transmutationKernel_apply,
      SingularSturmLiouville.transmutationGoursat_apply,
      SingularSturmLiouville.transmutationKernel_apply,
      SingularSturmLiouville.transmutationGoursat_apply]
    refine tsum_congr fun k ↦ goursatPicard_eq_const_one_of_eqOn hδ1 hp k hu hv huv
  have hcos : ∀ m : ℕ, tepCosCoeff n m = slNsbfCosCoeff 1 (fun _ ↦ 1) δ m := fun m ↦ by
    rw [tepCosCoeff_apply, slNsbfCosCoeff_apply, SingularSturmLiouville.nsbfCosCoeff_def,
      SingularSturmLiouville.nsbfMomentEven_def, slNsbfCosCoeff_apply,
      SingularSturmLiouville.nsbfCosCoeff_def, SingularSturmLiouville.nsbfMomentEven_def]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    rw [hker s hs, show (fun t : ℝ ↦ ((1 : ℝ) : ℂ)) = fun _ ↦ 1 by ext; simp]
  have hsin : ∀ m : ℕ, tepSinCoeff n m = slNsbfSinCoeff 1 (fun _ ↦ 1) δ m := fun m ↦ by
    rw [tepSinCoeff_apply, slNsbfSinCoeff_apply, SingularSturmLiouville.nsbfSinCoeff_def,
      SingularSturmLiouville.nsbfMomentOdd_def, slNsbfSinCoeff_apply,
      SingularSturmLiouville.nsbfSinCoeff_def, SingularSturmLiouville.nsbfMomentOdd_def]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    rw [hker s hs, show (fun t : ℝ ↦ ((1 : ℝ) : ℂ)) = fun _ ↦ 1 by ext; simp]
  have hind : (fun N : ℕ ↦ nsbfIndicator1AtDelta N (tepCosCoeff n) (tepSinCoeff n)) =
      fun N : ℕ ↦
        nsbfIndicator1 N (slNsbfCosCoeff 1 (fun _ ↦ 1) δ) (slNsbfSinCoeff 1 (fun _ ↦ 1) δ) := by
    ext N
    simp only [nsbfIndicator1AtDelta_apply, nsbfIndicator1_apply, hcos, hsin]
  rw [hind]
  exact nsbfIndicator1_const_one_not_tendsto_zero hδ_mem

end

end Papers.arxiv_2507_16554

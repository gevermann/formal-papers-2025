module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "Computing the unitary best
   approximant to the exponential function", arXiv:2504.10062, https://arxiv.org/abs/2504.10062.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10062.ErrorSandwich

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 3: Monotonicity, Continuity, Transfer, and A Priori Frequency Estimates

This module formalizes Section 3 of Tobias Jawecki, *"Computing the unitary best approximant to the
exponential function"* (`arXiv:2504.10062`), including:

* Monotonicity, 1-Lipschitz continuity, vanishing at `0`, endpoint value `2` at `(n + 1) * π`,
  intermediate-value solvability of `(3.1)`, and frequency-transfer guarantees (`L505`, `L512`).
* The experimental-data estimate `ω_e` (`(3.3)` and Table 1 coefficients, including extrapolation
  for `ε < 10⁻¹⁴`), plus the suggested switching rule at `ε < 10 ^ (-2 * (n - 4) / 3)` (`L817`).
* The asymptotic error estimate and both equivalent forms `(3.4a)` and `(3.4b)` of `ω_a`.

## Source correspondence

`manuscript.tex`:
* Eq. `(3.1)` & L505: `Papers.arxiv_2504_10062.bestError_mono_omega`,
  `Papers.arxiv_2504_10062.abs_unitaryBestError_sub_le`,
  `Papers.arxiv_2504_10062.continuous_unitaryBestError`,
  `Papers.arxiv_2504_10062.tendsto_unitaryBestError_zero`,
  `Papers.arxiv_2504_10062.unitaryBestError_cutoff_eq_two`,
  `Papers.arxiv_2504_10062.tendsto_unitaryBestError_cutoff`,
  `Papers.arxiv_2504_10062.exists_omega_of_unitaryBestError_eq`.
* L512: `Papers.arxiv_2504_10062.error_transfer_of_le_omega`.
* Eqs. `(3.2)`–`(3.3)` & Table 1: `Papers.arxiv_2504_10062.coeffPa`,
  `Papers.arxiv_2504_10062.coeffPb`, `Papers.arxiv_2504_10062.polyPa`,
  `Papers.arxiv_2504_10062.polyPb`, `Papers.arxiv_2504_10062.polyPaExtrap`,
  `Papers.arxiv_2504_10062.polyPbExtrap`, `Papers.arxiv_2504_10062.omegaEmpirical`,
  `Papers.arxiv_2504_10062.omegaSuggested`.
* Eqs. `(3.4a)`–`(3.4b)`: `Papers.arxiv_2504_10062.asympErrorEstimate`,
  `Papers.arxiv_2504_10062.omegaAsymp`, `Papers.arxiv_2504_10062.omegaAsympOverflowSafe`,
  `Papers.arxiv_2504_10062.omegaAsymp_eq_overflowSafe`,
  `Papers.arxiv_2504_10062.asympErrorEstimate_omegaAsymp_eq`.

## Formalization Notes

None (the typographic misprint `b_{10} t^{10}` for `a_{10} t^{10}` in `(3.3b)` L556 is resolved
unambiguously by Table 1).
-/

public section

namespace Papers.arxiv_2504_10062

open scoped Polynomial Real

/-! ### Monotonicity, Continuity, Cutoff, and Frequency Transfer (Section 3, L505 & L512) -/

/-- **Monotonicity in frequency (L505)**: for `0 ≤ ω₂ ≤ ω₁`, the unitary best approximation error
satisfies `‖r̃(ω₂) - exp(ω₂ ·)‖ ≤ ‖r̃(ω₁) - exp(ω₁ ·)‖`. -/
theorem bestError_mono_omega {n : ℕ} {ω₁ ω₂ : ℝ} (hω₂ : 0 ≤ ω₂) (h21 : ω₂ ≤ ω₁) :
    RatFunc.imagUniformError ω₂ (RatFunc.unitaryBestApproximant n ω₂) ≤
      RatFunc.imagUniformError ω₁ (RatFunc.unitaryBestApproximant n ω₁) := by
  rw [RatFunc.imagUniformError_unitaryBestApproximant,
    RatFunc.imagUniformError_unitaryBestApproximant]
  exact RatFunc.unitaryBestError_mono hω₂ h21

/-- **Error transfer under frequency shrinking (L512)**: for `0 ≤ ω₂ ≤ ω₁` with `0 < ω₁`,
rescaling `r̃₁ = unitaryBestApproximant n ω₁` as `r̃₁(ω₂ z / ω₁)` gives an approximant in
`RatFunc.unitaryRatSet n` for `exp(ω₂ ·)` on `i[-1, 1]` whose error is at most that of `r̃₁` at
`ω₁`, and equivalently `r̂₁(z) = r̃₁(z / ω₁)` on `[-ω₂, ω₂] ⊆ [-ω₁, ω₁]` achieves at most the
error on `[-ω₁, ω₁]`. -/
theorem error_transfer_of_le_omega {n : ℕ} {ω₁ ω₂ : ℝ} (hω₂ : 0 ≤ ω₂) (h21 : ω₂ ≤ ω₁)
    (hω₁ : 0 < ω₁) :
    let r₁ := RatFunc.unitaryBestApproximant n ω₁
    let r₂ := RatFunc.scaleReal (ω₂ / ω₁) r₁
    let rHat := RatFunc.scaleReal ω₁⁻¹ r₁
    r₂ ∈ RatFunc.unitaryRatSet n ∧
    RatFunc.imagUniformError ω₂ r₂ ≤ RatFunc.imagUniformError ω₁ r₁ ∧
    sSup ((fun x : ℝ ↦
        ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
          Set.Icc (-ω₂) ω₂) ≤
      sSup ((fun x : ℝ ↦
        ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
          Set.Icc (-ω₁) ω₁) := by
  intro r₁ r₂ rHat
  have hr₁ := RatFunc.unitaryBestApproximant_mem_unitaryRatSet n ω₁
  have hu₁ := RatFunc.unitaryBestApproximant_isImagUnitary n ω₁
  have hr₂ : r₂ ∈ RatFunc.unitaryRatSet n := RatFunc.scaleReal_mem_unitaryRatSet (ω₂ / ω₁) hr₁
  have hc0 : 0 ≤ ω₂ / ω₁ := div_nonneg hω₂ hω₁.le
  have hc1 : ω₂ / ω₁ ≤ 1 := (div_le_one hω₁).mpr h21
  have hcw : (ω₂ / ω₁) * ω₁ = ω₂ := div_mul_cancel₀ ω₂ hω₁.ne'
  have herr_le : RatFunc.imagUniformError ω₂ r₂ ≤ RatFunc.imagUniformError ω₁ r₁ := by
    have hs := RatFunc.imagUniformError_scaleReal_le (ω := ω₁) hc0 hc1 hu₁
    rwa [hcw] at hs
  refine ⟨hr₂, herr_le, ?_⟩
  have hsub : Set.Icc (-ω₂) ω₂ ⊆ Set.Icc (-ω₁) ω₁ :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hne : (Set.Icc (-ω₂) ω₂).Nonempty := ⟨0, by linarith, by linarith⟩
  have huHat : rHat.IsImagUnitary := RatFunc.scaleReal_isImagUnitary ω₁⁻¹ hu₁
  have hcont : Continuous (fun x : ℝ ↦
      ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) := by
    refine Continuous.norm (huHat.continuous_eval_imag.sub ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hbdd : BddAbove ((fun x : ℝ ↦
      ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
        Set.Icc (-ω₁) ω₁) :=
    (isCompact_Icc.image hcont).bddAbove
  exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub)

private lemma abs_imagUniformError_sub_le_abs_omega {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    (ω₁ ω₂ : ℝ) :
    |RatFunc.imagUniformError ω₁ r - RatFunc.imagUniformError ω₂ r| ≤ |ω₁ - ω₂| := by
  have hpt : ∀ a b : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * a * x)‖ ≤
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * b * x)‖ + |a - b| := by
    intro a b x hx
    have htri : ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * a * x)‖ ≤
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * b * x)‖ +
          ‖Complex.exp (Complex.I * b * x) - Complex.exp (Complex.I * a * x)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hchord : ‖Complex.exp (Complex.I * b * x) - Complex.exp (Complex.I * a * x)‖ ≤
        |a - b| := by
      have harg1 : Complex.I * (b : ℂ) * (x : ℂ) = Complex.I * ((b * x : ℝ) : ℂ) := by
        push_cast; ring
      have harg2 : Complex.I * (a : ℂ) * (x : ℂ) = Complex.I * ((a * x : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg1, harg2, RatFunc.norm_exp_I_mul_sub_exp_I_mul]
      have hsin : |Real.sin ((b * x - a * x) / 2)| ≤ |(b * x - a * x) / 2| :=
        Real.abs_sin_le_abs
      have hxabs : |x| ≤ 1 := abs_le.mpr hx
      calc 2 * |Real.sin ((b * x - a * x) / 2)|
          ≤ 2 * |(b * x - a * x) / 2| := mul_le_mul_of_nonneg_left hsin (by norm_num)
        _ = |(b - a) * x| := by
            rw [show (b * x - a * x) / 2 = ((b - a) * x) / 2 by ring, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
        _ = |b - a| * |x| := abs_mul _ _
        _ ≤ |b - a| * 1 := mul_le_mul_of_nonneg_left hxabs (abs_nonneg _)
        _ = |a - b| := by rw [mul_one, abs_sub_comm]
    linarith
  have h12 : RatFunc.imagUniformError ω₁ r ≤ RatFunc.imagUniformError ω₂ r + |ω₁ - ω₂| := by
    rw [hr.imagUniformError_le_iff]
    intro x hx
    have hle := hr.norm_sub_exp_le_imagUniformError (ω := ω₂) hx
    linarith [hpt ω₁ ω₂ x hx]
  have h21 : RatFunc.imagUniformError ω₂ r ≤ RatFunc.imagUniformError ω₁ r + |ω₁ - ω₂| := by
    rw [hr.imagUniformError_le_iff]
    intro x hx
    have hle := hr.norm_sub_exp_le_imagUniformError (ω := ω₁) hx
    have hpt' := hpt ω₂ ω₁ x hx
    rw [abs_sub_comm] at hpt'
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **1-Lipschitz bound in frequency**: `|E_n(ω₁) - E_n(ω₂)| ≤ |ω₁ - ω₂|`. -/
theorem abs_unitaryBestError_sub_le (n : ℕ) (ω₁ ω₂ : ℝ) :
    |RatFunc.unitaryBestError n ω₁ - RatFunc.unitaryBestError n ω₂| ≤ |ω₁ - ω₂| := by
  have hle : ∀ a b : ℝ, RatFunc.unitaryBestError n a ≤ RatFunc.unitaryBestError n b + |a - b| := by
    intro a b
    set rb := RatFunc.unitaryBestApproximant n b
    have hrb_mem := RatFunc.unitaryBestApproximant_mem_unitaryRatSet n b
    have hrb_u := RatFunc.unitaryBestApproximant_isImagUnitary n b
    have h1 := RatFunc.unitaryBestError_le_imagUniformError (ω := a) hrb_mem
    have h2 := (abs_le.mp (abs_imagUniformError_sub_le_abs_omega hrb_u a b)).2
    have h3 : RatFunc.imagUniformError b rb = RatFunc.unitaryBestError n b :=
      RatFunc.imagUniformError_unitaryBestApproximant n b
    linarith
  have h12 := hle ω₁ ω₂
  have h21 := hle ω₂ ω₁
  rw [abs_sub_comm] at h21
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Continuity in frequency (L505)**: `ω ↦ unitaryBestError n ω` is continuous on `ℝ`. -/
theorem continuous_unitaryBestError (n : ℕ) : Continuous (RatFunc.unitaryBestError n) := by
  refine continuous_iff_continuousAt.mpr fun ω₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {ω} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (abs_unitaryBestError_sub_le n ω ω₀).trans_lt hdist

/-- **Vanishing as `ω → 0` (L505)**: `unitaryBestError n ω → 0` as `ω → 0`. -/
theorem tendsto_unitaryBestError_zero (n : ℕ) :
    Filter.Tendsto (RatFunc.unitaryBestError n) (nhds 0) (nhds 0) := by
  simpa [RatFunc.unitaryBestError_zero n] using (continuous_unitaryBestError n).tendsto 0

private lemma prod_poly_deriv_div_eval (m : Multiset ℂ) (w : ℂ) (hw : ∀ z ∈ m, w - z ≠ 0) :
    ((m.map (fun z ↦ Polynomial.X - Polynomial.C z)).prod).derivative.eval w /
      ((m.map (fun z ↦ Polynomial.X - Polynomial.C z)).prod).eval w =
      (m.map (fun z ↦ (w - z)⁻¹)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
      have hwa : w - a ≠ 0 := hw a (Multiset.mem_cons_self a m)
      have hwm : ∀ z ∈ m, w - z ≠ 0 := fun z hz ↦ hw z (Multiset.mem_cons_of_mem hz)
      have hprod_ne : ((m.map (fun z ↦ Polynomial.X - Polynomial.C z)).prod).eval w ≠ 0 := by
        rw [Polynomial.eval_multiset_prod]
        exact Multiset.prod_ne_zero fun hy ↦ by
          rw [Multiset.mem_map] at hy
          obtain ⟨p, hp, hpe⟩ := hy
          rw [Multiset.mem_map] at hp
          obtain ⟨z, hz, rfl⟩ := hp
          exact hwm z hz (by simpa using hpe)
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul, Multiset.map_cons, Multiset.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← ih hwm]
      field_simp [hwa, hprod_ne]

private lemma phaseFun_diff_Icc_bound {n : ℕ} {r : RatFunc ℂ} (hr : r ∈ RatFunc.unitaryRatSet n) :
    |RatFunc.phaseFun r 1 - RatFunc.phaseFun r (-1)| ≤ 2 * (n : ℝ) * Real.pi := by
  classical
  have hu := (RatFunc.mem_unitaryRatSet_iff.mp hr).2.2
  have hdeg_le : r.num.natDegree ≤ n := (RatFunc.mem_unitaryRatSet_iff.mp hr).1
  obtain ⟨θ, A, B, hA_deg, hB_deg, _, _, hAB_pos, hrep⟩ := hu.exists_realPoly_pair
  set P : ℂ[X] := A.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ)
  have hevMap : ∀ (f : ℝ[X]) (x : ℝ),
      (f.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((f.eval x : ℝ) : ℂ) := fun f x ↦ by
    simpa [Polynomial.eval_map] using
      (Polynomial.hom_eval₂ f (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm
  have hP_eval : ∀ x : ℝ,
      P.eval (x : ℂ) = ((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ) := fun x ↦ by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hevMap]
  have hP_deriv_eval : ∀ x : ℝ, P.derivative.eval (x : ℂ) =
      ((A.derivative.eval x : ℝ) : ℂ) + Complex.I * ((B.derivative.eval x : ℝ) : ℂ) := fun x ↦ by
    have hPd : P.derivative = A.derivative.map (algebraMap ℝ ℂ) +
        Polynomial.C Complex.I * B.derivative.map (algebraMap ℝ ℂ) := by
      simp only [P, Polynomial.derivative_add, Polynomial.derivative_map,
        Polynomial.derivative_C_mul]
    rw [hPd]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hevMap]
  have hP_eval_ne : ∀ x : ℝ, P.eval (x : ℂ) ≠ 0 := fun x h0 ↦ by
    have h1 := hP_eval x
    rw [h0] at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_im,
      Complex.add_im, Complex.mul_im, one_mul] at hre him
    have hre' : A.eval x = 0 := by simpa using hre.symm
    have him' : B.eval x = 0 := by simpa using him.symm
    have hsq : A.eval x ^ 2 + B.eval x ^ 2 = 0 := by rw [hre', him']; norm_num
    linarith [hAB_pos x]
  have hP_ne : P ≠ 0 := fun h0 ↦ hP_eval_ne 0 (by rw [h0, Polynomial.eval_zero])
  have hP_deg : P.natDegree ≤ n := by
    have h1 : (A.map (algebraMap ℝ ℂ)).natDegree ≤ n :=
      (Polynomial.natDegree_map_le).trans (hA_deg.trans hdeg_le)
    have h2 : (Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ)).natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_map_le).trans (hB_deg.trans hdeg_le))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hroots_im : ∀ z ∈ P.roots, z.im ≠ 0 := fun z hz him0 ↦ by
    have hzr : P.IsRoot z := (Polynomial.mem_roots hP_ne).mp hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [Polynomial.IsRoot.def, hz_eq] at hzr
    exact hP_eval_ne z.re hzr
  have hsplit : P = Polynomial.C P.leadingCoeff *
      (P.roots.map (fun z ↦ Polynomial.X - Polynomial.C z)).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hderiv_phase : ∀ x : ℝ,
      deriv (RatFunc.phaseFun r) x =
        (P.roots.map (fun z ↦ 2 * z.im / ((x - z.re) ^ 2 + z.im ^ 2))).sum := fun x ↦ by
    have hP'_div_im : (P.derivative.eval (x : ℂ) / P.eval (x : ℂ)).im =
        deriv (RatFunc.phaseFun r) x / 2 := by
      rw [hu.deriv_phaseFun_eq_of_realPoly_pair hAB_pos hrep x, hP_deriv_eval x, hP_eval x,
        Complex.div_im, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero]
      have hdx : A.eval x ^ 2 + B.eval x ^ 2 ≠ 0 := (hAB_pos x).ne'
      field_simp [hdx]
    have hroots_x : ∀ z ∈ P.roots, (x : ℂ) - z ≠ 0 := fun z hz h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.zero_im] at him
      exact hroots_im z hz him
    set Q : ℂ[X] := (P.roots.map (fun z ↦ Polynomial.X - Polynomial.C z)).prod
    have hQ_ne : Q.eval (x : ℂ) ≠ 0 := by
      dsimp [Q]
      rw [Polynomial.eval_multiset_prod]
      exact Multiset.prod_ne_zero fun hy ↦ by
        rw [Multiset.mem_map] at hy
        obtain ⟨p, hp, hpe⟩ := hy
        rw [Multiset.mem_map] at hp
        obtain ⟨z, hz, rfl⟩ := hp
        exact hroots_x z hz (by simpa using hpe)
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hdiv_eq : P.derivative.eval (x : ℂ) / P.eval (x : ℂ) =
        (P.roots.map (fun z ↦ ((x : ℂ) - z)⁻¹)).sum := by
      have hPd : P.derivative = Polynomial.C P.leadingCoeff * Q.derivative := by
        conv_lhs => rw [hsplit, Polynomial.derivative_C_mul]
      have hPe : P.eval (x : ℂ) = P.leadingCoeff * Q.eval (x : ℂ) := by
        conv_lhs => rw [hsplit, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hPd, Polynomial.eval_mul, Polynomial.eval_C, hPe, mul_div_mul_left _ _ hlc_ne]
      exact prod_poly_deriv_div_eval P.roots (x : ℂ) hroots_x
    have him_sum : (P.derivative.eval (x : ℂ) / P.eval (x : ℂ)).im =
        (P.roots.map (fun z ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2))).sum := by
      rw [hdiv_eq]
      clear hdiv_eq hP'_div_im
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | @cons z m ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, Multiset.map_cons,
            Multiset.sum_cons, ih]
          congr 1
          rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
            Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
            Complex.ofReal_im, zero_sub, mul_neg, neg_mul, neg_neg, ← sq, ← sq]
    have hmul2 : (P.roots.map (fun z ↦ 2 * z.im / ((x - z.re) ^ 2 + z.im ^ 2))).sum =
        2 * (P.roots.map (fun z ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2))).sum := by
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | @cons z m ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih]
          ring
    rw [hmul2, ← him_sum, hP'_div_im]
    ring
  let G : ℝ → ℝ := fun x ↦ (P.roots.map (fun z ↦ 2 * Real.arctan ((x - z.re) / z.im))).sum
  let F : ℝ → ℝ := RatFunc.phaseFun r - G
  have hF_deriv : ∀ x : ℝ, HasDerivAt F 0 x := fun x ↦ by
    have hsum_deriv : ∀ m : Multiset ℂ, (∀ z ∈ m, z.im ≠ 0) →
        HasDerivAt (fun t : ℝ ↦ (m.map (fun z ↦ 2 * Real.arctan ((t - z.re) / z.im))).sum)
          (m.map (fun z ↦ 2 * z.im / ((x - z.re) ^ 2 + z.im ^ 2))).sum x := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp [hasDerivAt_const]
      | @cons z m ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have hzim : z.im ≠ 0 := hm z (Multiset.mem_cons_self z m)
          have hlin : HasDerivAt (fun t : ℝ ↦ (t - z.re) / z.im) (1 / z.im) x := by
            simpa using ((hasDerivAt_id x).sub_const z.re).div_const z.im
          have harc := (Real.hasDerivAt_arctan ((x - z.re) / z.im)).comp x hlin
          have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan ((t - z.re) / z.im))
              (2 * z.im / ((x - z.re) ^ 2 + z.im ^ 2)) x := by
            refine (harc.const_mul 2).congr_deriv ?_
            have hden : (x - z.re) ^ 2 + z.im ^ 2 ≠ 0 := by positivity
            field_simp [hzim, hden]
            ring
          exact h1.add (ih fun w hw ↦ hm w (Multiset.mem_cons_of_mem hw))
    have hg := hu.hasDerivAt_phaseFun x
    rw [← hg.deriv, hderiv_phase x] at hg
    have hsub := hg.sub (hsum_deriv P.roots hroots_im)
    rw [sub_self] at hsub
    exact hsub
  have hF_const : F 1 = F (-1) :=
    is_const_of_deriv_eq_zero (fun x ↦ (hF_deriv x).differentiableAt)
      (fun x ↦ (hF_deriv x).deriv) 1 (-1)
  have hdiff_eq : RatFunc.phaseFun r 1 - RatFunc.phaseFun r (-1) =
      (P.roots.map (fun z ↦
        2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im)))).sum := by
    have hFc : RatFunc.phaseFun r 1 - G 1 = RatFunc.phaseFun r (-1) - G (-1) := hF_const
    have hsplit_sum : G 1 - G (-1) =
        (P.roots.map (fun z ↦
          2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im)))).sum := by
      dsimp [G]
      clear hF_const hFc hF_deriv hderiv_phase hsplit hroots_im
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | @cons z m ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          linarith [ih]
    linarith
  have hterm_bd : ∀ z ∈ P.roots,
      |2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im))| ≤
        2 * Real.pi := fun z _ ↦ by
    have h1 := abs_lt.mpr
      ⟨Real.neg_pi_div_two_lt_arctan ((1 - z.re) / z.im),
        Real.arctan_lt_pi_div_two ((1 - z.re) / z.im)⟩
    have h2 := abs_lt.mpr
      ⟨Real.neg_pi_div_two_lt_arctan ((-1 - z.re) / z.im),
        Real.arctan_lt_pi_div_two ((-1 - z.re) / z.im)⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsub : |Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im)| ≤ Real.pi := by
      calc |Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im)|
          ≤ |Real.arctan ((1 - z.re) / z.im)| + |Real.arctan ((-1 - z.re) / z.im)| :=
            abs_sub _ _
        _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add h1.le h2.le
        _ = Real.pi := by ring
    linarith
  have hsum_bd : ∀ m : Multiset ℂ,
      (∀ z ∈ m, |2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im))| ≤
        2 * Real.pi) →
      |(m.map (fun z ↦
        2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im)))).sum| ≤
        2 * (m.card : ℝ) * Real.pi := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons z m ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
        have h1 := hm z (Multiset.mem_cons_self z m)
        have h2 := ih (fun w hw ↦ hm w (Multiset.mem_cons_of_mem hw))
        calc |2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im)) +
              (m.map (fun z ↦ 2 * (Real.arctan ((1 - z.re) / z.im) -
                Real.arctan ((-1 - z.re) / z.im)))).sum|
            ≤ |2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im))| +
                |(m.map (fun z ↦ 2 * (Real.arctan ((1 - z.re) / z.im) -
                  Real.arctan ((-1 - z.re) / z.im)))).sum| := abs_add_le _ _
          _ ≤ 2 * Real.pi + 2 * (m.card : ℝ) * Real.pi := add_le_add h1 h2
          _ = 2 * ((m.card : ℝ) + 1) * Real.pi := by ring
  have hcard : (P.roots.card : ℝ) ≤ n := by
    exact_mod_cast (Polynomial.card_roots' P).trans hP_deg
  calc |RatFunc.phaseFun r 1 - RatFunc.phaseFun r (-1)|
      = |(P.roots.map (fun z ↦
          2 * (Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im)))).sum| := by
        rw [hdiff_eq]
    _ ≤ 2 * (P.roots.card : ℝ) * Real.pi := hsum_bd P.roots hterm_bd
    _ ≤ 2 * (n : ℝ) * Real.pi := by
        nlinarith [Real.pi_pos]

/-- **Cutoff maximal error (L505)**: at `ω = (n + 1) * π`, every `r ∈ RatFunc.unitaryRatSet n`
attains error `2` somewhere on `[-1, 1]`, so `RatFunc.unitaryBestError n ((n + 1) * π) = 2`. -/
theorem unitaryBestError_cutoff_eq_two (n : ℕ) :
    RatFunc.unitaryBestError n ((n + 1 : ℝ) * Real.pi) = 2 := by
  refine le_antisymm ?_ ?_
  · have hu : (1 : RatFunc ℂ).IsImagUnitary := RatFunc.isImagUnitary_one
    exact (RatFunc.unitaryBestError_le_imagUniformError (RatFunc.one_mem_unitaryRatSet n)).trans
      (hu.imagUniformError_le_two _)
  · rw [RatFunc.unitaryBestError_def]
    refine le_csInf ⟨_, 1, RatFunc.one_mem_unitaryRatSet n, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hu := (RatFunc.mem_unitaryRatSet_iff.mp hr).2.2
    set ω : ℝ := (n + 1 : ℝ) * Real.pi
    set e : ℝ → ℝ := fun x ↦ RatFunc.phaseFun r x - ω * x
    have hcont : Continuous e :=
      hu.continuous_phaseFun.sub (continuous_const.mul continuous_id)
    have hdiff_bd := (abs_le.mp (phaseFun_diff_Icc_bound hr)).2
    have he_gap : e 1 + 2 * Real.pi ≤ e (-1) := by
      have h1 : e 1 - e (-1) = (RatFunc.phaseFun r 1 - RatFunc.phaseFun r (-1)) - 2 * ω := by
        dsimp [e]; ring
      have h2 : ω = (n + 1 : ℝ) * Real.pi := rfl
      linarith
    set m : ℤ := ⌈(e 1 - Real.pi) / (2 * Real.pi)⌉
    have hm_le : (e 1 - Real.pi) / (2 * Real.pi) ≤ m := Int.le_ceil _
    have hm_lt : (m : ℝ) - 1 < (e 1 - Real.pi) / (2 * Real.pi) := by
      have h := Int.ceil_lt_add_one ((e 1 - Real.pi) / (2 * Real.pi))
      linarith
    have hlo : e 1 ≤ (2 * (m : ℝ) + 1) * Real.pi := by
      have h := (div_le_iff₀ Real.two_pi_pos).mp hm_le
      linarith
    have hhi : (2 * (m : ℝ) + 1) * Real.pi ≤ e (-1) := by
      have h := (lt_div_iff₀ Real.two_pi_pos).mp hm_lt
      linarith
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
      hcont.continuousOn (⟨hlo, hhi⟩ : (2 * (m : ℝ) + 1) * Real.pi ∈ Set.Icc (e 1) (e (-1)))
    have hnorm :
        ‖r.eval (RingHom.id ℂ) (Complex.I * x₀) - Complex.exp (Complex.I * ω * x₀)‖ = 2 := by
      rw [← hu.exp_I_mul_phaseFun x₀,
        show Complex.I * (ω : ℂ) * (x₀ : ℂ) = Complex.I * ((ω * x₀ : ℝ) : ℂ) by push_cast; ring,
        RatFunc.norm_exp_I_mul_sub_exp_I_mul]
      change 2 * |Real.sin (e x₀ / 2)| = 2
      rw [hx₀_eq, show (2 * (m : ℝ) + 1) * Real.pi / 2 = (m : ℝ) * Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow,
        mul_one]
    rw [← hnorm]
    exact hu.norm_sub_exp_le_imagUniformError hx₀_mem

/-- **Approach to `2` as `ω → (n + 1) * π` (L505)**:
`unitaryBestError n ω → 2` as `ω → (n + 1) * π`. -/
theorem tendsto_unitaryBestError_cutoff (n : ℕ) :
    Filter.Tendsto (RatFunc.unitaryBestError n) (nhds ((n + 1 : ℝ) * Real.pi)) (nhds 2) := by
  simpa [unitaryBestError_cutoff_eq_two n] using
    (continuous_unitaryBestError n).tendsto ((n + 1 : ℝ) * Real.pi)

/-- **Existence of target-error frequency (Equation `(3.1)`)**: for any `n : ℕ` and
`ε ∈ (0, 2]`, there exists `ω ∈ (0, (n + 1) * π]` such that
`RatFunc.unitaryBestError n ω = ε`. -/
theorem exists_omega_of_unitaryBestError_eq (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ ω ∈ Set.Ioc (0 : ℝ) ((n + 1 : ℝ) * Real.pi), RatFunc.unitaryBestError n ω = ε := by
  have hmem : ε ∈ Set.Icc (RatFunc.unitaryBestError n 0)
      (RatFunc.unitaryBestError n ((n + 1 : ℝ) * Real.pi)) := by
    rw [RatFunc.unitaryBestError_zero, unitaryBestError_cutoff_eq_two]
    exact ⟨hε0.le, hε2⟩
  obtain ⟨ω, hω_mem, hω_eq⟩ := intermediate_value_Icc
    (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) * Real.pi)
    (continuous_unitaryBestError n).continuousOn hmem
  have hω_pos : 0 < ω := by
    rcases eq_or_lt_of_le hω_mem.1 with rfl | hpos
    · rw [RatFunc.unitaryBestError_zero] at hω_eq; linarith
    · exact hpos
  exact ⟨ω, ⟨hω_pos, hω_mem.2⟩, hω_eq⟩

/-! ### Asymptotic Estimate (`(3.4a)`–`(3.4b)`) -/

/-- Leading-order asymptotic error estimate for the unitary best approximant as `ω → 0`:
`2 * (n!)² * (ω / 2)^{2n + 1} / ((2n)! * (2n + 1)!)`. -/
noncomputable def asympErrorEstimate (n : ℕ) (ω : ℝ) : ℝ :=
  2 * (Nat.factorial n : ℝ) ^ 2 * (ω / 2) ^ (2 * n + 1) /
    ((Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ))

/-- Definitional unfolding of `asympErrorEstimate`. -/
theorem asympErrorEstimate_def (n : ℕ) (ω : ℝ) :
    asympErrorEstimate n ω =
      2 * (Nat.factorial n : ℝ) ^ 2 * (ω / 2) ^ (2 * n + 1) /
        ((Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ)) := by rfl

/-- Direct asymptotic frequency estimate `ω_a(n, ε)` (`(3.4a)`). -/
noncomputable def omegaAsymp (n : ℕ) (ε : ℝ) : ℝ :=
  2 * (ε * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ) /
    (2 * (Nat.factorial n : ℝ) ^ 2)) ^ ((1 : ℝ) / (2 * n + 1 : ℝ))

/-- Definitional unfolding of `omegaAsymp`. -/
theorem omegaAsymp_def (n : ℕ) (ε : ℝ) :
    omegaAsymp n ε =
      2 * (ε * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ) /
        (2 * (Nat.factorial n : ℝ) ^ 2)) ^ ((1 : ℝ) / (2 * n + 1 : ℝ)) := by rfl

/-- Overflow-safe logarithmic form of `ω_a(n, ε)` (`(3.4b)`). -/
noncomputable def omegaAsympOverflowSafe (n : ℕ) (ε : ℝ) : ℝ :=
  2 * Real.exp ((Real.log (ε * (2 * n + 1 : ℝ) / 2) +
    2 * ∑ j ∈ Finset.Icc 1 n, Real.log ((n + j : ℕ) : ℝ)) / (2 * n + 1 : ℝ))

/-- Definitional unfolding of `omegaAsympOverflowSafe`. -/
theorem omegaAsympOverflowSafe_def (n : ℕ) (ε : ℝ) :
    omegaAsympOverflowSafe n ε =
      2 * Real.exp ((Real.log (ε * (2 * n + 1 : ℝ) / 2) +
        2 * ∑ j ∈ Finset.Icc 1 n, Real.log ((n + j : ℕ) : ℝ)) / (2 * n + 1 : ℝ)) := by rfl

private lemma factorial_mul_prod_Icc (n : ℕ) :
    Nat.factorial n * ∏ j ∈ Finset.Icc 1 n, (n + j) = Nat.factorial (2 * n) := by
  have hIcc : ∀ m : ℕ, Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := fun m ↦ by
    ext k; simp; omega
  induction n with
  | zero => simp
  | succ n ih =>
      have hshift :
          (n + 1) * ∏ j ∈ Finset.Icc 1 (n + 1), (n + 1 + j) =
            (∏ j ∈ Finset.Icc 1 n, (n + j)) * ((2 * n + 1) * (2 * n + 2)) := by
        have h1 : ∏ j ∈ Finset.Icc 1 (n + 1), (n + 1 + j) =
            (∏ j ∈ Finset.Icc 1 n, (n + 1 + j)) * (2 * n + 2) := by
          rw [hIcc n, Finset.prod_insert (by simp)]
          have h22 : n + 1 + (n + 1) = 2 * n + 2 := by omega
          rw [h22, mul_comm]
        have h2 : (n + 1) * ∏ j ∈ Finset.Icc 1 n, (n + 1 + j) =
            (∏ j ∈ Finset.Icc 1 n, (n + j)) * (2 * n + 1) := by
          have hs : ∀ m : ℕ, (n + 1) * ∏ j ∈ Finset.Icc 1 m, (n + 1 + j) =
              (∏ j ∈ Finset.Icc 1 m, (n + j)) * (n + m + 1) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
                rw [hIcc m, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
                  show (n + 1) * ((n + 1 + (m + 1)) * ∏ x ∈ Finset.Icc 1 m, (n + 1 + x)) =
                    (n + 1 + (m + 1)) * ((n + 1) * ∏ x ∈ Finset.Icc 1 m, (n + 1 + x)) by ring,
                  ihm]
                ring
          simpa [two_mul, Nat.add_assoc] using hs n
        rw [h1, ← mul_assoc, h2]
        ring
      calc Nat.factorial (n + 1) * ∏ j ∈ Finset.Icc 1 (n + 1), (n + 1 + j)
          = Nat.factorial n * ((n + 1) * ∏ j ∈ Finset.Icc 1 (n + 1), (n + 1 + j)) := by
            rw [Nat.factorial_succ]; ring
        _ = (Nat.factorial n * ∏ j ∈ Finset.Icc 1 n, (n + j)) *
              ((2 * n + 1) * (2 * n + 2)) := by
            rw [hshift]; ring
        _ = Nat.factorial (2 * n) * ((2 * n + 1) * (2 * n + 2)) := by rw [ih]
        _ = Nat.factorial (2 * (n + 1)) := by
            rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
              Nat.factorial_succ]; ring

/-- **Equivalence `(3.4a)` = `(3.4b)`**: for all `n : ℕ` and `ε > 0`, `omegaAsymp n ε` equals
`omegaAsympOverflowSafe n ε`. -/
theorem omegaAsymp_eq_overflowSafe (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    omegaAsymp n ε = omegaAsympOverflowSafe n ε := by
  have hfac := factorial_mul_prod_Icc n
  have hfac_r : (Nat.factorial n : ℝ) * ∏ j ∈ Finset.Icc 1 n, ((n + j : ℕ) : ℝ) =
      (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast hfac
  have h2n1_fac : (Nat.factorial (2 * n + 1) : ℝ) =
      (2 * n + 1 : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * n)
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 n, ((n + j : ℕ) : ℝ) :=
    Finset.prod_pos fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp hj).1
      positivity
  have hfacn_pos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hbase_eq : ε * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ) /
        (2 * (Nat.factorial n : ℝ) ^ 2) =
      (ε * (2 * n + 1 : ℝ) / 2) * (∏ j ∈ Finset.Icc 1 n, ((n + j : ℕ) : ℝ)) ^ 2 := by
    rw [h2n1_fac, ← hfac_r]
    field_simp [hfacn_pos.ne']
  have hterm_pos : 0 < ε * (2 * n + 1 : ℝ) / 2 := by positivity
  have hbase_pos : 0 < (ε * (2 * n + 1 : ℝ) / 2) *
      (∏ j ∈ Finset.Icc 1 n, ((n + j : ℕ) : ℝ)) ^ 2 := by positivity
  rw [omegaAsymp_def, omegaAsympOverflowSafe_def, hbase_eq, Real.rpow_def_of_pos hbase_pos]
  congr 2
  rw [Real.log_mul hterm_pos.ne' (pow_ne_zero 2 hprod_pos.ne'), Real.log_pow, Nat.cast_ofNat,
    Real.log_prod fun j hj ↦ by have hj1 := (Finset.mem_Icc.mp hj).1; positivity]
  ring

/-- `asympErrorEstimate n` and `omegaAsymp n` are exact inverses for `ε ≥ 0`. -/
theorem asympErrorEstimate_omegaAsymp_eq (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    asympErrorEstimate n (omegaAsymp n ε) = ε := by
  have hfacn_pos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hfac2n_pos : (0 : ℝ) < Nat.factorial (2 * n) := by exact_mod_cast Nat.factorial_pos (2 * n)
  have hfac2n1_pos : (0 : ℝ) < Nat.factorial (2 * n + 1) := by
    exact_mod_cast Nat.factorial_pos (2 * n + 1)
  set B : ℝ := ε * (Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ) /
    (2 * (Nat.factorial n : ℝ) ^ 2)
  have hB_nn : 0 ≤ B := by positivity
  have hrpow : (B ^ ((1 : ℝ) / (2 * n + 1 : ℝ))) ^ (2 * n + 1) = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn]
    have hexp : ((1 : ℝ) / (2 * n + 1 : ℝ)) * ((2 * n + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      exact one_div_mul_cancel (by positivity)
    rw [hexp, Real.rpow_one]
  rw [asympErrorEstimate_def, omegaAsymp_def]
  change 2 * (Nat.factorial n : ℝ) ^ 2 *
      (2 * B ^ ((1 : ℝ) / (2 * n + 1 : ℝ)) / 2) ^ (2 * n + 1) /
      ((Nat.factorial (2 * n) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ)) = ε
  rw [mul_div_cancel_left₀ _ (by norm_num), hrpow]
  dsimp [B]
  field_simp [hfacn_pos.ne', hfac2n_pos.ne', hfac2n1_pos.ne']

/-- Positivity of `omegaAsymp n ε` and `omegaAsympOverflowSafe n ε` for `ε > 0`. -/
theorem omegaAsymp_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < omegaAsymp n ε ∧ 0 < omegaAsympOverflowSafe n ε := by
  rw [omegaAsymp_eq_overflowSafe n hε, omegaAsympOverflowSafe_def]
  exact ⟨mul_pos (by norm_num) (Real.exp_pos _), mul_pos (by norm_num) (Real.exp_pos _)⟩

/-! ### Experimental-Data Estimate (`(3.3)` and Table 1) and Cutoff Rule (`L817`) -/

/-- Coefficients `a_0, ..., a_{10}` of the degree-10 polynomial `p_a(t)` in Table 1. -/
noncomputable def coeffPa (j : Fin 11) : ℝ :=
  match j with
  | 0 => 7.7325733748629055e-1
  | 1 => -5.777408873924058e-1
  | 2 => -6.860343132683391e-2
  | 3 => -1.4498935965331126e-2
  | 4 => -2.0017032381431967e-3
  | 5 => -1.792107115710027e-4
  | 6 => -1.0467338695044732e-5
  | 7 => -3.9545380249348945e-7
  | 8 => -9.304919862544986e-9
  | 9 => -1.2386694533170104e-10
  | 10 => -7.121569685837123e-13

/-- Coefficients `b_0, ..., b_{11}` of the degree-11 polynomial `p_b(t)` in Table 1. -/
noncomputable def coeffPb (j : Fin 12) : ℝ :=
  match j with
  | 0 => -9.296235152950844e-1
  | 1 => -2.4713673601660884e-2
  | 2 => -8.54706119111975e-3
  | 3 => -2.0382018252632794e-3
  | 4 => -3.2440829161667404e-4
  | 5 => -3.459972041530702e-5
  | 6 => -2.4972665972026706e-6
  | 7 => -1.2203258361585594e-7
  | 8 => -3.971747584379515e-9
  | 9 => -8.237224551239086e-11
  | 10 => -9.84139635152686e-13
  | 11 => -5.152327054589812e-15

/-- Fitted polynomial `p_a(t) = ∑_{j=0}^{10} a_j t^j` from `(3.3b)` and Table 1. -/
noncomputable def polyPa (t : ℝ) : ℝ :=
  ∑ j : Fin 11, coeffPa j * t ^ (j : ℕ)

/-- Fitted polynomial `p_b(t) = ∑_{j=0}^{11} b_j t^j` from `(3.3b)` and Table 1. -/
noncomputable def polyPb (t : ℝ) : ℝ :=
  ∑ j : Fin 12, coeffPb j * t ^ (j : ℕ)

/-- Extrapolated linear variant of `p_a(t)` for `ε < 10⁻¹⁴` from the bottom of Table 1. -/
noncomputable def polyPaExtrap (t : ℝ) : ℝ :=
  1.2653161350741573e0 + (-3.4960298585304206e-1) * t

/-- Extrapolated linear variant of `p_b(t)` for `ε < 10⁻¹⁴` from the bottom of Table 1. -/
noncomputable def polyPbExtrap (t : ℝ) : ℝ :=
  -8.76285182160704e-1 + 2.8332004893961966e-4 * t

/-- Experimental-data a priori frequency estimate `ω_e(n, ε)` (`(3.3)`), switching to the linear
extrapolants `polyPaExtrap` / `polyPbExtrap` when `ε < 10⁻¹⁴`. -/
noncomputable def omegaEmpirical (n : ℕ) (ε : ℝ) : ℝ :=
  let t := Real.log ε
  let pa := if ε < (1e-14 : ℝ) then polyPaExtrap t else polyPa t
  let pb := if ε < (1e-14 : ℝ) then polyPbExtrap t else polyPb t
  (n + 1 : ℝ) * Real.pi * Real.exp (-pa * (n : ℝ) ^ pb)

/-- Definitional unfolding of `omegaEmpirical`. -/
theorem omegaEmpirical_def (n : ℕ) (ε : ℝ) :
    omegaEmpirical n ε =
      (n + 1 : ℝ) * Real.pi *
        Real.exp (-(if ε < (1e-14 : ℝ) then polyPaExtrap (Real.log ε) else polyPa (Real.log ε)) *
          (n : ℝ) ^ (if ε < (1e-14 : ℝ) then polyPbExtrap (Real.log ε) else
            polyPb (Real.log ε))) := by rfl

/-- Positivity of the empirical frequency estimate `ω_e(n, ε)` for all `n : ℕ` and `ε : ℝ`. -/
theorem omegaEmpirical_pos (n : ℕ) (ε : ℝ) : 0 < omegaEmpirical n ε := by
  rw [omegaEmpirical_def]
  exact mul_pos (mul_pos (by positivity) Real.pi_pos) (Real.exp_pos _)

/-- Combined suggested a priori frequency estimate (Section 5, L817): uses `omegaAsympOverflowSafe`
for `ε < 10 ^ (-2 * (n - 4) / 3)` and `omegaEmpirical` otherwise. -/
noncomputable def omegaSuggested (n : ℕ) (ε : ℝ) : ℝ :=
  if ε < (10 : ℝ) ^ (-(2 * ((n : ℝ) - 4) / 3)) then
    omegaAsympOverflowSafe n ε
  else
    omegaEmpirical n ε

/-- Definitional unfolding of `omegaSuggested`. -/
theorem omegaSuggested_def (n : ℕ) (ε : ℝ) :
    omegaSuggested n ε =
      if ε < (10 : ℝ) ^ (-(2 * ((n : ℝ) - 4) / 3)) then
        omegaAsympOverflowSafe n ε
      else
        omegaEmpirical n ε := by rfl

/-- Positivity of `omegaSuggested n ε` for `0 < ε`. -/
theorem omegaSuggested_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < omegaSuggested n ε := by
  rw [omegaSuggested_def]
  split_ifs
  · exact (omegaAsymp_pos n hε).2
  · exact omegaEmpirical_pos n ε

end Papers.arxiv_2504_10062

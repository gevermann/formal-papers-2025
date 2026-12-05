module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.TrigonometricPolynomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_15672.MittagLefflerIntegrals
public import Papers.arxiv_2507_15672.TrigonometricHermitePade

/-!
# Trigonometric Hermite–Jacobi Definitions, `G_{k,γ}`, and Laplace Integral

Foundational definitions and first identities for Section 2.3 (Definition 9,
family `\mathbf{G}_{k,\gamma}`, and Remark 6 trigonometric numerator) and the
repaired Laplace integral formula (Theorem 4, line 722) of Starovoitov, Kruglikov, and
Osnach (`arXiv:2507.15672`), proved under standard Lean axioms.

Includes sharp repairs and counterexamples for two source slips:
* Line 709: $G_\gamma(x; \lambda)$ is $\mathrm{Re}\,E_\gamma(\lambda e^{ix})$, not
  $\mathrm{Re}\,E_\gamma(e^{i\lambda x})$ (`not_trigMittagLefflerVal_eq_eval_exp_lam_mul_I`).
* Line 722: the Laplace integral representation of $\widehat{Q}^t_m(x; \mathbf{G}_{k,\gamma})$
  holds for $\cos x > 0$ (`trigMLDenPoly_eq_laplace_integral`) and diverges for $\cos x \le 0$
  when $n + m + \gamma \ge 1$ (`not_integrableOn_trigML_laplace_of_cos_nonpos`,
  `not_t8_laplace_integral_at_pi`).

## Main declarations

* `trigHermiteJacobiRatio`, `IsTrigHermiteJacobiApprox`,
  `isTrigHermiteJacobiApprox_of_realTrigPoly`: Definition 9 and real
  `Real.TrigPoly` constructor.
* `trigMittagLefflerSeries`, `trigMittagLefflerVal`, `systemGSeries`, `systemG`: family
  `G_{k,\gamma}` (Section 2.3), convergence, and line 709 counterexample.
* `trigMLDenPoly`, `trigMLNumPoly`, `trigMLDenPoly_eval_eq`, `trigMLNumPoly_eval_eq`,
  `trigML_ratio_eq_re_div`: explicit real trigonometric approximants (Eq. (31),
  Remark 6 trig part).
* `trigMLDenPoly_eq_laplace_integral`, `not_integrableOn_trigML_laplace_of_cos_nonpos`,
  `not_t8_laplace_integral_at_pi`: repaired Laplace integral formula and counterexample at `π`.
-/

public section

open Filter MeasureTheory Polynomial PowerSeries Set
open scoped BigOperators ComplexConjugate LaurentPolynomial Matrix Polynomial

namespace Papers.arxiv_2507_15672

/-! ### Section 1: Definition 9 -/

section Def10

/-- Trigonometric Hermite–Jacobi rational fraction
`\widehat{\pi}^t_j(x) = P_j(e^{ix}) / Q(e^{ix})` (Definition 9). -/
noncomputable def trigHermiteJacobiRatio {k : ℕ} (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹])
    (j : Fin k) (x : ℝ) : ℂ := evalTrig (P j) x / evalTrig Q x

theorem trigHermiteJacobiRatio_def {k : ℕ} (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹])
    (j : Fin k) (x : ℝ) :
    trigHermiteJacobiRatio P Q j x = evalTrig (P j) x / evalTrig Q x := by rfl

/-- Trigonometric Hermite–Jacobi approximations (Definition 9, Eq. (27)):
`Q ≠ 0`, degree bounds `TrigDegLE Q m` and `TrigDegLE (P j) n_j`, `evalTrig Q x ≠ 0` on `ℝ`,
each fraction `P_j(e^{ix}) / Q(e^{ix})` admits a convergent trigonometric series on `ℝ`, and each
remainder `fn j x - P_j(e^{ix}) / Q(e^{ix})` expands as a convergent trigonometric series starting
at frequency `n + m + 1`. -/
def IsTrigHermiteJacobiApprox {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]) : Prop :=
  Q ≠ 0 ∧ TrigDegLE Q (PowerSeries.multiIndexOrder mVec) ∧
    (∀ j : Fin k, TrigDegLE (P j) (PowerSeries.hermiteNumDeg n mVec j)) ∧
    (∀ x : ℝ, evalTrig Q x ≠ 0) ∧
    (∀ j : Fin k, ∃ cPi : ℤ → ℂ, ∀ x : ℝ,
      HasSum (fun l : ℤ ↦ cPi l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
        (evalTrig (P j) x / evalTrig Q x)) ∧
    ∀ j : Fin k, ∃ aR bR : ℕ → ℂ, ∀ x : ℝ,
      HasSum (fun l : ℕ ↦
        aR l * (Real.cos (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x) : ℂ) +
        bR l * (Real.sin (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x) : ℂ))
        ((fn j x : ℂ) - evalTrig (P j) x / evalTrig Q x)

theorem isTrigHermiteJacobiApprox_def {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]) :
    IsTrigHermiteJacobiApprox fn n mVec P Q =
      (Q ≠ 0 ∧ TrigDegLE Q (PowerSeries.multiIndexOrder mVec) ∧
        (∀ j : Fin k, TrigDegLE (P j) (PowerSeries.hermiteNumDeg n mVec j)) ∧
        (∀ x : ℝ, evalTrig Q x ≠ 0) ∧
        (∀ j : Fin k, ∃ cPi : ℤ → ℂ, ∀ x : ℝ,
          HasSum (fun l : ℤ ↦ cPi l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
            (evalTrig (P j) x / evalTrig Q x)) ∧
        ∀ j : Fin k, ∃ aR bR : ℕ → ℂ, ∀ x : ℝ,
          HasSum (fun l : ℕ ↦
            aR l *
              (Real.cos (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x) : ℂ) +
            bR l *
              (Real.sin (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x) : ℂ))
            ((fn j x : ℂ) - evalTrig (P j) x / evalTrig Q x)) := by rfl

@[simp] theorem isTrigHermiteJacobiApprox_iff {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ)
    (mVec : Fin k → ℕ) (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]) :
    IsTrigHermiteJacobiApprox fn n mVec P Q ↔
      Q ≠ 0 ∧ TrigDegLE Q (PowerSeries.multiIndexOrder mVec) ∧
        (∀ j : Fin k, TrigDegLE (P j) (PowerSeries.hermiteNumDeg n mVec j)) ∧
        (∀ x : ℝ, evalTrig Q x ≠ 0) ∧
        (∀ j : Fin k, ∃ cPi : ℤ → ℂ, ∀ x : ℝ,
          HasSum (fun l : ℤ ↦ cPi l * Complex.exp ((l : ℂ) * (x : ℂ) * Complex.I))
            (evalTrig (P j) x / evalTrig Q x)) ∧
        ∀ j : Fin k, ∃ aR bR : ℕ → ℂ, ∀ x : ℝ,
          HasSum (fun l : ℕ ↦
            aR l *
              (Real.cos (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x) : ℂ) +
            bR l *
              (Real.sin (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x) : ℂ))
            ((fn j x : ℂ) - evalTrig (P j) x / evalTrig Q x) := by rfl

/-- Real `Real.TrigPoly` constructor for `IsTrigHermiteJacobiApprox`. -/
theorem isTrigHermiteJacobiApprox_of_realTrigPoly {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ)
    (mVec : Fin k → ℕ)
    (Pℝ : ∀ j : Fin k, Real.TrigPoly (PowerSeries.hermiteNumDeg n mVec j))
    (Qℝ : Real.TrigPoly (PowerSeries.multiIndexOrder mVec))
    (hQ : ∀ x : ℝ, Qℝ.eval x ≠ 0)
    (hPi : ∀ j : Fin k, ∃ s : TrigSeries,
      s.ConvergesTo (fun x ↦ (Pℝ j).eval x / Qℝ.eval x) ∧
        Summable (fun l : ℕ ↦ |s.a l| + |s.b l|))
    (hRem : ∀ j : Fin k, ∃ aR bR : ℕ → ℝ, ∀ x : ℝ,
      HasSum (fun l : ℕ ↦
        aR l * Real.cos (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x) +
        bR l * Real.sin (((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℝ) * x))
        (fn j x - (Pℝ j).eval x / Qℝ.eval x)) :
    IsTrigHermiteJacobiApprox fn n mVec
      (fun j ↦ ofRealTrigPoly (Pℝ j)) (ofRealTrigPoly Qℝ) := by
  rw [isTrigHermiteJacobiApprox_iff]
  refine ⟨fun h0 ↦ hQ 0 ?_, trigDegLE_ofRealTrigPoly Qℝ,
    fun j ↦ trigDegLE_ofRealTrigPoly (Pℝ j), fun x ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hev := congrArg (fun r : ℂ[T;T⁻¹] ↦ evalTrig r 0) h0
    rw [evalTrig_ofRealTrigPoly, evalTrig_zero] at hev
    exact Complex.ofReal_eq_zero.mp hev
  · rw [evalTrig_ofRealTrigPoly]; exact Complex.ofReal_ne_zero.mpr (hQ x)
  · rcases hPi j with ⟨s, hconv, habs⟩
    refine ⟨s.fourierCoeff, fun x ↦ ?_⟩
    simpa [evalTrig_ofRealTrigPoly, Complex.ofReal_div] using
      hasSum_fourierCoeff_exp_of_convergesTo s hconv habs x
  · rcases hRem j with ⟨aR, bR, hs⟩
    refine ⟨fun l ↦ (aR l : ℂ), fun l ↦ (bR l : ℂ), fun x ↦ ?_⟩
    simpa [Complex.ofRealCLM_apply, evalTrig_ofRealTrigPoly, Complex.ofReal_div] using
      Complex.ofRealCLM.hasSum (hs x)

end Def10

/-! ### Section 2: Family `G_{k,γ}` (Section 2.3) -/

section FamilyG

/-- Pure cosine trigonometric Mittag–Leffler series
`G_γ(x; λ) = ∑_{l=0}^∞ (λ^l / (γ)_l) cos(l x)`. -/
noncomputable def trigMittagLefflerSeries (γ lam : ℝ) : TrigSeries where
  a0 := 2
  a l := lam ^ l / (ascPochhammer ℝ l).eval γ
  b _ := 0

theorem trigMittagLefflerSeries_def (γ lam : ℝ) :
    trigMittagLefflerSeries γ lam =
      ⟨2, fun l ↦ lam ^ l / (ascPochhammer ℝ l).eval γ, fun _ ↦ 0⟩ := by rfl

@[simp] theorem trigMittagLefflerSeries_a0 (γ lam : ℝ) :
    (trigMittagLefflerSeries γ lam).a0 = 2 := by rfl

@[simp] theorem trigMittagLefflerSeries_a (γ lam : ℝ) (l : ℕ) :
    (trigMittagLefflerSeries γ lam).a l = lam ^ l / (ascPochhammer ℝ l).eval γ := by rfl

@[simp] theorem trigMittagLefflerSeries_b (γ lam : ℝ) (l : ℕ) :
    (trigMittagLefflerSeries γ lam).b l = 0 := by rfl

/-- The `l`-th term of `trigMittagLefflerSeries γ lam` at `x` equals
`(λ^l / (γ)_l) cos(l x)`. -/
theorem trigMittagLefflerSeries_term (γ lam x : ℝ) (l : ℕ) :
    (trigMittagLefflerSeries γ lam).term x l =
      (lam ^ l / (ascPochhammer ℝ l).eval γ) * Real.cos ((l : ℝ) * x) := by
  rw [TrigSeries.term_def]
  split_ifs with hl
  · subst hl; simp
  · simp

/-- Complex Fourier coefficient of `trigMittagLefflerSeries γ lam`. -/
theorem trigMittagLefflerSeries_fourierCoeff (γ lam : ℝ) (l : ℤ) :
    (trigMittagLefflerSeries γ lam).fourierCoeff l =
      if l = 0 then 1 else (mittagLefflerSeries γ lam).coeff l.natAbs / 2 := by
  rcases Int.lt_trichotomy l 0 with hl | rfl | hl
  · have hm : 0 < l.natAbs := Int.natAbs_pos.mpr hl.ne
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hl.ne)]
    conv_lhs => rw [show l = -(l.natAbs : ℤ) by omega, TrigSeries.fourierCoeff_neg_ofNat_pos _ hm]
    simp [coeff_mittagLefflerSeries, ascPochhammer_eval_ofReal]
  · simp
  · have hm : 0 < l.toNat := by omega
    have hna : l.natAbs = l.toNat := by omega
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hl.ne'), hna]
    conv_lhs => rw [show l = (l.toNat : ℤ) by omega, TrigSeries.fourierCoeff_ofNat_pos _ hm]
    simp [coeff_mittagLefflerSeries, ascPochhammer_eval_ofReal]

/-- Pointwise sum `G_γ(x; λ) = Re(E_γ(λ e^{ix}))`. -/
noncomputable def trigMittagLefflerVal (γ lam x : ℝ) : ℝ :=
  ((mittagLefflerSeries γ lam).evalSeries (Complex.exp ((x : ℂ) * Complex.I))).re

theorem trigMittagLefflerVal_eq_re (γ lam x : ℝ) :
    trigMittagLefflerVal γ lam x =
      ((mittagLefflerSeries γ lam).evalSeries (Complex.exp ((x : ℂ) * Complex.I))).re := by rfl

/-- Absolute summability of `trigMittagLefflerSeries γ lam` for `NonNegIntFree γ`. -/
theorem trigMittagLefflerSeries_abs_summable {γ : ℝ} (hγ : NonNegIntFree γ) (lam : ℝ) :
    Summable (fun l : ℕ ↦
      |(trigMittagLefflerSeries γ lam).a l| + |(trigMittagLefflerSeries γ lam).b l|) := by
  have hs := Complex.reCLM.summable (summable_mittagLefflerSeries hγ lam 1)
  have hs' : Summable fun l : ℕ ↦ lam ^ l / (ascPochhammer ℝ l).eval γ := hs.congr fun l ↦ by
    simp [Complex.reCLM_apply, coeff_mittagLefflerSeries, ← ascPochhammer_eval_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_div]
  simpa using hs'.abs

/-- Pointwise convergence of `trigMittagLefflerSeries γ lam` to `trigMittagLefflerVal γ lam`. -/
theorem trigMittagLefflerSeries_convergesTo {γ : ℝ} (hγ : NonNegIntFree γ) (lam : ℝ) :
    (trigMittagLefflerSeries γ lam).ConvergesTo (trigMittagLefflerVal γ lam) := by
  rw [TrigSeries.convergesTo_iff]; intro x
  have hhas : HasSum
      (fun l : ℕ ↦ (mittagLefflerSeries γ lam).coeff l *
        (Complex.exp ((x : ℂ) * Complex.I)) ^ l)
      ((mittagLefflerSeries γ lam).evalSeries (Complex.exp ((x : ℂ) * Complex.I))) := by
    rw [PowerSeries.evalSeries_def]; exact (summable_mittagLefflerSeries hγ lam _).hasSum
  refine (Complex.reCLM.hasSum hhas).congr_fun fun l ↦ ?_
  rw [trigMittagLefflerSeries_term, Complex.reCLM_apply, ← Complex.exp_nat_mul,
    coeff_mittagLefflerSeries, ← ascPochhammer_eval_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_div,
    show (l : ℂ) * ((x : ℂ) * Complex.I) = (((l : ℝ) * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Counterexample documenting the source typo on line 709 (`E_γ(e^{i λ x})` vs
`E_γ(λ e^{ix})`): at `γ = 1, λ = 2, x = 0`, `G_1(0; 2) = e^2 ≠ e = Re(E_1(e^{i·2·0}))`. -/
theorem not_trigMittagLefflerVal_eq_eval_exp_lam_mul_I :
    trigMittagLefflerVal 1 2 0 ≠
      ((mittagLefflerSeries 1 1).evalSeries
        (Complex.exp ((2 : ℂ) * (0 : ℂ) * Complex.I))).re := by
  have hL : trigMittagLefflerVal 1 2 0 = Real.exp 2 := by
    rw [trigMittagLefflerVal_eq_re, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mittagLefflerSeries_evalSeries, Complex.ofReal_ofNat, mul_one]
    have h2 : SpecialFunctions.confluentHypergeometric (1 : ℂ) (1 : ℂ) (2 : ℂ) =
        (mittagLefflerSeries 1 1).evalSeries 2 := by
      simp [mittagLefflerSeries_evalSeries]
    rw [show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one, h2, mittagLefflerSeries_eq_exp_of_one,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hR : ((mittagLefflerSeries 1 1).evalSeries
      (Complex.exp ((2 : ℂ) * (0 : ℂ) * Complex.I))).re = Real.exp 1 := by
    rw [mul_zero, zero_mul, Complex.exp_zero, mittagLefflerSeries_eq_exp_of_one,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hL, hR]; exact (Real.exp_lt_exp.mpr (by norm_num)).ne'

/-- Universal negation of the line 709 typo `G_γ(x; λ) = Re(E_γ(e^{i λ x}))`. -/
theorem not_forall_trigMittagLefflerVal_eq_eval_exp_lam_mul_I :
    ¬ ∀ (γ : ℝ), NonNegIntFree γ → ∀ (lam x : ℝ),
      trigMittagLefflerVal γ lam x =
        ((mittagLefflerSeries γ 1).evalSeries
          (Complex.exp ((lam : ℂ) * (x : ℂ) * Complex.I))).re := fun h ↦
  not_trigMittagLefflerVal_eq_eval_exp_lam_mul_I
    (h 1 (nonNegIntFree_of_pos zero_lt_one) 2 0)

/-- The trigonometric Mittag–Leffler series system `G_{k,γ} = {G_γ(x; λ_j)}_{j=1}^k`. -/
noncomputable def systemGSeries (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) : Fin k → TrigSeries :=
  fun j ↦ trigMittagLefflerSeries γ (lam j)

theorem systemGSeries_def (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) :
    systemGSeries γ lam = fun j ↦ trigMittagLefflerSeries γ (lam j) := by rfl

@[simp] theorem systemGSeries_apply (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) (j : Fin k) :
    systemGSeries γ lam j = trigMittagLefflerSeries γ (lam j) := by rfl

/-- Pointwise function system `G_{k,γ}(x) = {G_γ(x; λ_j)}_{j=1}^k`. -/
noncomputable def systemG (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) : Fin k → ℝ → ℝ :=
  fun j ↦ trigMittagLefflerVal γ (lam j)

theorem systemG_def (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) :
    systemG γ lam = fun j ↦ trigMittagLefflerVal γ (lam j) := by rfl

@[simp] theorem systemG_apply (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) (j : Fin k) :
    systemG γ lam j = trigMittagLefflerVal γ (lam j) := by rfl

theorem systemGSeries_abs_summable {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ} (lam : Fin k → ℝ)
    (j : Fin k) :
    Summable (fun l : ℕ ↦
      |(systemGSeries γ lam j).a l| + |(systemGSeries γ lam j).b l|) :=
  trigMittagLefflerSeries_abs_summable hγ (lam j)

theorem systemGSeries_convergesTo {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ} (lam : Fin k → ℝ)
    (j : Fin k) :
    (systemGSeries γ lam j).ConvergesTo (systemG γ lam j) :=
  trigMittagLefflerSeries_convergesTo hγ (lam j)

end FamilyG

/-! ### Section 3: Circle-Product Approximants, Remark 6, and Laplace Integral -/

section TrigMLApproxAndLaplace

/-- Explicit pure-cosine real trigonometric denominator
`\widehat{Q}^t_m(x; G_{k,γ}) = |Q_m(e^{ix}; E_{k,γ})|^2`. -/
noncomputable def trigMLDenPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) : Real.TrigPoly (PowerSeries.multiIndexOrder mVec) :=
  Real.TrigPoly.ofCosine
    (Real.circleProdCosCoeff (aptekarevDenPolyReal γ n lam mVec)
      (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.multiIndexOrder mVec)
      (PowerSeries.multiIndexOrder mVec))

theorem trigMLDenPoly_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    trigMLDenPoly γ n lam mVec = Real.TrigPoly.ofCosine
      (Real.circleProdCosCoeff (aptekarevDenPolyReal γ n lam mVec)
        (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.multiIndexOrder mVec)
        (PowerSeries.multiIndexOrder mVec)) := by rfl

/-- Explicit pure-cosine real trigonometric numerator
`\widehat{P}^t_j(x; G_{k,γ}) = Re(P^j_{n_j}(e^{ix}; E_{k,γ}) \overline{Q_m(e^{ix}; E_{k,γ})})`
(Remark 6, Eq. (31)). -/
noncomputable def trigMLNumPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) : Real.TrigPoly (PowerSeries.hermiteNumDeg n mVec j) :=
  Real.TrigPoly.ofCosine
    (Real.circleProdCosCoeff (aptekarevNumPolyReal γ n lam mVec j)
      (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.hermiteNumDeg n mVec j)
      (PowerSeries.multiIndexOrder mVec))

theorem trigMLNumPoly_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (j : Fin k) :
    trigMLNumPoly γ n lam mVec j = Real.TrigPoly.ofCosine
      (Real.circleProdCosCoeff (aptekarevNumPolyReal γ n lam mVec j)
        (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.hermiteNumDeg n mVec j)
        (PowerSeries.multiIndexOrder mVec)) := by rfl

/-- Circle product identity (Theorem 4):
`trigMLDenPoly.eval x = Re(Q_m(e^{ix}) * conj(Q_m(e^{ix})))`. -/
theorem trigMLDenPoly_eval_eq (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (x : ℝ) :
    (trigMLDenPoly γ n lam mVec).eval x =
      ((aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ
          ((aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)))).re := by
  rw [trigMLDenPoly_def, Real.eval_ofCosine_circleProdCosCoeff _ _
    (natDegree_aptekarevDenPolyReal_le γ n lam mVec)
    (natDegree_aptekarevDenPolyReal_le γ n lam mVec) le_rfl x, aptekarevDenPoly_def]

/-- Norm-squared form `trigMLDenPoly.eval x = ‖Q_m(e^{ix})‖ ^ 2`. -/
theorem trigMLDenPoly_eval_eq_norm_sq (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (x : ℝ) :
    (trigMLDenPoly γ n lam mVec).eval x =
      ‖(aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I))‖ ^ 2 := by
  rw [trigMLDenPoly_eval_eq, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Complex identity `(trigMLDenPoly.eval x : ℂ) = Q_m(e^{ix}) * conj(Q_m(e^{ix}))`. -/
theorem trigMLDenPoly_eval_complex_eq (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (x : ℝ) :
    ((trigMLDenPoly γ n lam mVec).eval x : ℂ) =
      (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ
          ((aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I))) := by
  rw [trigMLDenPoly_def, aptekarevDenPoly_def]
  exact (Real.eval_mul_conj_self_exp (aptekarevDenPolyReal γ n lam mVec)
    (natDegree_aptekarevDenPolyReal_le γ n lam mVec) x).symm

theorem trigMLDenPoly_eval_pos_of_ne_zero {γ : ℝ} {n : ℕ} {k : ℕ} {lam : Fin k → ℝ}
    {mVec : Fin k → ℕ} {x : ℝ}
    (hQ : (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)) ≠ 0) :
    0 < (trigMLDenPoly γ n lam mVec).eval x := by
  rw [trigMLDenPoly_eval_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hQ)

/-- Trigonometric part of Remark 6 (line 1011) and Eq. (31): for `∀ i, mVec i ≤ n`,
`trigMLNumPoly.eval x = Re(P^j_{n_j}(e^{ix}) * conj(Q_m(e^{ix})))`. -/
theorem trigMLNumPoly_eval_eq {γ : ℝ} {n : ℕ} {k : ℕ} {lam : Fin k → ℝ} {mVec : Fin k → ℕ}
    (hn : ∀ i : Fin k, mVec i ≤ n) (j : Fin k) (x : ℝ) :
    (trigMLNumPoly γ n lam mVec j).eval x =
      ((aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ
          ((aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)))).re := by
  rw [trigMLNumPoly_def, Real.eval_ofCosine_circleProdCosCoeff _ _
    (natDegree_aptekarevNumPolyReal_le γ n lam mVec j)
    (natDegree_aptekarevDenPolyReal_le γ n lam mVec)
    (PowerSeries.multiIndexOrder_le_hermiteNumDeg hn j) x,
    aptekarevNumPoly_def, aptekarevDenPoly_def]

/-- Exact rational equality (Eqs. (29), (31)):
`trigMLNumPoly.eval x / trigMLDenPoly.eval x = Re(P^j_{n_j}(e^{ix}) / Q_m(e^{ix}))`. -/
theorem trigML_ratio_eq_re_div {γ : ℝ} {n : ℕ} {k : ℕ} {lam : Fin k → ℝ} {mVec : Fin k → ℕ}
    (hn : ∀ i : Fin k, mVec i ≤ n) (j : Fin k) (x : ℝ) :
    (trigMLNumPoly γ n lam mVec j).eval x / (trigMLDenPoly γ n lam mVec).eval x =
      ((aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) /
        (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I))).re := by
  rw [trigMLNumPoly_eval_eq hn j x, trigMLDenPoly_eval_eq, ← Real.re_div_eq_re_mul_conj_div]

/-- **Sharp repair of Theorem 4 (line 722)**: for `0 < (n : ℝ) + γ` and `0 < Real.cos x`,
the Laplace integral representation of `trigMLDenPoly` holds. -/
theorem trigMLDenPoly_eq_laplace_integral {γ : ℝ} {n : ℕ} (hnγ : 0 < (n : ℝ) + γ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {x : ℝ} (hx : 0 < Real.cos x) :
    (trigMLDenPoly γ n lam mVec).eval x =
      (1 / (Real.Gamma ((n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ)) ^ 2) *
        ‖∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ)))‖ ^ 2 := by
  set m := PowerSeries.multiIndexOrder mVec
  set z : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  have hz_re : 0 < z.re := by simpa [z, Complex.exp_ofReal_mul_I_re] using hx
  have hz_eq : (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) = z := by
    rw [show z = Complex.exp ((x : ℂ) * Complex.I) from rfl, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hQ := aptekarevDenPoly_eq_laplace_integral hnγ lam mVec hz_re
  have hcpow_norm : ‖z ^ ((n : ℂ) + (m : ℂ) + (γ : ℂ))‖ = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.norm_exp,
      show (n : ℂ) + (m : ℂ) + (γ : ℂ) = (((n : ℝ) + (m : ℝ) + γ : ℝ) : ℂ) by
        push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
      Complex.norm_exp_ofReal_mul_I, Real.log_one, zero_mul, mul_zero, sub_zero, Real.exp_zero]
  have hgam : Complex.Gamma ((n : ℂ) + (m : ℂ) + (γ : ℂ)) =
      (Real.Gamma ((n : ℝ) + (m : ℝ) + γ) : ℂ) := by
    rw [show (n : ℂ) + (m : ℂ) + (γ : ℂ) = (((n : ℝ) + (m : ℝ) + γ : ℝ) : ℂ) by
      push_cast; ring, Complex.Gamma_ofReal]
  have hI_congr : (∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
      Complex.exp (-(z * (t : ℂ)))) =
      ∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hz_eq, mul_comm z (t : ℂ), neg_mul]
  rw [trigMLDenPoly_eval_eq_norm_sq, hQ, hI_congr, norm_mul, norm_div, hcpow_norm, hgam,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs, one_div]

/-- Counterexample to the unrestricted Laplace integral in line 722: when `Real.cos x ≤ 0` and
`1 ≤ (n : ℝ) + m + γ`, the integrand is not `IntegrableOn` `Set.Ioi 0`. -/
theorem not_integrableOn_trigML_laplace_of_cos_nonpos {γ : ℝ} {n : ℕ} {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {x : ℝ} (hx : Real.cos x ≤ 0)
    (ha : 1 ≤ (n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ) :
    ¬ IntegrableOn (fun t : ℝ ↦ ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) * ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ))))
      (Set.Ioi (0 : ℝ)) := by
  intro hint
  set m := PowerSeries.multiIndexOrder mVec
  set P := lamPoly lam mVec
  let B : ℝ := ∑ s ∈ Finset.range m, |P.coeff s|
  let T : ℝ := max 1 (2 * B + 1)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT_ge_one : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge_one
  have hP_ge : ∀ t : ℝ, T ≤ t → (1 / 2 : ℝ) * t ^ m ≤ P.eval t := by
    intro t ht
    have ht1 : 1 ≤ t := hT_ge_one.trans ht
    have hP_sum : P.eval t = t ^ m + ∑ s ∈ Finset.range m, P.coeff s * t ^ s := by
      have hsum := Polynomial.as_sum_range_C_mul_X_pow' P
        ((natDegree_lamPoly lam mVec).trans_lt (Nat.lt_succ_self m))
      conv_lhs => rw [hsum, Polynomial.eval_finsetSum, Finset.sum_range_succ]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        show P.coeff m = 1 from coeff_lamPoly_top lam mVec, one_mul]
      ring
    rw [hP_sum]
    by_cases hm0 : m = 0
    · rw [hm0]; simp; linarith
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have htail : |∑ s ∈ Finset.range m, P.coeff s * t ^ s| ≤ B * t ^ (m - 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        dsimp [B]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hsl : s ≤ m - 1 := by have := Finset.mem_range.mp hs; omega
        rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans ht1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hsl) (abs_nonneg _)
      have hBt : B * t ^ (m - 1) ≤ (1 / 2 : ℝ) * t ^ m := by
        have h2B : B ≤ (1 / 2 : ℝ) * t := by
          have : 2 * B + 1 ≤ t := (le_max_right _ _).trans ht; linarith
        conv_rhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
        exact (mul_le_mul_of_nonneg_right h2B
          (pow_nonneg (zero_le_one.trans ht1) (m - 1))).trans_eq (by ring)
      linarith [(abs_le.mp (htail.trans hBt)).1]
  have hsub_int : IntegrableOn (fun t : ℝ ↦ ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) * ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ))))
      (Set.Ici T) :=
    hint.mono_set (fun _ ht ↦ hT_pos.trans_le ht)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ici T) := by
    refine hsub_int.norm.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : T ≤ t)
    have ht1 : 1 ≤ t := hT_ge_one.trans ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hw : (1 / 2 : ℝ) ≤ aptekarevWeight γ n lam mVec t := by
      rw [aptekarevWeight_def]
      have hrpow_nn : 0 ≤ t ^ ((n : ℝ) + γ - 1) := Real.rpow_nonneg ht0.le _
      have h1 : (1 / 2 : ℝ) * t ^ ((n : ℝ) + (m : ℝ) + γ - 1) ≤
          t ^ ((n : ℝ) + γ - 1) * P.eval t := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hP_ge t ht) hrpow_nn)
        rw [← Real.rpow_natCast t m, ← mul_assoc, mul_comm (t ^ ((n : ℝ) + γ - 1)), mul_assoc,
          ← Real.rpow_add ht0]
        congr 2; ring
      have hge1 : 1 ≤ t ^ ((n : ℝ) + (m : ℝ) + γ - 1) := Real.one_le_rpow ht1 (by linarith)
      linarith
    have hexp : 1 ≤ ‖Complex.exp
        (-(t : ℂ) * ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ)))‖ := by
      rw [Complex.norm_exp,
        show (-(t : ℂ) * ((Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ))).re =
          -(t * Real.cos x) by
          simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring]
      exact Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le hx))
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by positivity) hw)]
    exact (le_mul_of_one_le_right (by positivity) hexp).trans' hw
  have hfin : volume (Set.Ici T) < ⊤ :=
    ((integrableOn_const_iff (C := (1 / 2 : ℝ))).mp hconst_int).resolve_left (by simp)
  rw [Real.volume_Ici] at hfin
  exact lt_irrefl (⊤ : ENNReal) hfin

/-- Explicit refutation of Theorem 4's unrestricted Laplace integral (line 722) at `x = π` for
all sufficiently large `n`: the RHS Bochner integral vanishes while `0 < trigMLDenPoly.eval π`. -/
theorem not_t8_laplace_integral_at_pi (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (trigMLDenPoly γ n lam mVec).eval Real.pi ≠
        (1 / (Real.Gamma ((n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ)) ^ 2) *
          ‖∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) *
              ((Real.cos Real.pi : ℂ) + Complex.I * (Real.sin Real.pi : ℂ)))‖ ^ 2 := by
  obtain ⟨n₁, hn₁⟩ := exists_aptekarevDenPoly_ne_zero_closedBall γ lam mVec
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 - γ)
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have hQpi : (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((Real.pi : ℂ) * Complex.I)) ≠
      0 :=
    hn₁ n ((le_max_left _ _).trans hn) _ (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I])
  have hpos : 0 < (trigMLDenPoly γ n lam mVec).eval Real.pi :=
    trigMLDenPoly_eval_pos_of_ne_zero hQpi
  have ha : 1 ≤ (n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ := by
    have h1 : 1 - γ < (n : ℝ) := hn₂.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
    linarith [Nat.cast_nonneg (α := ℝ) (PowerSeries.multiIndexOrder mVec)]
  have hint0 : (∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) *
        ((Real.cos Real.pi : ℂ) + Complex.I * (Real.sin Real.pi : ℂ)))) = 0 :=
    MeasureTheory.integral_undef
      (not_integrableOn_trigML_laplace_of_cos_nonpos lam mVec (by rw [Real.cos_pi]; norm_num) ha)
  rw [hint0, norm_zero, zero_pow two_ne_zero, mul_zero]
  exact hpos.ne'

end TrigMLApproxAndLaplace

end Papers.arxiv_2507_15672

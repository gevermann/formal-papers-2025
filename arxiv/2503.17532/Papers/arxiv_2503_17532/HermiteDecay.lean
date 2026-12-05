module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modeling of
   stochastic processes in $L_p(T)$ using orthogonal polynomials", arXiv:2503.17532,
   https://arxiv.org/abs/2503.17532, DOI: https://doi.org/10.13189/ujam.2014.020304. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17532.ProcessExpansion
public import Papers.arxiv_2503_17532.SubPhiLpError

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Hermite Basis and Integration-by-Parts $L_p(0, T)$ Error Bound

Constructs the orthonormal Hermite function basis $\hat{H}_k$ for the probabilists' Hermite
polynomials, establishes the sharp integration-by-parts coefficient decay bound and the
repaired $L_p(0, T)$ modeling-error theorem from Section 1.1 of Oleksandr Mokliachuk,
*"Modeling of stochastic processes in $L_p(T)$ using orthogonal polynomials"*
(`arXiv:2503.17532v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17532.mokliachukHermiteFn`,
  `Papers.arxiv_2503_17532.mokliachukHermiteFnLp`,
  `Papers.arxiv_2503_17532.mokliachukHermiteHilbertBasis`,
  `Papers.arxiv_2503_17532.hermiteCoeff`,
  `Papers.arxiv_2503_17532.tsum_hermiteCoeff_sq`: orthonormal Hermite functions for the
  probabilists' Hermite polynomials, their $L^2(\mathbb{R})$ Hilbert basis, and Parseval identity.
* `Papers.arxiv_2503_17532.hermiteOperator`, `Papers.arxiv_2503_17532.hermiteRemainder`,
  `Papers.arxiv_2503_17532.hermiteOperator_mokliachukHermiteFn`,
  `Papers.arxiv_2503_17532.abs_integral_mul_mokliachukHermiteFn_sq_le`: differential operator
  $Z_f(t, \lambda)$ and sharp integration-by-parts decay bound without requiring boundedness of
  $\lambda f(t, \lambda)$ or $L^1(\mathbb{R})$ integrability of $Z_f(t, \cdot)$.
* `Papers.arxiv_2503_17532.hermite_modelingError_of_bound`,
  `Papers.arxiv_2503_17532.hermite_modelingError_lp_bound`: bridge helper and repaired Theorem 3
  $L_p(0, T)$ modeling-error inequality.

## Source correspondence

From `main.tex` (`arXiv:2503.17532v1`), Section 1.1: eq.
`\label{hermite_func}` (line 176) and Theorem 3 (`\label{hermdec}`, lines 186–201).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_17532

/-! ### Orthonormal Hermite Functions and Hilbert Basis -/

section HermiteBasis

/-- Normalized Hermite function for the probabilists' Hermite polynomials:
$\hat{H}_k(x) = H_k(x) e^{-x^2/4} / \sqrt{k!\sqrt{2\pi}}$. -/
@[expose] def mokliachukHermiteFn (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 4)) /
    Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi))

/-- Definitional unfolding of `mokliachukHermiteFn`. -/
theorem mokliachukHermiteFn_def (k : ℕ) (x : ℝ) :
    mokliachukHermiteFn k x =
      Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 4)) /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) :=
  rfl

/-- Each `mokliachukHermiteFn k` is continuous on $\mathbb{R}$. -/
theorem continuous_mokliachukHermiteFn (k : ℕ) : Continuous (mokliachukHermiteFn k) :=
  ((Polynomial.hermite k).continuous_aeval.mul
    (Real.continuous_exp.comp (((continuous_pow 2).div_const 4).neg))).div_const _

/-- Pointwise relation between `mokliachukHermiteFn` and `TauCeti.hermiteFunction`:
$\hat{H}_k(x) = 2^{-1/4} \psi_k(x/\sqrt{2})$. -/
theorem mokliachukHermiteFn_eq_hermiteFunction (k : ℕ) (x : ℝ) :
    mokliachukHermiteFn k x =
      (Real.sqrt (Real.sqrt 2))⁻¹ * TauCeti.hermiteFunction k (x / Real.sqrt 2) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have harg : x / Real.sqrt 2 * Real.sqrt 2 = x := div_mul_cancel₀ x h2.ne'
  have hsq : (x / Real.sqrt 2) ^ 2 / 2 = x ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt two_pos.le]; ring
  have hden1 : Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) =
      Real.sqrt (k.factorial : ℝ) *
        (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt Real.pi)) := by
    rw [Real.sqrt_mul two_pos.le Real.pi, Real.sqrt_mul hfac.le, Real.sqrt_mul h2.le]
  have hden2 : Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt (k.factorial : ℝ) * Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_mul hfac.le _
  have hne2 : Real.sqrt (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hnepi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  have hnefac : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac).ne'
  rw [mokliachukHermiteFn_def, TauCeti.hermiteFunction_def, harg, hsq, hden1, hden2]
  field_simp

/-- Each `mokliachukHermiteFn k` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_two_mokliachukHermiteFn (k : ℕ) : MemLp (mokliachukHermiteFn k) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_mokliachukHermiteFn k).aestronglyMeasurable]
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0
    (TauCeti.hermiteℝ k ^ 2) (w := 1) one_ne_zero
  have heq : (fun x : ℝ ↦ mokliachukHermiteFn k x ^ 2) = fun x : ℝ ↦
      ((TauCeti.hermiteℝ k ^ 2).eval x *
          Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
    ext x
    have hexp : Real.exp (-(x ^ 2 / 4)) ^ 2 =
        Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
      rw [pow_two, ← Real.exp_add]; congr 1; push_cast; ring
    rw [mokliachukHermiteFn_def, div_pow, mul_pow, hexp, eval_pow, TauCeti.eval_hermiteℝ]
  rw [heq]
  exact h.div_const _

/-- Pointwise $L^2(\mathbb{R})$ orthonormality of `mokliachukHermiteFn`. -/
theorem integral_mokliachukHermiteFn_mul (m n : ℕ) :
    ∫ x : ℝ, mokliachukHermiteFn m x * mokliachukHermiteFn n x = if m = n then 1 else 0 := by
  have hpt : (fun x : ℝ ↦ mokliachukHermiteFn m x * mokliachukHermiteFn n x) = fun x : ℝ ↦
      (Polynomial.aeval x (Polynomial.hermite m) * Polynomial.aeval x (Polynomial.hermite n) *
          Real.exp (-(x ^ 2 / 2))) /
        (Real.sqrt ((m.factorial : ℝ) * Real.sqrt (2 * Real.pi)) *
          Real.sqrt ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi))) := by
    ext x
    have hexp : Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4)) =
        Real.exp (-(x ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
    rw [mokliachukHermiteFn_def, mokliachukHermiteFn_def, ← hexp]; ring
  rw [hpt, integral_div, TauCeti.integral_hermite_mul_hermite_mul_gaussian m n]
  by_cases hmn : m = n
  · subst hmn
    have hc : (0 : ℝ) < (m.factorial : ℝ) * Real.sqrt (2 * Real.pi) := by positivity
    rw [ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt hc.le, div_self hc.ne']
  · rw [ite_eq_right hmn, ite_eq_right hmn, zero_div]

/-- `mokliachukHermiteFn k` packaged as an element of `Lp ℝ 2 volume`. -/
def mokliachukHermiteFnLp (k : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_two_mokliachukHermiteFn k).toLp (mokliachukHermiteFn k)

/-- Almost-everywhere representative of `mokliachukHermiteFnLp k`. -/
theorem coeFn_mokliachukHermiteFnLp (k : ℕ) :
    ⇑(mokliachukHermiteFnLp k) =ᵐ[volume] mokliachukHermiteFn k :=
  MemLp.coeFn_toLp _

/-- Orthonormal inner-product relation for `mokliachukHermiteFnLp`. -/
theorem inner_mokliachukHermiteFnLp (m n : ℕ) :
    inner ℝ (mokliachukHermiteFnLp m) (mokliachukHermiteFnLp n) = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x : ℝ ↦ inner ℝ (mokliachukHermiteFnLp m x) (mokliachukHermiteFnLp n x))
      =ᵐ[volume] fun x : ℝ ↦ mokliachukHermiteFn m x * mokliachukHermiteFn n x := by
    filter_upwards [coeFn_mokliachukHermiteFnLp m, coeFn_mokliachukHermiteFnLp n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, integral_mokliachukHermiteFn_mul m n]

/-- Unit $L^2(\mathbb{R})$ norm of `mokliachukHermiteFnLp k`. -/
@[simp]
theorem norm_mokliachukHermiteFnLp (k : ℕ) : ‖mokliachukHermiteFnLp k‖ = 1 := by
  have hsq : ‖mokliachukHermiteFnLp k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_mokliachukHermiteFnLp k k, ite_eq_left rfl]
  nlinarith [norm_nonneg (mokliachukHermiteFnLp k)]

private theorem exp_moment_mokliachuk :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))) := by
  refine ⟨1, one_pos, ?_⟩
  have h := TauCeti.integrable_exp_mul_abs_gaussianPDFReal 1
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h ⊢
  have hcon : (fun x : ℝ ↦
      (ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))).toReal • Real.exp (1 * |x|)) =
      fun x : ℝ ↦ Real.sqrt (2 * Real.pi) *
        ((ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal • Real.exp (1 * |x|)) := by
    ext x
    rw [smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x),
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [hcon]
  exact h.const_mul _

private theorem memLp_hermiteℝ_mokliachuk (n : ℕ) :
    MemLp (fun x : ℝ ↦ (algebraMap ℝ ℝ)
        ((TauCeti.hermiteℝ n).eval x /
          Real.sqrt ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi)))) 2
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)))) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_mokliachuk TauCeti.hermiteℝ
    (fun n ↦ (n.factorial : ℝ) * Real.sqrt (2 * Real.pi)) n

/-- The normalized Hermite functions `mokliachukHermiteFnLp` as a `HilbertBasis` of
$L^2(\mathbb{R})$. -/
def mokliachukHermiteHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ)
    (fun n x ↦ (TauCeti.hermiteℝ n).eval x)
    (fun x ↦ Real.exp (-(x ^ 2 / 2)))
    (fun n ↦ (n.factorial : ℝ) * Real.sqrt (2 * Real.pi))
    (ae_of_all _ fun _ ↦ Real.exp_pos _) (by fun_prop) (fun n ↦ by positivity)
    (fun m n ↦ by
      simpa only [TauCeti.eval_hermiteℝ] using
        TauCeti.integral_hermite_mul_hermite_mul_gaussian m n)
    memLp_hermiteℝ_mokliachuk
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ) TauCeti.hermiteℝ
      (fun x ↦ Real.exp (-(x ^ 2 / 2)))
      (fun n ↦ (n.factorial : ℝ) * Real.sqrt (2 * Real.pi))
      TauCeti.degree_hermiteℝ (fun n ↦ by positivity) exp_moment_mokliachuk
      memLp_hermiteℝ_mokliachuk)

/-- Identification of the `k`-th vector of `mokliachukHermiteHilbertBasis` with
`mokliachukHermiteFnLp`. -/
@[simp]
theorem coe_mokliachukHermiteHilbertBasis :
    ⇑mokliachukHermiteHilbertBasis = mokliachukHermiteFnLp := by
  funext k
  rw [mokliachukHermiteHilbertBasis]
  refine Lp.ext ((TauCeti.coeFn_hilbertBasisOfOrthogonalSystem _ _ _ _ _ _ _ _ _ k).trans ?_)
  filter_upwards [coeFn_mokliachukHermiteFnLp k] with x hx
  have hsplit : -(x ^ 2 / 2) = -(x ^ 2 / 4) + -(x ^ 2 / 4) := by ring
  have hsqrt : Real.sqrt (Real.exp (-(x ^ 2 / 2))) = Real.exp (-(x ^ 2 / 4)) := by
    rw [hsplit, Real.exp_add]; exact Real.sqrt_mul_self (Real.exp_pos _).le
  rw [hx, mokliachukHermiteFn_def, TauCeti.eval_hermiteℝ, hsqrt]
  rfl

/-- Hermite expansion coefficient
$a_k(t) = \int_{-\infty}^\infty f(t, \lambda) \hat{H}_k(\lambda) \, d\lambda$. -/
@[expose] def hermiteCoeff (f : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, f t x * mokliachukHermiteFn k x

/-- Definitional unfolding of `hermiteCoeff`. -/
theorem hermiteCoeff_def (f : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    hermiteCoeff f k t = ∫ x : ℝ, f t x * mokliachukHermiteFn k x :=
  rfl

/-- Agreement between `hermiteCoeff` and `basisCoeff` for `mokliachukHermiteHilbertBasis`. -/
theorem hermiteCoeff_eq_basisCoeff (f : ℝ → ℝ → ℝ) (hf : ∀ t, MemLp (f t) 2 volume)
    (k : ℕ) (t : ℝ) :
    hermiteCoeff f k t =
      basisCoeff mokliachukHermiteHilbertBasis (fun s ↦ (hf s).toLp (f s)) k t := by
  rw [hermiteCoeff_def, basisCoeff_def, coe_mokliachukHermiteHilbertBasis]
  refine integral_congr_ae ?_
  filter_upwards [(hf t).coeFn_toLp, coeFn_mokliachukHermiteFnLp k] with x hfx hkx
  rw [hfx, hkx]

/-- `hermiteCoeff f k t` equals the $L^2(\mathbb{R})$ inner product against
`mokliachukHermiteFnLp k`. -/
theorem hermiteCoeff_eq_inner {f : ℝ → ℝ → ℝ} {t : ℝ} (ht : MemLp (f t) 2 volume) (k : ℕ) :
    hermiteCoeff f k t = inner ℝ (mokliachukHermiteFnLp k) (ht.toLp (f t)) := by
  rw [hermiteCoeff_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mokliachukHermiteFnLp k, ht.coeFn_toLp] with x hkx hfx
  rw [hkx, hfx, RCLike.inner_apply, conj_trivial]

/-- Parseval identity for `hermiteCoeff` when $f(t, \cdot) \in L^2(\mathbb{R})$. -/
theorem tsum_hermiteCoeff_sq {f : ℝ → ℝ → ℝ} {t : ℝ} (ht : MemLp (f t) 2 volume) :
    ∑' k : ℕ, hermiteCoeff f k t ^ 2 = ∫ x : ℝ, f t x ^ 2 := by
  have hsum := mokliachukHermiteHilbertBasis.tsum_norm_sq_inner (ht.toLp (f t))
  have hlhs : (∑' k : ℕ, ‖inner ℝ (mokliachukHermiteHilbertBasis k) (ht.toLp (f t))‖ ^ 2) =
      ∑' k : ℕ, hermiteCoeff f k t ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    rw [coe_mokliachukHermiteHilbertBasis, ← hermiteCoeff_eq_inner ht k, Real.norm_eq_abs, sq_abs]
  have hrhs : ‖ht.toLp (f t)‖ ^ 2 = ∫ x : ℝ, f t x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht.coeFn_toLp] with x hfx
    rw [hfx, RCLike.inner_apply, conj_trivial, pow_two]
  rw [hlhs, hrhs] at hsum
  exact hsum

end HermiteBasis

/-! ### Integration-by-Parts Coefficient Decay and Repaired $L_p(0, T)$ Bound -/

section IntegrationByPartsDecay

/-- Second-order differential operator appearing in the Hermite integration-by-parts bound:
$h''(x) - x h'(x) + \frac{x^2 - 2}{4} h(x)$. -/
@[expose] def hermiteOperator (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv h) x - x * deriv h x + ((x ^ 2 - 2) / 4) * h x

/-- Definitional unfolding of `hermiteOperator`. -/
theorem hermiteOperator_def (h : ℝ → ℝ) (x : ℝ) :
    hermiteOperator h x = deriv (deriv h) x - x * deriv h x + ((x ^ 2 - 2) / 4) * h x :=
  rfl

/-- Kernel remainder function $Z_f(t, \lambda) = |\mathrm{hermiteOperator}(f(t, \cdot))(\lambda)|$.
-/
@[expose] def hermiteRemainder (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  |hermiteOperator (f t) x|

/-- Definitional unfolding of `hermiteRemainder`. -/
theorem hermiteRemainder_def (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    hermiteRemainder f t x = |hermiteOperator (f t) x| :=
  rfl

/-- Nonnegativity of `hermiteRemainder`. -/
theorem hermiteRemainder_nonneg (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    0 ≤ hermiteRemainder f t x :=
  abs_nonneg _

/-- Scalar homogeneity of `hermiteOperator` on twice-differentiable functions. -/
theorem hermiteOperator_const_mul {h : ℝ → ℝ} (hd1 : Differentiable ℝ h)
    (hd2 : Differentiable ℝ (deriv h)) (c x : ℝ) :
    hermiteOperator (fun y ↦ c * h y) x = c * hermiteOperator h x := by
  have hd1' : deriv (fun y ↦ c * h y) = fun y ↦ c * deriv h y :=
    funext fun y ↦ deriv_const_mul c (hd1 y)
  have hd2' : deriv (deriv (fun y ↦ c * h y)) x = c * deriv (deriv h) x := by
    rw [hd1']; exact deriv_const_mul c (hd2 x)
  rw [hermiteOperator_def, hermiteOperator_def, hd2', hd1']
  dsimp only; ring

/-- Additivity of `hermiteOperator` on twice-differentiable functions. -/
theorem hermiteOperator_add {h₁ h₂ : ℝ → ℝ} (hd1₁ : Differentiable ℝ h₁)
    (hd1₂ : Differentiable ℝ h₂) (hd2₁ : Differentiable ℝ (deriv h₁))
    (hd2₂ : Differentiable ℝ (deriv h₂)) (x : ℝ) :
    hermiteOperator (fun y ↦ h₁ y + h₂ y) x = hermiteOperator h₁ x + hermiteOperator h₂ x := by
  have hd1' : deriv (fun y ↦ h₁ y + h₂ y) = fun y ↦ deriv h₁ y + deriv h₂ y :=
    funext fun y ↦ deriv_add (hd1₁ y) (hd1₂ y)
  have hd2' : deriv (deriv (fun y ↦ h₁ y + h₂ y)) x =
      deriv (deriv h₁) x + deriv (deriv h₂) x := by
    rw [hd1']; exact deriv_add (hd2₁ x) (hd2₂ x)
  rw [hermiteOperator_def, hermiteOperator_def, hermiteOperator_def, hd2', hd1']
  dsimp only; ring

private lemma hasDerivAt_exp_neg_div_four (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 4)))
      (-(x / 2) * Real.exp (-(x ^ 2 / 4))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 4)) (-(x / 2)) x :=
    (((hasDerivAt_pow 2 x).div_const 4).neg).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_exp_neg_div_two (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x :=
    (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_hermiteEnvelope {h : ℝ → ℝ} (hd1 : Differentiable ℝ h) (x : ℝ) :
    HasDerivAt (fun y ↦ h y * Real.exp (-(y ^ 2 / 4)))
      ((deriv h x - (x / 2) * h x) * Real.exp (-(x ^ 2 / 4))) x :=
  ((hd1 x).hasDerivAt.mul (hasDerivAt_exp_neg_div_four x)).congr_deriv (by ring)

private lemma hasDerivAt_hermiteEnvelope_deriv {h : ℝ → ℝ} (hd1 : Differentiable ℝ h)
    (hd2 : Differentiable ℝ (deriv h)) (x : ℝ) :
    HasDerivAt (fun y ↦ (deriv h y - (y / 2) * h y) * Real.exp (-(y ^ 2 / 4)))
      (hermiteOperator h x * Real.exp (-(x ^ 2 / 4))) x := by
  have hsub : HasDerivAt (fun y ↦ deriv h y - (y / 2) * h y)
      (deriv (deriv h) x - ((1 / 2) * h x + (x / 2) * deriv h x)) x :=
    (hd2 x).hasDerivAt.sub
      ((((hasDerivAt_id x).div_const 2).mul (hd1 x).hasDerivAt).congr_deriv
        (by simp only [id_eq]))
  exact (hsub.mul (hasDerivAt_exp_neg_div_four x)).congr_deriv (by rw [hermiteOperator_def]; ring)

private lemma aeval_derivative_hermite_eq (k : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k)) =
      x * Polynomial.aeval x (Polynomial.hermite k) -
        Polynomial.aeval x (Polynomial.hermite (k + 1)) := by
  have h : Polynomial.derivative (Polynomial.hermite k) =
      Polynomial.X * Polynomial.hermite k - Polynomial.hermite (k + 1) := by
    rw [Polynomial.hermite_succ k]; ring
  rw [h, map_sub, map_mul, Polynomial.aeval_X]

/-- Exact action of `hermiteOperator` on `mokliachukHermiteFn`:
$\mathrm{hermiteOperator}(\hat{H}_k) = \sqrt{(k+1)(k+2)}\,\hat{H}_{k+2}$. -/
theorem hermiteOperator_mokliachukHermiteFn (k : ℕ) (x : ℝ) :
    hermiteOperator (mokliachukHermiteFn k) x =
      Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) * mokliachukHermiteFn (k + 2) x := by
  set c : ℝ := Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi))
  let u : ℝ → ℝ := fun y ↦ Polynomial.aeval y (Polynomial.hermite k) * Real.exp (-(y ^ 2 / 4))
  have hu_deriv : ∀ y, HasDerivAt u
      (((y / 2) * Polynomial.aeval y (Polynomial.hermite k) -
        Polynomial.aeval y (Polynomial.hermite (k + 1))) * Real.exp (-(y ^ 2 / 4))) y :=
    fun y ↦ (((Polynomial.hermite k).hasDerivAt_aeval y).mul
      (hasDerivAt_exp_neg_div_four y)).congr_deriv (by rw [aeval_derivative_hermite_eq]; ring)
  have hu_diff : Differentiable ℝ u := fun y ↦ (hu_deriv y).differentiableAt
  have hdu_eq : deriv u = fun y ↦ ((y / 2) * Polynomial.aeval y (Polynomial.hermite k) -
      Polynomial.aeval y (Polynomial.hermite (k + 1))) * Real.exp (-(y ^ 2 / 4)) :=
    funext fun y ↦ (hu_deriv y).deriv
  have hdu_diff : Differentiable ℝ (deriv u) := by
    rw [hdu_eq]
    exact fun y ↦ (((((hasDerivAt_id y).div_const 2).mul
      ((Polynomial.hermite k).hasDerivAt_aeval y)).sub
      ((Polynomial.hermite (k + 1)).hasDerivAt_aeval y)).mul
      (hasDerivAt_exp_neg_div_four y)).differentiableAt
  let g₁ : ℝ → ℝ := fun y ↦ -Polynomial.aeval y (Polynomial.hermite (k + 1)) *
    Real.exp (-(y ^ 2 / 2))
  have hg₁_deriv : ∀ y, HasDerivAt g₁
      (Polynomial.aeval y (Polynomial.hermite (k + 2)) * Real.exp (-(y ^ 2 / 2))) y := fun y ↦
    ((((Polynomial.hermite (k + 1)).hasDerivAt_aeval y).neg).mul
      (hasDerivAt_exp_neg_div_two y)).congr_deriv (by
        dsimp; rw [aeval_derivative_hermite_eq]; ring)
  have hg_env : (fun y ↦ (deriv u y - (y / 2) * u y) * Real.exp (-(y ^ 2 / 4))) = g₁ := by
    ext y; rw [hdu_eq]
    have hexp : Real.exp (-(y ^ 2 / 4)) * Real.exp (-(y ^ 2 / 4)) =
        Real.exp (-(y ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [u, g₁]
    calc ((y / 2 * Polynomial.aeval y (Polynomial.hermite k) -
            Polynomial.aeval y (Polynomial.hermite (k + 1))) * Real.exp (-(y ^ 2 / 4)) -
          y / 2 * (Polynomial.aeval y (Polynomial.hermite k) * Real.exp (-(y ^ 2 / 4)))) *
          Real.exp (-(y ^ 2 / 4))
        = -Polynomial.aeval y (Polynomial.hermite (k + 1)) *
            (Real.exp (-(y ^ 2 / 4)) * Real.exp (-(y ^ 2 / 4))) := by ring
      _ = -Polynomial.aeval y (Polynomial.hermite (k + 1)) * Real.exp (-(y ^ 2 / 2)) := by
          rw [hexp]
  have hop_u : hermiteOperator u x * Real.exp (-(x ^ 2 / 4)) =
      Polynomial.aeval x (Polynomial.hermite (k + 2)) * Real.exp (-(x ^ 2 / 2)) :=
    (hg_env ▸ hasDerivAt_hermiteEnvelope_deriv hu_diff hdu_diff x).unique (hg₁_deriv x)
  have hop_u' : hermiteOperator u x =
      Polynomial.aeval x (Polynomial.hermite (k + 2)) * Real.exp (-(x ^ 2 / 4)) := by
    have hdiv : Real.exp (-(x ^ 2 / 2)) =
        Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hdiv, ← mul_assoc] at hop_u
    exact mul_right_cancel₀ (Real.exp_pos _).ne' hop_u
  have hfac2 : (((k + 2).factorial : ℝ) * Real.sqrt (2 * Real.pi)) =
      (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) := by
    rw [show k + 2 = (k + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hsqrt_fac : Real.sqrt (((k + 2).factorial : ℝ) * Real.sqrt (2 * Real.pi)) =
      Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) * c := by
    rw [hfac2, Real.sqrt_mul (by positivity)]
  rw [show mokliachukHermiteFn k = fun y ↦ c⁻¹ * u y from by ext y; rw [mokliachukHermiteFn_def,
    div_eq_inv_mul], hermiteOperator_const_mul hu_diff hdu_diff, hop_u', mokliachukHermiteFn_def,
    hsqrt_fac]
  have hsne : Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma integrable_eval_mul_exp_quarter (q : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ q.eval x * Real.exp (-(x ^ 2 / 4))) volume := by
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 q (w := 2) (by norm_num)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  push_cast; ring_nf

private lemma memLp_two_eval_mul_exp_quarter (q : Polynomial ℝ) :
    MemLp (fun x : ℝ ↦ q.eval x * Real.exp (-(x ^ 2 / 4))) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 (q ^ 2) (w := 1) one_ne_zero
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  have hexp : Real.exp (-(x ^ 2 / 4)) ^ 2 =
      Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
    rw [pow_two, ← Real.exp_add]; congr 1; push_cast; ring
  simp only [eval_pow, mul_pow, hexp]

private lemma tendsto_eval_mul_exp_quarter (q : Polynomial ℝ) :
    Tendsto (fun x : ℝ ↦ q.eval x * Real.exp (-(x ^ 2 / 4))) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ q.eval x * Real.exp (-(x ^ 2 / 4))) atBot (𝓝 0) := by
  let q' : Polynomial ℝ := Polynomial.derivative q - Polynomial.C (1 / 2) * Polynomial.X * q
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ q.eval y * Real.exp (-(y ^ 2 / 4)))
      (q'.eval x * Real.exp (-(x ^ 2 / 4))) x := fun x ↦
    ((q.hasDerivAt x).mul (hasDerivAt_exp_neg_div_four x)).congr_deriv
      (by simp only [q', eval_sub, eval_mul, eval_C, eval_X]; ring)
  have hf := integrable_eval_mul_exp_quarter q
  have hf' := integrable_eval_mul_exp_quarter q'
  exact ⟨tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ ↦ hderiv x)
      hf'.integrableOn hf.integrableOn,
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ ↦ hderiv x)
      hf'.integrableOn hf.integrableOn⟩

private lemma aeval_eq_eval_map (q : ℤ[X]) (x : ℝ) :
    Polynomial.aeval x q = (q.map (Int.castRingHom ℝ)).eval x := by
  simp [aeval_def, eval_map]

private lemma integrable_aeval_mul_exp_quarter (q : ℤ[X]) :
    Integrable (fun x : ℝ ↦ Polynomial.aeval x q * Real.exp (-(x ^ 2 / 4))) volume := by
  simpa only [← aeval_eq_eval_map] using integrable_eval_mul_exp_quarter (q.map (Int.castRingHom ℝ))

private lemma memLp_two_aeval_mul_exp_quarter (q : ℤ[X]) :
    MemLp (fun x : ℝ ↦ Polynomial.aeval x q * Real.exp (-(x ^ 2 / 4))) 2 volume := by
  simpa only [← aeval_eq_eval_map] using memLp_two_eval_mul_exp_quarter (q.map (Int.castRingHom ℝ))

private lemma tendsto_aeval_mul_exp_quarter (q : ℤ[X]) :
    Tendsto (fun x : ℝ ↦ Polynomial.aeval x q * Real.exp (-(x ^ 2 / 4))) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ Polynomial.aeval x q * Real.exp (-(x ^ 2 / 4))) atBot (𝓝 0) := by
  simpa only [← aeval_eq_eval_map] using tendsto_eval_mul_exp_quarter (q.map (Int.castRingHom ℝ))

private lemma integrable_and_tendsto_of_bound_exp_quarter {u : ℝ → ℝ}
    (hu_cont : Continuous u) {C : ℝ}
    (hu_bd : ∀ x : ℝ, |u x| ≤ C * Real.exp (-(x ^ 2 / 4))) (q : ℤ[X]) :
    Integrable (fun x : ℝ ↦ u x * Polynomial.aeval x q) volume ∧
      Tendsto (fun x : ℝ ↦ u x * Polynomial.aeval x q) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ u x * Polynomial.aeval x q) atBot (𝓝 0) := by
  have hbd_q : ∀ x, ‖u x * Polynomial.aeval x q‖ ≤
      C * ‖Polynomial.aeval x q * Real.exp (-(x ^ 2 / 4))‖ := fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |u x| * |Polynomial.aeval x q|
        ≤ C * Real.exp (-(x ^ 2 / 4)) * |Polynomial.aeval x q| :=
          mul_le_mul_of_nonneg_right (hu_bd x) (abs_nonneg _)
      _ = C * |Polynomial.aeval x q * Real.exp (-(x ^ 2 / 4))| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring
  obtain ⟨htop, hbot⟩ := tendsto_aeval_mul_exp_quarter q
  exact ⟨(integrable_aeval_mul_exp_quarter q).norm.const_mul C |>.mono'
      (hu_cont.mul q.continuous_aeval).aestronglyMeasurable (ae_of_all _ hbd_q),
    squeeze_zero_norm hbd_q (by simpa using htop.norm.const_mul C),
    squeeze_zero_norm hbd_q (by simpa using hbot.norm.const_mul C)⟩

private lemma measurable_deriv_of_differentiable {u : ℝ → ℝ} (hu : Differentiable ℝ u) :
    Measurable (deriv u) := by
  have hlim : ∀ x : ℝ, Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (u (x + ((n : ℝ) + 1)⁻¹) - u x)) atTop (𝓝 (deriv u x)) := by
    intro x
    have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ Set.mem_Ioi.mpr (by positivity)⟩)
    refine (((hu x).hasDerivAt.tendsto_slope_zero_right).comp hnat).congr fun n ↦ ?_
    simp only [Function.comp_def, smul_eq_mul, inv_inv]
  refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  exact (continuous_const.mul ((hu.continuous.comp
    (continuous_id.add continuous_const)).sub hu.continuous)).measurable

private lemma tendsto_zero_of_integral_deriv_tendsto_zero {g g₁ : ℝ → ℝ}
    (hg_deriv : ∀ x : ℝ, HasDerivAt g (g₁ x) x) (hg₁_cont : Continuous g₁)
    (hg_top : Tendsto g atTop (𝓝 0)) (hg_bot : Tendsto g atBot (𝓝 0))
    {L_top L_bot : ℝ}
    (hg₁_top : Tendsto g₁ atTop (𝓝 L_top)) (hg₁_bot : Tendsto g₁ atBot (𝓝 L_bot)) :
    L_top = 0 ∧ L_bot = 0 := by
  have hftc : ∀ x : ℝ, g (x + 1) - g x = ∫ u in x..(x + 1), g₁ u := fun x ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg_deriv y)
      (hg₁_cont.intervalIntegrable x (x + 1))).symm
  have hdiff_top : Tendsto (fun x : ℝ ↦ g (x + 1) - g x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, sub_zero] using
      (hg_top.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub hg_top
  have hdiff_bot : Tendsto (fun x : ℝ ↦ g (x + 1) - g x) atBot (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, sub_zero] using
      (hg_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)).sub hg_bot
  have hdist_le : ∀ (L : ℝ) {x ε : ℝ}, (∀ u ∈ Set.uIcc x (x + 1), dist (g₁ u) L < ε / 2) →
      dist (g (x + 1) - g x) L ≤ ε / 2 := fun L x ε hu_bd ↦ by
    rw [hftc x, Real.dist_eq]
    have hsub : (∫ u in x..(x + 1), g₁ u) - L = ∫ u in x..(x + 1), (g₁ u - L) := by
      rw [intervalIntegral.integral_sub (hg₁_cont.intervalIntegrable x (x + 1))
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hsub]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu ↦
      show ‖g₁ u - L‖ ≤ ε / 2 by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hu_bd u (Set.uIoc_subset_uIcc hu)).le)
    rw [Real.norm_eq_abs, show |x + 1 - x| = 1 by norm_num, mul_one] at hle
    exact hle
  have hlim_top : Tendsto (fun x : ℝ ↦ g (x + 1) - g x) atTop (𝓝 L_top) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hg₁_top (Metric.ball_mem_nhds L_top (half_pos hε)))
    refine Filter.eventually_atTop.mpr ⟨M, fun x hx ↦ ?_⟩
    exact lt_of_le_of_lt (hdist_le L_top fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hu; exact hM u (hx.trans hu.1)) (half_lt_self hε)
  have hlim_bot : Tendsto (fun x : ℝ ↦ g (x + 1) - g x) atBot (𝓝 L_bot) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp
      (hg₁_bot (Metric.ball_mem_nhds L_bot (half_pos hε)))
    refine Filter.eventually_atBot.mpr ⟨M - 1, fun x hx ↦ ?_⟩
    exact lt_of_le_of_lt (hdist_le L_bot fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hu; exact hM u (by linarith [hu.2])) (half_lt_self hε)
  exact ⟨tendsto_nhds_unique hlim_top hdiff_top, tendsto_nhds_unique hlim_bot hdiff_bot⟩

private lemma integral_Ioi_exp_neg_half_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∫ u in Ioi x, Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hderiv : ∀ u ∈ Ici x,
      HasDerivAt (fun y : ℝ ↦ -Real.exp (-(y ^ 2 / 2))) (u * Real.exp (-(u ^ 2 / 2))) u :=
    fun u _ ↦ (hasDerivAt_exp_neg_div_two u).neg.congr_deriv (by ring)
  have hpos : ∀ u ∈ Ioi x, 0 ≤ u * Real.exp (-(u ^ 2 / 2)) := fun u hu ↦
    mul_nonneg (by linarith [mem_Ioi.mp hu]) (Real.exp_pos _).le
  have htend_exp : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos))
  have hint_deriv : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(u ^ 2 / 2))) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend_exp.neg
  have heq : ∫ u in Ioi x, u * Real.exp (-(u ^ 2 / 2)) = Real.exp (-(x ^ 2 / 2)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend_exp.neg]; ring
  have hint_e : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (Ioi x) := by
    have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 1 (w := 1) one_ne_zero
    exact (h.congr (ae_of_all _ fun u ↦ by push_cast; simp [neg_div])).integrableOn
  refine (setIntegral_mono_on hint_e hint_deriv measurableSet_Ioi fun u hu ↦ ?_).trans_eq heq
  exact le_mul_of_one_le_left (Real.exp_pos _).le (hx.trans (mem_Ioi.mp hu).le)

private lemma integral_Iic_exp_neg_half_sq_le {x : ℝ} (hx : x ≤ -1) :
    ∫ u in Iic x, Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hderiv : ∀ u ∈ Iic x,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) (-u * Real.exp (-(u ^ 2 / 2))) u :=
    fun u _ ↦ hasDerivAt_exp_neg_div_two u
  have htend_exp : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) atBot (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
      rw [show (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ (-u) ^ 2 by ext u; ring]
      exact (tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (hpow.atTop_div_const two_pos))
  have hint_deriv : IntegrableOn (fun u : ℝ ↦ -u * Real.exp (-(u ^ 2 / 2))) (Iic x) := by
    have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 (-Polynomial.X) (w := 1) one_ne_zero
    exact (h.congr (ae_of_all _ fun u ↦ by push_cast; simp [neg_div])).integrableOn
  have heq : ∫ u in Iic x, -u * Real.exp (-(u ^ 2 / 2)) = Real.exp (-(x ^ 2 / 2)) := by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint_deriv htend_exp, sub_zero]
  have hint_e : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (Iic x) := by
    have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 1 (w := 1) one_ne_zero
    exact (h.congr (ae_of_all _ fun u ↦ by push_cast; simp [neg_div])).integrableOn
  refine (setIntegral_mono_on hint_e hint_deriv measurableSet_Iic fun u hu ↦ ?_).trans_eq heq
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [mem_Iic.mp hu])

private lemma abs_setIntegral_mul_exp_quarter_le {op : ℝ → ℝ}
    (hop : MemLp op 2 volume) {s : Set ℝ} {x : ℝ}
    (hbound : ∫ u in s, Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-(x ^ 2 / 2))) :
    |∫ u in s, op u * Real.exp (-(u ^ 2 / 4))| ≤
      Real.sqrt (∫ u : ℝ, op u ^ 2) * Real.exp (-(x ^ 2 / 4)) := by
  have he : MemLp (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4))) 2 volume := by
    simpa using memLp_two_aeval_mul_exp_quarter 1
  have hop_s : MemLp op 2 (volume.restrict s) := hop.restrict s
  have he_s : MemLp (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4))) 2 (volume.restrict s) := he.restrict s
  have hinner : ∫ u in s, op u * Real.exp (-(u ^ 2 / 4)) =
      inner ℝ (hop_s.toLp op) (he_s.toLp fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hop_s.coeFn_toLp, he_s.coeFn_toLp] with u hu heu
    rw [hu, heu, RCLike.inner_apply, conj_trivial, mul_comm]
  have hcs := abs_real_inner_le_norm (hop_s.toLp op)
    (he_s.toLp fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4)))
  rw [← hinner] at hcs
  have hop_norm : ‖hop_s.toLp op‖ ≤ Real.sqrt (∫ u : ℝ, op u ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcon : (fun u : ℝ ↦ inner ℝ (hop_s.toLp op u) (hop_s.toLp op u)) =ᵐ[volume.restrict s]
        fun u : ℝ ↦ op u ^ 2 := by
      filter_upwards [hop_s.coeFn_toLp] with u hu
      rw [hu, RCLike.inner_apply, conj_trivial, pow_two]
    rw [integral_congr_ae hcon]
    exact setIntegral_le_integral hop.integrable_sq (ae_of_all _ fun u ↦ sq_nonneg (op u))
  have he_norm : ‖he_s.toLp fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4))‖ ≤
      Real.exp (-(x ^ 2 / 4)) := by
    have hexp_sq : (Real.exp (-(x ^ 2 / 4))) ^ 2 = Real.exp (-(x ^ 2 / 2)) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hsq_le : ‖he_s.toLp fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4))‖ ^ 2 ≤
        Real.exp (-(x ^ 2 / 2)) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcon : (fun u : ℝ ↦
          inner ℝ (he_s.toLp (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4))) u)
            (he_s.toLp (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 4))) u)) =ᵐ[volume.restrict s]
          fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)) := by
        filter_upwards [he_s.coeFn_toLp] with u hu
        rw [hu, RCLike.inner_apply, conj_trivial, ← Real.exp_add]; congr 1; ring
      rw [integral_congr_ae hcon]
      exact hbound
    exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (by
      rw [← hexp_sq, Real.sqrt_sq (Real.exp_pos _).le])
  exact hcs.trans (mul_le_mul hop_norm he_norm (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Sharp integration-by-parts decay bound for Hermite coefficients without requiring
$\lambda h(\lambda)$ bounded or `hermiteOperator h` integrable: if $h$ is bounded, twice
differentiable, and `|hermiteOperator h| ∈ L²(ℝ)`, then
$|\int h(x) \hat{H}_k(x) dx|^2 \le (\int |\mathrm{hermiteOperator}\ h(x)|^2 dx) / ((k+1)(k+2))$. -/
theorem abs_integral_mul_mokliachukHermiteFn_sq_le {h : ℝ → ℝ}
    (hbd : ∃ B : ℝ, ∀ x : ℝ, |h x| ≤ B)
    (hd1 : Differentiable ℝ h) (hd2 : Differentiable ℝ (deriv h))
    (hop : MemLp (fun x : ℝ ↦ |hermiteOperator h x|) 2 volume) (k : ℕ) :
    (|∫ x : ℝ, h x * mokliachukHermiteFn k x|) ^ 2 ≤
      (∫ x : ℝ, |hermiteOperator h x| ^ 2) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  obtain ⟨B, hB⟩ := hbd
  let g : ℝ → ℝ := fun x ↦ h x * Real.exp (-(x ^ 2 / 4))
  let g₁ : ℝ → ℝ := fun x ↦ (deriv h x - (x / 2) * h x) * Real.exp (-(x ^ 2 / 4))
  let g₂ : ℝ → ℝ := fun x ↦ hermiteOperator h x * Real.exp (-(x ^ 2 / 4))
  have hg_deriv : ∀ x, HasDerivAt g (g₁ x) x := hasDerivAt_hermiteEnvelope hd1
  have hg₁_deriv : ∀ x, HasDerivAt g₁ (g₂ x) x := hasDerivAt_hermiteEnvelope_deriv hd1 hd2
  have hg_cont : Continuous g := hd1.continuous.mul
    (Real.continuous_exp.comp (((continuous_pow 2).div_const 4).neg))
  have hg₁_cont : Continuous g₁ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg₁_deriv x).continuousAt
  have hop_meas : Measurable (hermiteOperator h) :=
    ((measurable_deriv_of_differentiable hd2).sub
      (measurable_id.mul hd2.continuous.measurable)).add
      ((((measurable_id.pow_const 2).sub measurable_const).div_const 4).mul
        hd1.continuous.measurable)
  have hop_mem : MemLp (hermiteOperator h) 2 volume :=
    hop.mono' hop_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  have hg₂_int : Integrable g₂ volume :=
    hop_mem.integrable_mul (by simpa using memLp_two_aeval_mul_exp_quarter 1)
  have hg_bd : ∀ x, |g x| ≤ B * Real.exp (-(x ^ 2 / 4)) := fun x ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.exp_pos _).le
  have hg_all := fun q ↦ integrable_and_tendsto_of_bound_exp_quarter hg_cont hg_bd q
  have hg₁_top_ex := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ ↦ hg₁_deriv x) hg₂_int.integrableOn
  have hg₁_bot_ex := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ ↦ hg₁_deriv x) hg₂_int.integrableOn
  obtain ⟨hLtop, hLbot⟩ := tendsto_zero_of_integral_deriv_tendsto_zero hg_deriv hg₁_cont
    (by simpa [g] using (hg_all 1).2.1) (by simpa [g] using (hg_all 1).2.2)
    hg₁_top_ex hg₁_bot_ex
  have hg₁_top : Tendsto g₁ atTop (𝓝 0) := by rwa [hLtop] at hg₁_top_ex
  have hg₁_bot : Tendsto g₁ atBot (𝓝 0) := by rwa [hLbot] at hg₁_bot_ex
  have hg₁_eq_Ioi : ∀ x : ℝ, g₁ x = -∫ u in Ioi x, g₂ u := fun x ↦ by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (fun u _ ↦ hg₁_deriv u)
      hg₂_int.integrableOn hg₁_top
    rw [h]; ring
  have hg₁_eq_Iic : ∀ x : ℝ, g₁ x = ∫ u in Iic x, g₂ u := fun x ↦ by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun u _ ↦ hg₁_deriv u)
      hg₂_int.integrableOn hg₁_bot
    rw [h]; ring
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg₁_cont.continuousOn
  set K : ℝ := max (M₀ * Real.exp (1 / 4)) (Real.sqrt (∫ u : ℝ, |hermiteOperator h u| ^ 2))
  have hg₁_bd : ∀ x : ℝ, |g₁ x| ≤ K * Real.exp (-(x ^ 2 / 4)) := fun x ↦ by
    rcases le_total 1 x with hx1 | hx1
    · rw [hg₁_eq_Ioi x, abs_neg]
      have hle := abs_setIntegral_mul_exp_quarter_le hop_mem (integral_Ioi_exp_neg_half_sq_le hx1)
      dsimp only [g₂] at hle ⊢
      simp_rw [← sq_abs (hermiteOperator h _)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · rcases le_total x (-1) with hx_neg | hx_neg
      · rw [hg₁_eq_Iic x]
        have hle :=
          abs_setIntegral_mul_exp_quarter_le hop_mem (integral_Iic_exp_neg_half_sq_le hx_neg)
        dsimp only [g₂] at hle ⊢
        simp_rw [← sq_abs (hermiteOperator h _)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      · have hm := hM₀ x ⟨hx_neg, hx1⟩
        rw [Real.norm_eq_abs] at hm
        have hexp_ge : 1 ≤ Real.exp (1 / 4) * Real.exp (-(x ^ 2 / 4)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [sq_nonneg x]
        calc |g₁ x| ≤ M₀ := hm
          _ ≤ M₀ * (Real.exp (1 / 4) * Real.exp (-(x ^ 2 / 4))) :=
              le_mul_of_one_le_right (le_trans (abs_nonneg _) hm) hexp_ge
          _ = (M₀ * Real.exp (1 / 4)) * Real.exp (-(x ^ 2 / 4)) := by ring
          _ ≤ K * Real.exp (-(x ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hg₁_all := fun q ↦ integrable_and_tendsto_of_bound_exp_quarter hg₁_cont hg₁_bd q
  have hg₂_mul_int : ∀ q : ℤ[X], Integrable (fun x : ℝ ↦ g₂ x * Polynomial.aeval x q) volume :=
    fun q ↦ by
      rw [show (fun x : ℝ ↦ g₂ x * Polynomial.aeval x q) = fun x : ℝ ↦
        hermiteOperator h x * (Polynomial.aeval x q * Real.exp (-(x ^ 2 / 4))) from
        funext fun x ↦ by dsimp only [g₂]; ring]
      exact hop_mem.integrable_mul (memLp_two_aeval_mul_exp_quarter q)
  have hderiv_poly : ∀ n : ℕ, ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite (n + 1)))
        (((n : ℝ) + 1) * Polynomial.aeval x (Polynomial.hermite n)) x := fun n x ↦ by
    have hd := (Polynomial.hermite (n + 1)).hasDerivAt_aeval x
    rw [Polynomial.derivative_hermite_succ, map_nsmul, nsmul_eq_mul] at hd
    exact_mod_cast hd
  have hibp1 : ((k : ℝ) + 1) * ∫ x : ℝ, g x * Polynomial.aeval x (Polynomial.hermite k) =
      -∫ x : ℝ, g₁ x * Polynomial.aeval x (Polynomial.hermite (k + 1)) := by
    have huv : Integrable
        (g * fun x ↦ ((k : ℝ) + 1) * Polynomial.aeval x (Polynomial.hermite k)) volume := by
      simpa only [Pi.mul_def, mul_left_comm] using
        (hg_all (Polynomial.hermite k)).1.const_mul ((k : ℝ) + 1)
    have h := integral_mul_deriv_eq_deriv_mul
      (u := g) (v := fun x ↦ Polynomial.aeval x (Polynomial.hermite (k + 1)))
      (u' := g₁) (v' := fun x ↦ ((k : ℝ) + 1) * Polynomial.aeval x (Polynomial.hermite k))
      (fun x _ ↦ hg_deriv x) (fun x _ ↦ hderiv_poly k x) huv
      (hg₁_all (Polynomial.hermite (k + 1))).1
      (hg_all (Polynomial.hermite (k + 1))).2.2 (hg_all (Polynomial.hermite (k + 1))).2.1
    rw [← integral_const_mul]
    simpa only [sub_zero, zero_sub, mul_left_comm] using h
  have hibp2 : ((k : ℝ) + 2) * ∫ x : ℝ, g₁ x * Polynomial.aeval x (Polynomial.hermite (k + 1)) =
      -∫ x : ℝ, g₂ x * Polynomial.aeval x (Polynomial.hermite (k + 2)) := by
    have huv : Integrable
        (g₁ * fun x ↦ ((k : ℝ) + 2) * Polynomial.aeval x (Polynomial.hermite (k + 1))) volume := by
      simpa only [Pi.mul_def, mul_left_comm] using
        (hg₁_all (Polynomial.hermite (k + 1))).1.const_mul ((k : ℝ) + 2)
    have h := integral_mul_deriv_eq_deriv_mul
      (u := g₁) (v := fun x ↦ Polynomial.aeval x (Polynomial.hermite (k + 2)))
      (u' := g₂) (v' := fun x ↦ ((k : ℝ) + 2) * Polynomial.aeval x (Polynomial.hermite (k + 1)))
      (fun x _ ↦ hg₁_deriv x)
      (fun x _ ↦ (hderiv_poly (k + 1) x).congr_deriv (by push_cast; ring))
      huv (hg₂_mul_int (Polynomial.hermite (k + 2)))
      (hg₁_all (Polynomial.hermite (k + 2))).2.2 (hg₁_all (Polynomial.hermite (k + 2))).2.1
    rw [← integral_const_mul]
    simpa only [sub_zero, zero_sub, mul_left_comm] using h
  have hibp : (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
      ∫ x : ℝ, g x * Polynomial.aeval x (Polynomial.hermite k) =
      ∫ x : ℝ, g₂ x * Polynomial.aeval x (Polynomial.hermite (k + 2)) := by
    calc (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ∫ x, g x * Polynomial.aeval x (Polynomial.hermite k)
        = ((k : ℝ) + 2) * (((k : ℝ) + 1) *
            ∫ x, g x * Polynomial.aeval x (Polynomial.hermite k)) := by ring
      _ = ∫ x, g₂ x * Polynomial.aeval x (Polynomial.hermite (k + 2)) := by
            rw [hibp1, mul_neg, hibp2, neg_neg]
  have h_id : ∫ x : ℝ, h x * mokliachukHermiteFn k x =
      (Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)))⁻¹ *
        ∫ x : ℝ, hermiteOperator h x * mokliachukHermiteFn (k + 2) x := by
    have hlhs : ∫ x : ℝ, h x * mokliachukHermiteFn k x =
        (Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)))⁻¹ *
          ∫ x : ℝ, g x * Polynomial.aeval x (Polynomial.hermite k) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [g, mokliachukHermiteFn_def]; ring)
    have hrhs : ∫ x : ℝ, hermiteOperator h x * mokliachukHermiteFn (k + 2) x =
        (Real.sqrt (((k + 2).factorial : ℝ) * Real.sqrt (2 * Real.pi)))⁻¹ *
          ∫ x : ℝ, g₂ x * Polynomial.aeval x (Polynomial.hermite (k + 2)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [g₂, mokliachukHermiteFn_def]; ring)
    have hfac2 : (((k + 2).factorial : ℝ) * Real.sqrt (2 * Real.pi)) =
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) := by
      rw [show k + 2 = (k + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hsqrt_fac : Real.sqrt (((k + 2).factorial : ℝ) * Real.sqrt (2 * Real.pi)) =
        Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
          Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) := by
      rw [hfac2, Real.sqrt_mul (by positivity)]
    have hk12 : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    have hs1 : Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr hk12).ne'
    have hs2 : Real.sqrt ((k.factorial : ℝ) * Real.sqrt (2 * Real.pi)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hlhs, hrhs, ← hibp, hsqrt_fac]
    field_simp
    rw [Real.sq_sqrt hk12.le]
    ring
  have hcs : |∫ x : ℝ, hermiteOperator h x * mokliachukHermiteFn (k + 2) x| ≤
      Real.sqrt (∫ x : ℝ, |hermiteOperator h x| ^ 2) := by
    let U : Lp ℝ 2 (volume : Measure ℝ) := hop_mem.toLp (hermiteOperator h)
    have hinner : ∫ x : ℝ, hermiteOperator h x * mokliachukHermiteFn (k + 2) x =
        inner ℝ U (mokliachukHermiteFnLp (k + 2)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hop_mem.coeFn_toLp, coeFn_mokliachukHermiteFnLp (k + 2)] with x hx hvx
      rw [hx, hvx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hle := abs_real_inner_le_norm U (mokliachukHermiteFnLp (k + 2))
    rw [← hinner, norm_mokliachukHermiteFnLp (k + 2), mul_one] at hle
    have hUnorm : ‖U‖ = Real.sqrt (∫ x : ℝ, |hermiteOperator h x| ^ 2) := by
      have hsq : ‖U‖ ^ 2 = ∫ x : ℝ, |hermiteOperator h x| ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hop_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, ← pow_two, sq_abs]
      rw [← hsq, Real.sqrt_sq (norm_nonneg U)]
    rwa [hUnorm] at hle
  rw [h_id, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)] at hsq

/-- Telescoping identity for the Hermite coefficient tail denominator:
$\sum_{m=0}^\infty ((m + N + 1)^2 + 3(m + N + 1) + 2)^{-1} = (N + 2)^{-1}$. -/
theorem tsum_inv_add_sq_add_three_mul_add_two (N : ℕ) :
    ∑' m : ℕ, (((m + N + 1 : ℝ) ^ 2 + 3 * (m + N + 1) + 2)⁻¹) = ((N : ℝ) + 2)⁻¹ := by
  have hpart : ∀ m : ℕ, ((m + N + 1 : ℝ) ^ 2 + 3 * (m + N + 1) + 2)⁻¹ =
      ((m + N : ℝ) + 2)⁻¹ - ((m + 1 + N : ℝ) + 2)⁻¹ := fun m ↦ by
    have h1 : (m + N : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (m + 1 + N : ℝ) + 2 ≠ 0 := by positivity
    rw [show (m + N + 1 : ℝ) ^ 2 + 3 * (m + N + 1) + 2 =
      ((m + N : ℝ) + 2) * ((m + 1 + N : ℝ) + 2) by ring]
    field_simp; ring
  have hsum : HasSum (fun m : ℕ ↦ ((m + N : ℝ) + 2)⁻¹ - ((m + 1 + N : ℝ) + 2)⁻¹)
      ((N : ℝ) + 2)⁻¹ := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by rw [← hpart m]; positivity)]
    have hteles : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (((m + N : ℝ) + 2)⁻¹ - ((m + 1 + N : ℝ) + 2)⁻¹) =
        ((N : ℝ) + 2)⁻¹ - ((M + N : ℝ) + 2)⁻¹ := fun M ↦ by
      simpa [Nat.cast_add, add_assoc] using
        Finset.sum_range_sub' (fun m : ℕ ↦ ((m + N : ℝ) + 2)⁻¹) M
    simp_rw [hteles]
    have hinv : Tendsto (fun M : ℕ ↦ ((M + N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  simpa only [hpart] using hsum.tsum_eq

private lemma aestronglyMeasurable_hermiteCoeff {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod volume)) (k : ℕ) :
    AEStronglyMeasurable (hermiteCoeff f k) (volume.restrict (Set.Icc 0 T)) := by
  have hprod : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ f z.1 z.2 * mokliachukHermiteFn k z.2)
      ((volume.restrict (Set.Icc 0 T)).prod volume) :=
    hf_meas.mul (continuous_mokliachukHermiteFn k).aestronglyMeasurable.comp_snd
  have hres : AEStronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ, f x y * mokliachukHermiteFn k y)
      (volume.restrict (Set.Icc 0 T)) := by
    convert hprod.integral_prod_right'
  exact hres

private lemma aestronglyMeasurable_tsum_of_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} (hu : ∀ k : ℕ, AEStronglyMeasurable (u k) μ) :
    AEStronglyMeasurable (fun x : α ↦ ∑' k : ℕ, u k x) μ := by
  let g : ℕ → α → ℝ := fun k ↦ (hu k).aemeasurable.mk (u k)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (hu k).aemeasurable.measurable_mk
  have hg_ae : ∀ᵐ x ∂μ, ∀ k : ℕ, u k x = g k x :=
    ae_all_iff.mpr fun k ↦ (hu k).aemeasurable.ae_eq_mk
  have hm : Measurable (fun x : α ↦ ∑' k : ℕ, g k x) :=
    Measurable.tsum (L := SummationFilter.unconditional ℕ) hg_meas
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hg_ae] with x hx
  exact (tsum_congr (L := SummationFilter.unconditional ℕ) hx).symm

/-- Bridge from an integrable pointwise upper bound on the Hermite coefficient norm series to
`modelingError_lp_bound₀`. -/
theorem hermite_modelingError_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (N : ℕ)
    {X : ℝ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ P) (τξ : ℕ → ℝ≥0)
    (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞))
    {f : ℝ → ℝ → ℝ} {aHat : ℕ → ℝ → ℝ}
    (hexp : HasBasisExpansion P X (hermiteCoeff f) ξ)
    (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod volume))
    (h_sum : ∀ t ∈ Set.Icc 0 T,
      Summable (fun k : ℕ ↦ (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2))
    (upper : ℝ → ℝ)
    (h_pt_le : ∀ t ∈ Set.Icc 0 T,
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
        ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2) ^ (p / 2) ≤
      upper t)
    (h_upper_int : IntegrableOn upper (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T, upper t) ≤ δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T, upper t) < δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω | δ < (∫ t in Set.Icc 0 T,
      |X t ω - processModel₀ ξ aHat N t ω| ^ p) ^ (1 / p)} ≤ α := by
  have ha_meas := aestronglyMeasurable_hermiteCoeff hf_meas
  have h_meas_int : AEStronglyMeasurable (fun t ↦
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
        ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2) ^ (p / 2))
      (volume.restrict (Set.Icc 0 T)) := by
    have hhead_m : AEStronglyMeasurable (fun t ↦
        ∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2)
        (volume.restrict (Set.Icc 0 T)) := by
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun k hk ↦ ?_
      exact (((((ha_meas k).sub (haHat k hk)).norm).pow 2).const_mul ((τξ k : ℝ) ^ 2)).congr
        (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs])
    have htail_m : AEStronglyMeasurable (fun t ↦
        ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2)
        (volume.restrict (Set.Icc 0 T)) :=
      aestronglyMeasurable_tsum_of_aestronglyMeasurable fun k ↦
        ((ha_meas (k + N + 1)).pow 2).const_mul ((τξ (k + N + 1) : ℝ) ^ 2)
    exact (hhead_m.add htail_m).aemeasurable.pow_const (p / 2) |>.aestronglyMeasurable
  have h_int : IntegrableOn (fun t ↦
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * |hermiteCoeff f k t - aHat k t| ^ 2 +
        ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2) ^ (p / 2))
      (Set.Icc 0 T) volume := by
    refine h_upper_int.mono' h_meas_int (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)) _)]
    exact h_pt_le t ht
  have hc_int_le := setIntegral_mono_on h_int h_upper_int measurableSet_Icc h_pt_le
  have h_lim : ∀ t ∈ Set.Icc 0 T, Tendsto
      (fun M ↦ eLpNorm (fun ω ↦
        (∑ k ∈ Finset.range M, hermiteCoeff f k t * ξ k ω) - X t ω) 2 P)
      atTop (𝓝 0) := fun t _ ↦ by
    refine (hexp.tendsto_eLpNorm_sub_sum_range t).congr fun M ↦ ?_
    have heq : (fun ω ↦ X t ω - ∑ k ∈ Finset.range M, hermiteCoeff f k t * ξ k ω) =
        -(fun ω ↦ (∑ k ∈ Finset.range M, hermiteCoeff f k t * ξ k ω) - X t ω) := by
      ext ω; simp [neg_sub]
    rw [heq, eLpNorm_neg]
  simpa only [processModel₀_def] using modelingError_lp_bound₀ hp hγ hγβ hα0 hα1 hδ N hX
    hξ_indep hξ_sub haHat h_sum h_lim h_int (hc_int_le.trans hc1) (hc_int_le.trans_lt hc2)

/-- Repaired $L_p(0, T)$ modeling-error theorem using the Hermite integration-by-parts
coefficient decay bound. Uses $0$-indexed truncation `Finset.range (N + 1)`, $\delta^p$ scaling in
the accuracy thresholds, and $L^2(\mathbb{R})$ integrability of $Z_f(t, \cdot)$. -/
theorem hermite_modelingError_lp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T p γ β α δ : ℝ} (hp : 1 ≤ p) (hγ : 2 < γ)
    (hγβ : Real.HolderConjugate γ β) (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (N : ℕ)
    {X : ℝ → Ω → ℝ}
    (hX : AEStronglyMeasurable (Function.uncurry X) ((volume.restrict (Set.Icc 0 T)).prod P))
    {ξ : ℕ → Ω → ℝ} (hξ_indep : iIndepFun ξ P) {τξ : ℕ → ℝ≥0}
    (hξ_sub : ∀ k, subPhiENorm (mokliachukPhi γ) ⊤ (ξ k) P ≤ (τξ k : ℝ≥0∞))
    {f : ℝ → ℝ → ℝ} {aHat : ℕ → ℝ → ℝ}
    (hexp : HasBasisExpansion P X (hermiteCoeff f) ξ)
    (haHat : ∀ k ∈ Finset.range (N + 1),
      AEStronglyMeasurable (aHat k) (volume.restrict (Set.Icc 0 T)))
    (hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Icc 0 T)).prod volume))
    (hf_mem : ∀ t ∈ Set.Icc 0 T, MemLp (hermiteRemainder f t) 2 volume)
    (hf_bd : ∀ t ∈ Set.Icc 0 T, ∃ B : ℝ, ∀ x : ℝ, |f t x| ≤ B)
    (hf_diff : ∀ t ∈ Set.Icc 0 T, Differentiable ℝ (f t) ∧ Differentiable ℝ (deriv (f t)))
    (hτ_sum : Summable (fun k : ℕ ↦
      (τξ (k + N + 1) : ℝ) ^ 2 / ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)))
    (h_cN_int : IntegrableOn (fun t ↦
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
        (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
          ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
            ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2))
      (Set.Icc 0 T) volume)
    (hc1 : (∫ t in Set.Icc 0 T,
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
        (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
          ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
            ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2)) ≤
      δ ^ p / (β * Real.log (2 / α)) ^ (p / β))
    (hc2 : (∫ t in Set.Icc 0 T,
      (∑ k ∈ Finset.range (N + 1), (τξ k : ℝ) ^ 2 * approxError (hermiteCoeff f) aHat k t ^ 2 +
        (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
          ∑' k : ℕ, (τξ (k + N + 1) : ℝ) ^ 2 /
            ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) ^ (p / 2)) <
      δ ^ p / p ^ (p * (1 - 1 / γ))) :
    P.real {ω | δ < (∫ t in Set.Icc 0 T,
      |X t ω - processModel₀ ξ aHat N t ω| ^ p) ^ (1 / p)} ≤ α := by
  have hp0 : 0 < p := by linarith
  have hdecay : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
      (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2 ≤
        (∫ x : ℝ, hermiteRemainder f t x ^ 2) *
          ((τξ (k + N + 1) : ℝ) ^ 2 / ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) := by
    intro t ht k
    have h := abs_integral_mul_mokliachukHermiteFn_sq_le (hf_bd t ht)
      (hf_diff t ht).1 (hf_diff t ht).2 (hf_mem t ht) (k + N + 1)
    rw [sq_abs] at h
    have h' : hermiteCoeff f (k + N + 1) t ^ 2 ≤
        (∫ x : ℝ, hermiteRemainder f t x ^ 2) / ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2) := by
      simpa only [hermiteCoeff_def, hermiteRemainder_def, Nat.cast_add, Nat.cast_one,
        show ((k : ℝ) + N + 1 + 1) * ((k : ℝ) + N + 1 + 2) =
          (k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2 by ring] using h
    calc (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2
        ≤ (τξ (k + N + 1) : ℝ) ^ 2 * ((∫ x : ℝ, hermiteRemainder f t x ^ 2) /
            ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) :=
          mul_le_mul_of_nonneg_left h' (sq_nonneg _)
      _ = (∫ x : ℝ, hermiteRemainder f t x ^ 2) * ((τξ (k + N + 1) : ℝ) ^ 2 /
            ((k + N + 1 : ℝ) ^ 2 + 3 * (k + N + 1) + 2)) := by ring
  have h_sum : ∀ t ∈ Set.Icc 0 T,
      Summable (fun k : ℕ ↦ (τξ (k + N + 1) : ℝ) ^ 2 * hermiteCoeff f (k + N + 1) t ^ 2) :=
    fun t ht ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ hdecay t ht k)
      (hτ_sum.mul_left _)
  refine hermite_modelingError_of_bound hp hγ hγβ hα0 hα1 hδ N hX hξ_indep τξ hξ_sub hexp haHat
    hf_meas h_sum _ (fun t ht ↦ Real.rpow_le_rpow (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity)) ?_
      (by positivity)) h_cN_int hc1 hc2
  refine add_le_add (Finset.sum_congr rfl fun k _ ↦ by rw [approxError_def]).le ?_
  rw [← tsum_mul_left]
  exact (h_sum t ht).tsum_le_tsum (fun k ↦ hdecay t ht k) (hτ_sum.mul_left _)

end IntegrationByPartsDecay

end Papers.arxiv_2503_17532

end

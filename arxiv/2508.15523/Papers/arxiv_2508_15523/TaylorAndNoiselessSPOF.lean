module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Habib, Remi Chou, Taejoon Kim,
   "Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise",
   arXiv:2508.15523 (v1), https://arxiv.org/abs/2508.15523. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15523.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Taylor

import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Second-Order Taylor Approximation and Noiseless SPOF (`arXiv:2508.15523v1`)

This module formalizes Section IV (noiseless inputs), Appendix A, Appendix B.I, Appendix C.I,
and the Algorithm 1 step-5 $\sqrt{2}$ privacy bug from Habib, Chou, and Kim,
*Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise*,
`arXiv:2508.15523v1` (`main.tex:233-331, 350-358, 378, 545-616, 686-701`):

1. **Derivatives and smoothness of `lossTerm₁` and `lossTerm₂`** (`main.tex:244-267`):
   first and second derivatives of $f_{j,i,1}(z) = x \log(1 + e^{-z})$ and
   $f_{j,i,2}(z) = (1 - x)\log(1 + e^z)$, real analyticity, and `ContDiff ℝ ω` smoothness, plus
   the Erratum 1 sign discrepancy in $f_{j,i,2}''(a)$ (`main.tex:266`).
2. **Second-order Taylor approximation and Erratum 1** (`main.tex:239-242, 281-285, 305-318`):
   `daUserLossTaylor2` ($\hat{L}_j$), `spofApproxLossZero` ($\tilde{L}_j$), simplified closed
   form, and counterexample `erratum_quadratic_half_dropped`.
3. **Taylor remainder bound, Erratum 2, and sharp global bound** (`main.tex:289-299, 545-587`):
   abstract remainder bound `taylorRemainder_series_bound`, complex-analytic impossibility proof
   `no_uniform_deriv_bound_logOnePlusExp` showing Appendix A's uniform derivative bound fails at
   every $a \in \mathbb{R}$, and the sharp global Lagrange remainder bound
   $\delta^3 / (36\sqrt{3})$.
4. **Noiseless SPOF sensitivity and $\varepsilon$-DP** (`main.tex:320-331, 592-616, 686-701`):
   `spofQuery`, `spofQuery_l1_sensitivity_le`, `spof_eq_fm_bound`, `prop_spof_pdf_ratio`, and
   `prop_spof_isDifferentiallyPrivate`.
5. **Erratum 3** (`main.tex:350-358, 378`): `alg1_sqrt2_factor_fails_dp` and
   `alg1_sqrt2_factor_fails_isDifferentiallyPrivate` showing that perturbing the $2n$-vector
   $(\alpha_{j,i,2}, \alpha_{j,i,3})_{i=1}^n$ with scale $\bar{\Delta}_{\mathrm{SPOF}} /
   (\sqrt{2}\varepsilon)$ gives density ratio $\exp(\sqrt{2}\varepsilon) > \exp(\varepsilon)$.

## Main declarations

- `Papers.arxiv_2508_15523.hasDerivAt_lossTerm₁`,
  `Papers.arxiv_2508_15523.hasDerivAt_deriv_lossTerm₁`,
  `Papers.arxiv_2508_15523.hasDerivAt_lossTerm₂`,
  `Papers.arxiv_2508_15523.hasDerivAt_deriv_lossTerm₂`,
  `Papers.arxiv_2508_15523.contDiff_lossTerm₁`,
  `Papers.arxiv_2508_15523.contDiff_lossTerm₂`.
- `Papers.arxiv_2508_15523.daUserLossTaylor2`,
  `Papers.arxiv_2508_15523.spofApproxLossZero`,
  `Papers.arxiv_2508_15523.taylorWithinEval_lossSum_two`,
  `Papers.arxiv_2508_15523.erratum_quadratic_half_dropped`.
- `Papers.arxiv_2508_15523.taylorRemainder_series_bound`,
  `Papers.arxiv_2508_15523.no_uniform_deriv_bound_logOnePlusExp`,
  `Papers.arxiv_2508_15523.abs_sub_taylorWithinEval_lossSum_le`.
- `Papers.arxiv_2508_15523.spofQuery`,
  `Papers.arxiv_2508_15523.spofQuery_l1_sensitivity_le`,
  `Papers.arxiv_2508_15523.spof_eq_fm_bound`,
  `Papers.arxiv_2508_15523.prop_spof_pdf_ratio`,
  `Papers.arxiv_2508_15523.prop_spof_isDifferentiallyPrivate`.
- `Papers.arxiv_2508_15523.spofCoeffVec`,
  `Papers.arxiv_2508_15523.alg1_sqrt2_factor_fails_dp`,
  `Papers.arxiv_2508_15523.alg1_sqrt2_factor_fails_isDifferentiallyPrivate`.

## Source correspondence

- `main.tex:244-267`: `hasDerivAt_lossTerm₁`, `hasDerivAt_deriv_lossTerm₁`,
  `hasDerivAt_lossTerm₂`, `hasDerivAt_deriv_lossTerm₂`, `erratum_lossTerm₂_second_deriv_sign`.
- `main.tex:239-242, 281-285, 305-318`: `daUserLossTaylor2`, `spofApproxLossZero`,
  `taylorWithinEval_lossSum_two`, `taylorWithinEval_lossSum_two_zero`,
  `erratum_quadratic_half_dropped`, `erratum_spofApproxLossZero_ne_daUserLossTaylor2`.
- `main.tex:289-299, 545-587`:
  `taylorRemainder_series_bound`, `no_uniform_deriv_bound_logOnePlusExp`,
  `erratum_appendixA_uniform_deriv_bound_vacuous`, `abs_sub_taylorWithinEval_lossSum_le`,
  `abs_daUserLoss_sub_taylor2_div_n_le`.
- `main.tex:320-331, 592-616, 686-701`: `spofQuery`, `spofQuery_l1_sensitivity_le`,
  `spof_eq_fm_bound`, `spof_eq_fm_bound_sharp`, `prop_spof_pdf_ratio`,
  `prop_spof_isDifferentiallyPrivate`.
- `main.tex:350-358, 378` (`\label{alg:SPOF}` Step 5): `spofCoeffVec`,
  `alg1_sqrt2_factor_pdf_ratio`, `alg1_sqrt2_factor_fails_dp`,
  `alg1_sqrt2_factor_fails_isDifferentiallyPrivate`.

## Formalization Notes

1. `main.tex:266, 283-284, 307, 314, 318`: `f_{j,i,2}^{(2)}(a)` has a sign error (written with a
   leading minus sign instead of `+`), and the `1/2` Taylor factor is dropped in the quadratic
   coefficient `spofAlpha3`.
2. `main.tex:571`: Appendix A assumes a uniform bound `|f_{j,i,k}^{(r)}(a)| ≤ G` for all
   `r ≥ 3`, which is impossible for `log (1 + exp z)` at every `a ∈ ℝ`. A sharp global bound
   `δ^3 / (36 * sqrt 3)` holds directly from Lagrange's remainder and `|σ'''| ≤ 1 / (6 * sqrt 3)`.
3. `main.tex:350-358, 378`: Algorithm 1 Step 5 perturbs `(α_{j,i,2}, α_{j,i,3})` independently
   with scale `Δ_SPOF / (sqrt 2 * ε)`, giving a density ratio `exp (sqrt 2 * ε) > exp ε`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ContDiff Topology NNReal ENNReal

namespace Papers.arxiv_2508_15523

/-! ### Derivatives and smoothness of `lossTerm₁` and `lossTerm₂` -/

section LossDerivatives

private lemma one_add_exp_pos (a : ℝ) : 0 < 1 + Real.exp a := by
  linarith [Real.exp_pos a]

private lemma one_add_exp_ne_zero (a : ℝ) : 1 + Real.exp a ≠ 0 :=
  (one_add_exp_pos a).ne'

/-- Exact simplification of the combined binary cross-entropy loss `lossTerm₁ x z + lossTerm₂ x z`
to `-x * z + Real.log (1 + Real.exp z)`. -/
lemma lossTerm₁_add_lossTerm₂ (x z : ℝ) :
    lossTerm₁ x z + lossTerm₂ x z = -x * z + Real.log (1 + Real.exp z) := by
  rw [lossTerm₁_apply, lossTerm₂_apply]
  have hprod : 1 + Real.exp (-z) = Real.exp (-z) * (1 + Real.exp z) := by
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
  rw [hprod, Real.log_mul (Real.exp_ne_zero _) (one_add_exp_ne_zero z), Real.log_exp]
  ring

private lemma analyticAt_real_exp (a : ℝ) : AnalyticAt ℝ Real.exp a := by
  have hre : Real.exp = fun t : ℝ ↦ (Complex.exp t).re := by
    ext t
    exact (Complex.exp_ofReal_re t).symm
  rw [hre]
  exact (analyticOnNhd_cexp (u := Set.univ) (a : ℂ) (Set.mem_univ _)).re_ofReal

private lemma analyticAt_logOnePlusExp (a : ℝ) :
    AnalyticAt ℝ (fun z : ℝ ↦ Real.log (1 + Real.exp z)) a :=
  (analyticAt_const.add (analyticAt_real_exp a)).log (one_add_exp_pos a)

/-- Analyticity of `lossTerm₁ x` on `ℝ`. -/
lemma analyticAt_lossTerm₁ (x a : ℝ) : AnalyticAt ℝ (lossTerm₁ x) a := by
  have hfun : lossTerm₁ x = fun z ↦ x * Real.log (1 + Real.exp (-z)) :=
    funext (lossTerm₁_def x)
  rw [hfun]
  refine analyticAt_const.mul ?_
  exact ((analyticAt_const.add ((analyticAt_real_exp (-a)).comp analyticAt_id.neg)).log
    (one_add_exp_pos (-a)))

/-- Analyticity of `lossTerm₂ x` on `ℝ`. -/
lemma analyticAt_lossTerm₂ (x a : ℝ) : AnalyticAt ℝ (lossTerm₂ x) a := by
  have hfun : lossTerm₂ x = fun z ↦ (1 - x) * Real.log (1 + Real.exp z) :=
    funext (lossTerm₂_def x)
  rw [hfun]
  exact analyticAt_const.mul (analyticAt_logOnePlusExp a)

/-- `lossTerm₁ x` is smooth of class `ContDiff ℝ ω` on `ℝ`. -/
theorem contDiff_lossTerm₁ (x : ℝ) : ContDiff ℝ ω (lossTerm₁ x) :=
  AnalyticOnNhd.contDiff (fun a _ ↦ analyticAt_lossTerm₁ x a)

/-- `lossTerm₂ x` is smooth of class `ContDiff ℝ ω` on `ℝ`. -/
theorem contDiff_lossTerm₂ (x : ℝ) : ContDiff ℝ ω (lossTerm₂ x) :=
  AnalyticOnNhd.contDiff (fun a _ ↦ analyticAt_lossTerm₂ x a)

/-- The combined binary cross-entropy term `lossTerm₁ x + lossTerm₂ x` is `ContDiff ℝ ω`. -/
theorem contDiff_lossSum (x : ℝ) :
    ContDiff ℝ ω (fun z ↦ lossTerm₁ x z + lossTerm₂ x z) :=
  (contDiff_lossTerm₁ x).add (contDiff_lossTerm₂ x)

/-- First derivative of `lossTerm₁ x` at `a`: `-x / (1 + Real.exp a)`. -/
theorem hasDerivAt_lossTerm₁ (x a : ℝ) :
    HasDerivAt (lossTerm₁ x) (-x / (1 + Real.exp a)) a := by
  have hfun : lossTerm₁ x = fun z ↦ x * Real.log (1 + Real.exp (-z)) :=
    funext (lossTerm₁_def x)
  rw [hfun]
  have hexp : HasDerivAt (fun z ↦ 1 + Real.exp (-z)) (Real.exp (-a) * (-1)) a := by
    simpa using (hasDerivAt_id a).neg.exp.const_add 1
  have hlog := (hexp.log (one_add_exp_ne_zero (-a))).const_mul x
  convert hlog using 1
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero a, one_add_exp_ne_zero a]
  ring

/-- Global formula for `deriv (lossTerm₁ x)`. -/
lemma deriv_lossTerm₁ (x a : ℝ) : deriv (lossTerm₁ x) a = -x / (1 + Real.exp a) :=
  (hasDerivAt_lossTerm₁ x a).deriv

private lemma deriv_lossTerm₁_eq (x : ℝ) :
    deriv (lossTerm₁ x) = fun a ↦ -x / (1 + Real.exp a) :=
  funext (deriv_lossTerm₁ x)

/-- Second derivative of `lossTerm₁ x` at `a`: `x * Real.exp a / (1 + Real.exp a) ^ 2`. -/
theorem hasDerivAt_deriv_lossTerm₁ (x a : ℝ) :
    HasDerivAt (deriv (lossTerm₁ x)) (x * Real.exp a / (1 + Real.exp a) ^ 2) a := by
  rw [deriv_lossTerm₁_eq]
  have hfun : (fun z : ℝ ↦ -x / (1 + Real.exp z)) = fun z ↦ -x * (1 + Real.exp z)⁻¹ := by
    ext z; rw [div_eq_mul_inv]
  rw [hfun]
  have hden : HasDerivAt (fun z ↦ 1 + Real.exp z) (Real.exp a) a := by
    simpa using (hasDerivAt_id a).exp.const_add 1
  have hinv := (hden.inv (one_add_exp_ne_zero a)).const_mul (-x)
  convert hinv using 1
  ring

/-- Evaluation formula for `deriv (deriv (lossTerm₁ x))`. -/
lemma deriv_deriv_lossTerm₁ (x a : ℝ) :
    deriv (deriv (lossTerm₁ x)) a = x * Real.exp a / (1 + Real.exp a) ^ 2 :=
  (hasDerivAt_deriv_lossTerm₁ x a).deriv

/-- First derivative of `lossTerm₂ x` at `a`: `(1 - x) / (1 + Real.exp (-a))`. -/
theorem hasDerivAt_lossTerm₂ (x a : ℝ) :
    HasDerivAt (lossTerm₂ x) ((1 - x) / (1 + Real.exp (-a))) a := by
  have hfun : lossTerm₂ x = fun z ↦ (1 - x) * Real.log (1 + Real.exp z) :=
    funext (lossTerm₂_def x)
  rw [hfun]
  have hexp : HasDerivAt (fun z ↦ 1 + Real.exp z) (Real.exp a) a := by
    simpa using (hasDerivAt_id a).exp.const_add 1
  have hlog := (hexp.log (one_add_exp_ne_zero a)).const_mul (1 - x)
  convert hlog using 1
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero a, one_add_exp_ne_zero a]
  ring

/-- Global formula for `deriv (lossTerm₂ x)`. -/
lemma deriv_lossTerm₂ (x a : ℝ) : deriv (lossTerm₂ x) a = (1 - x) / (1 + Real.exp (-a)) :=
  (hasDerivAt_lossTerm₂ x a).deriv

private lemma deriv_lossTerm₂_eq (x : ℝ) :
    deriv (lossTerm₂ x) = fun a ↦ (1 - x) / (1 + Real.exp (-a)) :=
  funext (deriv_lossTerm₂ x)

/-- Second derivative of `lossTerm₂ x` at `a`:
`(1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2`. -/
theorem hasDerivAt_deriv_lossTerm₂ (x a : ℝ) :
    HasDerivAt (deriv (lossTerm₂ x))
      ((1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2) a := by
  rw [deriv_lossTerm₂_eq]
  have hfun : (fun z : ℝ ↦ (1 - x) / (1 + Real.exp (-z))) =
      fun z ↦ (1 - x) * (1 + Real.exp (-z))⁻¹ := by
    ext z; rw [div_eq_mul_inv]
  rw [hfun]
  have hden : HasDerivAt (fun z ↦ 1 + Real.exp (-z)) (Real.exp (-a) * (-1)) a := by
    simpa using (hasDerivAt_id a).neg.exp.const_add 1
  have hinv := (hden.inv (one_add_exp_ne_zero (-a))).const_mul (1 - x)
  convert hinv using 1
  ring

/-- Evaluation formula for `deriv (deriv (lossTerm₂ x))`. -/
lemma deriv_deriv_lossTerm₂ (x a : ℝ) :
    deriv (deriv (lossTerm₂ x)) a = (1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 :=
  (hasDerivAt_deriv_lossTerm₂ x a).deriv

/-- Erratum 1 sign discrepancy: the source paper states `f_{j,i,2}^{(2)}(a)` with an extra leading
minus sign, whereas the genuine second derivative is strictly positive for `x < 1` and differs
from the negated expression whenever `x ≠ 1`. -/
theorem erratum_lossTerm₂_second_deriv_sign {x : ℝ} (hx : x ≠ 1) (a : ℝ) :
    deriv (deriv (lossTerm₂ x)) a ≠ -((1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2) := by
  rw [deriv_deriv_lossTerm₂]
  have hpos : Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 ≠ 0 :=
    div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ (one_add_exp_ne_zero (-a)))
  intro hEq
  have hzero : 2 * ((1 - x) * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h2 | hrest
  · norm_num at h2
  · rw [mul_div_assoc] at hrest
    rcases mul_eq_zero.mp hrest with h1x | hden
    · exact hx (by linarith)
    · exact hpos hden

end LossDerivatives

/-! ### Second-order Taylor polynomial and Erratum 1 -/

section TaylorApprox

/-- Genuine second-order Taylor approximation $\hat{L}_j$ of the $j$-th user's distributed
autoencoder loss around expansion point $a \in \mathbb{R}$. -/
noncomputable def daUserLossTaylor2 {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (a : ℝ)
    (j : Fin m) : ℝ :=
  ∑ i : Fin n,
    (taylorWithinEval (lossTerm₁ (x j i)) 2 Set.univ a (daLogit W W_hat x j i) +
      taylorWithinEval (lossTerm₂ (x j i)) 2 Set.univ a (daLogit W W_hat x j i))

/-- Unfolding formula for `daUserLossTaylor2`. -/
lemma daUserLossTaylor2_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (a : ℝ)
    (j : Fin m) :
    daUserLossTaylor2 W W_hat x a j =
      ∑ i : Fin n,
        (taylorWithinEval (lossTerm₁ (x j i)) 2 Set.univ a (daLogit W W_hat x j i) +
          taylorWithinEval (lossTerm₂ (x j i)) 2 Set.univ a (daLogit W W_hat x j i)) := by rfl

/-- Paper's simplified quadratic loss approximation $\tilde{L}_j$ at $a = 0$ using the literal
coefficients `spofAlpha1`, `spofAlpha2`, and `spofAlpha3`. -/
noncomputable def spofApproxLossZero {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) : ℝ :=
  (n : ℝ) * spofAlpha1 +
    ∑ i : Fin n, (spofAlpha2 (x j i) * daLogit W W_hat x j i +
      spofAlpha3 (x j i) * (daLogit W W_hat x j i) ^ 2)

/-- Unfolding formula for `spofApproxLossZero`. -/
lemma spofApproxLossZero_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) :
    spofApproxLossZero W W_hat x j =
      (n : ℝ) * spofAlpha1 +
        ∑ i : Fin n, (spofAlpha2 (x j i) * daLogit W W_hat x j i +
          spofAlpha3 (x j i) * (daLogit W W_hat x j i) ^ 2) := by rfl

/-- Exact second-order Taylor polynomial of `lossTerm₁ x + lossTerm₂ x` at expansion point `a`. -/
theorem taylorWithinEval_lossSum_two (x a z : ℝ) :
    taylorWithinEval (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) 2 Set.univ a z =
      Real.log (((1 + Real.exp (-a)) / (1 + Real.exp a)) ^ x * (1 + Real.exp a)) +
        (1 / (1 + Real.exp (-a)) - x) * (z - a) +
        (1 / (2 * (2 + Real.exp a + Real.exp (-a)))) * (z - a) ^ 2 := by
  have hfun : (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) =
      fun t ↦ -x * t + Real.log (1 + Real.exp t) :=
    funext (lossTerm₁_add_lossTerm₂ x)
  rw [hfun, TauCeti.taylorWithinEval_univ_two]
  have hd1 : ∀ b : ℝ, deriv (fun t ↦ -x * t + Real.log (1 + Real.exp t)) b =
      -x + Real.sigmoid b := by
    intro b
    have h1 : HasDerivAt (fun t ↦ -x * t) (-x) b := by
      simpa using (hasDerivAt_id b).const_mul (-x)
    exact (h1.add (Real.hasDerivAt_log_one_add_exp b)).deriv
  have hd1_fun : deriv (fun t ↦ -x * t + Real.log (1 + Real.exp t)) =
      fun b ↦ -x + Real.sigmoid b := funext hd1
  have hd2 : deriv (deriv (fun t ↦ -x * t + Real.log (1 + Real.exp t))) a =
      Real.sigmoid a * (1 - Real.sigmoid a) := by
    rw [hd1_fun]
    have hconst : HasDerivAt (fun _ : ℝ ↦ -x) 0 a := hasDerivAt_const a (-x)
    have hadd : HasDerivAt (fun b ↦ -x + Real.sigmoid b)
        (Real.sigmoid a * (1 - Real.sigmoid a)) a := by
      convert hconst.add (Real.hasDerivAt_sigmoid a) using 1
      ring
    exact hadd.deriv
  rw [hd1 a, hd2]
  have hlog : Real.log (((1 + Real.exp (-a)) / (1 + Real.exp a)) ^ x * (1 + Real.exp a)) =
      -x * a + Real.log (1 + Real.exp a) := by
    have hq : (1 + Real.exp (-a)) / (1 + Real.exp a) = Real.exp (-a) := by
      have hprod : 1 + Real.exp (-a) = Real.exp (-a) * (1 + Real.exp a) := by
        rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
      rw [hprod]
      field_simp [one_add_exp_ne_zero a]
    rw [hq, ← Real.exp_mul, Real.log_mul (Real.exp_ne_zero _) (one_add_exp_ne_zero a),
      Real.log_exp]
    ring
  have hsig : Real.sigmoid a = 1 / (1 + Real.exp (-a)) := by
    rw [Real.sigmoid_def, one_div]
  have hsig2 : Real.sigmoid a * (1 - Real.sigmoid a) = 1 / (2 + Real.exp a + Real.exp (-a)) := by
    rw [Real.sigmoid_mul_one_sub_sigmoid]
    have hsq : (1 + Real.exp (-a)) ^ 2 = Real.exp (-a) * (2 + Real.exp a + Real.exp (-a)) := by
      have hid : Real.exp (-a) * Real.exp a = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination -hid
    rw [hsq]
    field_simp [Real.exp_ne_zero (-a)]
  rw [hlog, hsig2, hsig]
  have hden2 : 2 + Real.exp a + Real.exp (-a) ≠ 0 := by positivity
  field_simp [one_add_exp_ne_zero (-a), hden2]
  ring

/-- Sum of the separate second-order Taylor polynomials of `lossTerm₁ x` and `lossTerm₂ x` agrees
with `taylorWithinEval` of their sum. -/
lemma taylorWithinEval_lossTerm₁_add_lossTerm₂ (x a z : ℝ) :
    taylorWithinEval (lossTerm₁ x) 2 Set.univ a z +
      taylorWithinEval (lossTerm₂ x) 2 Set.univ a z =
        taylorWithinEval (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) 2 Set.univ a z := by
  rw [TauCeti.taylorWithinEval_univ_two, TauCeti.taylorWithinEval_univ_two,
    TauCeti.taylorWithinEval_univ_two]
  have hsum : (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) = lossTerm₁ x + lossTerm₂ x := rfl
  have hd1 : deriv (lossTerm₁ x + lossTerm₂ x) a =
      deriv (lossTerm₁ x) a + deriv (lossTerm₂ x) a :=
    deriv_add (hasDerivAt_lossTerm₁ x a).differentiableAt
      (hasDerivAt_lossTerm₂ x a).differentiableAt
  have hd1_fun :
      deriv (lossTerm₁ x + lossTerm₂ x) = deriv (lossTerm₁ x) + deriv (lossTerm₂ x) := by
    ext b
    exact deriv_add (hasDerivAt_lossTerm₁ x b).differentiableAt
      (hasDerivAt_lossTerm₂ x b).differentiableAt
  have hd2 : deriv (deriv (lossTerm₁ x + lossTerm₂ x)) a =
      deriv (deriv (lossTerm₁ x)) a + deriv (deriv (lossTerm₂ x)) a := by
    rw [hd1_fun]
    exact deriv_add (hasDerivAt_deriv_lossTerm₁ x a).differentiableAt
      (hasDerivAt_deriv_lossTerm₂ x a).differentiableAt
  rw [hsum, hd1, hd2]
  ring

/-- Simplified exact second-order Taylor expansion at `a = 0`. -/
theorem taylorWithinEval_lossSum_two_zero (x z : ℝ) :
    taylorWithinEval (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) 2 Set.univ 0 z =
      spofAlpha1 + spofAlpha2 x * z + (1 / 8 : ℝ) * z ^ 2 := by
  rw [taylorWithinEval_lossSum_two, spofAlpha1_def, spofAlpha2_apply]
  norm_num

/-- Simplified formula for `daUserLossTaylor2` at `a = 0`. -/
theorem daUserLossTaylor2_zero {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) :
    daUserLossTaylor2 W W_hat x 0 j =
      (n : ℝ) * spofAlpha1 +
        ∑ i : Fin n, (spofAlpha2 (x j i) * daLogit W W_hat x j i +
          (1 / 8 : ℝ) * (daLogit W W_hat x j i) ^ 2) := by
  rw [daUserLossTaylor2_def]
  simp_rw [taylorWithinEval_lossTerm₁_add_lossTerm₂, taylorWithinEval_lossSum_two_zero,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Erratum 1 counterexample (`x = 0`, `z = 1`, `a = 0`): the paper's `spofAlpha3 0 * 1 ^ 2`
(`-1/4`) differs both from the true second-order Taylor quadratic term (`1/8`) and from the
half-scaled formula `(x / 4 - 1 / 8) * z ^ 2` (`-1/8`). -/
theorem erratum_quadratic_half_dropped :
    spofAlpha3 0 * (1 : ℝ) ^ 2 ≠
      (1 / 2 * deriv (deriv (fun t ↦ lossTerm₁ 0 t + lossTerm₂ 0 t)) 0) * (1 : ℝ) ^ 2 ∧
      spofAlpha3 0 * (1 : ℝ) ^ 2 ≠ ((0 : ℝ) / 4 - 1 / 8) * (1 : ℝ) ^ 2 := by
  have hd2 : deriv (deriv (fun t ↦ lossTerm₁ 0 t + lossTerm₂ 0 t)) 0 = 1 / 4 := by
    have hfun : (fun t ↦ lossTerm₁ 0 t + lossTerm₂ 0 t) =
        lossTerm₁ 0 + lossTerm₂ 0 := rfl
    have hd1 : deriv (lossTerm₁ 0 + lossTerm₂ 0) = deriv (lossTerm₁ 0) + deriv (lossTerm₂ 0) := by
      ext b
      exact deriv_add (hasDerivAt_lossTerm₁ 0 b).differentiableAt
        (hasDerivAt_lossTerm₂ 0 b).differentiableAt
    rw [hfun, hd1, deriv_add (hasDerivAt_deriv_lossTerm₁ 0 0).differentiableAt
      (hasDerivAt_deriv_lossTerm₂ 0 0).differentiableAt,
      deriv_deriv_lossTerm₁, deriv_deriv_lossTerm₂]
    norm_num
  rw [spofAlpha3_apply, hd2]
  constructor <;> norm_num

/-- User-loss Erratum 1 witness: there exist a normalized dataset `D` and weights `W, W_hat`
(`m = n = l = 1`) for which `spofApproxLossZero W W_hat D 0 ≠ daUserLossTaylor2 W W_hat D 0 0`. -/
theorem erratum_spofApproxLossZero_ne_daUserLossTaylor2 :
    ∃ (D : Fin 1 → Fin 1 → ℝ) (W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (W_hat : Matrix (Fin (1 * 1)) (Fin 1) ℝ),
      IsNormalizedDataset D ∧
      spofApproxLossZero W W_hat D 0 ≠ daUserLossTaylor2 W W_hat D 0 0 := by
  let D : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 0
  let W_hat : Matrix (Fin (1 * 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  have hD : IsNormalizedDataset D :=
    (isNormalizedDataset_iff D).mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hlogit : daLogit W W_hat D 0 0 = 1 := by
    rw [daLogit_def]
    simp [W, W_hat, D, daHidden_eq_sigmoid_sum, Real.sigmoid_zero]
  refine ⟨D, W, W_hat, hD, ?_⟩
  rw [spofApproxLossZero_def, daUserLossTaylor2_zero]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hlogit, D,
    spofAlpha3_apply]
  norm_num

end TaylorApprox

/-! ### Taylor remainder bound, Erratum 2, and sharp global bound -/

section TaylorRemainder

/-- Tail of the exponential series starting at index `3`. -/
lemma tsum_pow_div_factorial_add_three (δ : ℝ) :
    Summable (fun r : ℕ ↦ δ ^ (r + 3) / ((r + 3).factorial : ℝ)) ∧
      ∑' r : ℕ, δ ^ (r + 3) / ((r + 3).factorial : ℝ) =
        Real.exp δ - 1 - δ - δ ^ 2 / 2 := by
  have hfin : ∑ r ∈ Finset.range 3, δ ^ r / (r.factorial : ℝ) = 1 + δ + δ ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hexp : HasSum (fun r : ℕ ↦ δ ^ r / (r.factorial : ℝ))
      ((Real.exp δ - (1 + δ + δ ^ 2 / 2)) +
        ∑ r ∈ Finset.range 3, δ ^ r / (r.factorial : ℝ)) := by
    rw [hfin, sub_add_cancel]
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp δ
  have hshift := (hasSum_nat_add_iff 3).mpr hexp
  refine ⟨hshift.summable, ?_⟩
  rw [hshift.tsum_eq]
  ring

/-- Abstract Appendix A Taylor remainder bound: if `|c i k r| ≤ G` for `r ≥ 3` and
`|z i - a| ≤ δ` (`n ≥ 1`, `G > 0`, `δ > 0`), then the averaged remainder series is bounded by
`2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2)` and tends to `0` as `δ → 0⁺`. -/
theorem taylorRemainder_series_bound {n : ℕ} (hn : 0 < n) {G δ a : ℝ} (hG : 0 < G)
    (hδ : 0 < δ) (c : Fin n → Fin 2 → ℕ → ℝ) (z : Fin n → ℝ)
    (hc : ∀ i k r, 3 ≤ r → |c i k r| ≤ G) (hz : ∀ i, |z i - a| ≤ δ) :
    (∀ i k, Summable (fun r : ℕ ↦
      (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3))) ∧
    0 < 2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2) ∧
    |(n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin 2, ∑' r : ℕ,
      (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)| ≤
      2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2) ∧
    Tendsto (fun t : ℝ ↦ 2 * G * (Real.exp t - 1 - t - t ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
  have htail := tsum_pow_div_factorial_add_three δ
  have hpos_bound : 0 < 2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2) := by
    have hpos_tail : 0 < Real.exp δ - 1 - δ - δ ^ 2 / 2 := by
      rw [← htail.2]
      have hle0 : δ ^ 3 / 6 ≤ ∑' r : ℕ, δ ^ (r + 3) / ((r + 3).factorial : ℝ) := by
        have hterm0 : δ ^ 3 / 6 = δ ^ (0 + 3) / (((0 + 3).factorial : ℕ) : ℝ) := by norm_num
        rw [hterm0]
        exact htail.1.le_tsum 0 fun r _ ↦ by positivity
      have h0 : 0 < δ ^ 3 / 6 := by positivity
      linarith
    exact mul_pos (mul_pos zero_lt_two hG) hpos_tail
  have hsum : ∀ i k, Summable (fun r : ℕ ↦
      (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)) := by
    intro i k
    refine Summable.of_norm_bounded (htail.1.mul_left G) fun r ↦ ?_
    have hfact : |((r + 3).factorial : ℝ)| = ((r + 3).factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfact]
    have hc_le : |c i k (r + 3)| ≤ G := hc i k (r + 3) (Nat.le_add_left 3 r)
    have hz_pow : |z i - a| ^ (r + 3) ≤ δ ^ (r + 3) :=
      pow_le_pow_left₀ (abs_nonneg _) (hz i) (r + 3)
    calc
      |c i k (r + 3)| / ((r + 3).factorial : ℝ) * |z i - a| ^ (r + 3)
          ≤ G / ((r + 3).factorial : ℝ) * δ ^ (r + 3) := by gcongr
      _ = G * (δ ^ (r + 3) / ((r + 3).factorial : ℝ)) := by ring
  have hterm : ∀ i k,
      |∑' r : ℕ, (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)| ≤
      G * (Real.exp δ - 1 - δ - δ ^ 2 / 2) := by
    intro i k
    have hnorm : ‖∑' r : ℕ, (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)‖ ≤
        ∑' r : ℕ, ‖(c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)‖ :=
      norm_tsum_le_tsum_norm (hsum i k).norm
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hle_tsum :
        ∑' r : ℕ, ‖(c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)‖ ≤
          ∑' r : ℕ, G * (δ ^ (r + 3) / ((r + 3).factorial : ℝ)) := by
      refine Summable.tsum_le_tsum (fun r ↦ ?_) (hsum i k).norm (htail.1.mul_left G)
      have hfact : |((r + 3).factorial : ℝ)| = ((r + 3).factorial : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfact]
      have hc_le : |c i k (r + 3)| ≤ G := hc i k (r + 3) (Nat.le_add_left 3 r)
      have hz_pow : |z i - a| ^ (r + 3) ≤ δ ^ (r + 3) :=
        pow_le_pow_left₀ (abs_nonneg _) (hz i) (r + 3)
      calc
        |c i k (r + 3)| / ((r + 3).factorial : ℝ) * |z i - a| ^ (r + 3)
            ≤ G / ((r + 3).factorial : ℝ) * δ ^ (r + 3) := by gcongr
        _ = G * (δ ^ (r + 3) / ((r + 3).factorial : ℝ)) := by ring
    rw [tsum_mul_left, htail.2] at hle_tsum
    exact hle_tsum
  have hbound : |(n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin 2, ∑' r : ℕ,
      (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)| ≤
      2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have hsum_le : |∑ i : Fin n, ∑ k : Fin 2, ∑' r : ℕ,
        (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)| ≤
        (n : ℝ) * (2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2)) := by
      calc
        |∑ i : Fin n, ∑ k : Fin 2, ∑' r : ℕ,
            (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)|
            ≤ ∑ i : Fin n, |∑ k : Fin 2, ∑' r : ℕ,
              (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ k : Fin 2, |∑' r : ℕ,
              (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ∑ _k : Fin 2, G * (Real.exp δ - 1 - δ - δ ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hterm i k
        _ = (n : ℝ) * (2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    calc
      (n : ℝ)⁻¹ * |∑ i : Fin n, ∑ k : Fin 2, ∑' r : ℕ,
          (c i k (r + 3) / ((r + 3).factorial : ℝ)) * (z i - a) ^ (r + 3)|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = 2 * G * (Real.exp δ - 1 - δ - δ ^ 2 / 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have htend : Tendsto (fun t : ℝ ↦ 2 * G * (Real.exp t - 1 - t - t ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ 2 * G * (Real.exp t - 1 - t - t ^ 2 / 2)) := by fun_prop
    convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    norm_num
  exact ⟨hsum, hpos_bound, hbound, htend⟩

/-- Erratum 2 (complex-analytic impossibility): for every `a : ℝ`, the sequence of derivatives
`iteratedDeriv r (fun z ↦ Real.log (1 + Real.exp z)) a` is unbounded for `r ≥ 3`. -/
theorem no_uniform_deriv_bound_logOnePlusExp (a : ℝ) :
    ¬ ∃ G : ℝ, ∀ r : ℕ, 3 ≤ r →
      |iteratedDeriv r (fun z : ℝ ↦ Real.log (1 + Real.exp z)) a| ≤ G := by
  rintro ⟨G, hG⟩
  let g : ℝ → ℝ := fun z ↦ Real.log (1 + Real.exp z)
  let M : ℝ := max (max |G| |iteratedDeriv 0 g a|)
    (max |iteratedDeriv 1 g a| |iteratedDeriv 2 g a|)
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg G) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM : ∀ r : ℕ, |iteratedDeriv r g a| ≤ M := by
    intro r
    match r with
    | 0 => exact le_trans (le_max_right _ _) (le_max_left _ _)
    | 1 => exact le_trans (le_max_left _ _) (le_max_right _ _)
    | 2 => exact le_trans (le_max_right _ _) (le_max_right _ _)
    | r + 3 =>
      have h1 : |iteratedDeriv (r + 3) g a| ≤ G := hG (r + 3) (Nat.le_add_left 3 r)
      exact h1.trans ((le_abs_self G).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
  let c : ℕ → ℂ := fun r ↦ ((iteratedDeriv r g a / (r.factorial : ℝ) : ℝ) : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp_rad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun R ↦ ?_
    have hexp : Summable (fun r : ℕ ↦ M * ((R : ℝ) ^ r / (r.factorial : ℝ))) :=
      (NormedSpace.expSeries_div_hasSum_exp (R : ℝ)).summable.mul_left M
    refine Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (norm_nonneg _) (by positivity))
      (fun r ↦ ?_) hexp
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hcr : ‖c r‖ ≤ M / (r.factorial : ℝ) := by
      have hfact : |(r.factorial : ℝ)| = (r.factorial : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos r))
      simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_div, hfact]
      exact div_le_div_of_nonneg_right (hM r) (Nat.cast_nonneg r.factorial)
    calc
      ‖c r‖ * (R : ℝ) ^ r ≤ (M / (r.factorial : ℝ)) * (R : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = M * ((R : ℝ) ^ r / (r.factorial : ℝ)) := by ring
  let F : ℂ → ℂ := fun z ↦ p.sum (z - (a : ℂ))
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    have h0 : 0 < p.radius := by simp [hp_rad]
    simpa [hp_rad] using p.hasFPowerSeriesOnBall h0
  have hp_an : AnalyticOnNhd ℂ p.sum Set.univ := by
    simpa [Metric.eball_top] using hp_ball.analyticOnNhd
  have hF_an : AnalyticOnNhd ℂ F Set.univ := by
    intro z _
    have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - (a : ℂ)) z :=
      analyticAt_id.sub analyticAt_const
    exact (hp_an _ (Set.mem_univ _)).comp hsub
  have hg_an : AnalyticAt ℝ g a := analyticAt_logOnePlusExp a
  have hser := hasFPowerSeriesAt_iff'.mp hg_an.hasFPowerSeriesAt
  obtain ⟨δ, hδ, hsum_real⟩ := Metric.eventually_nhds_iff.mp hser
  have hreal_eq : ∀ t ∈ Set.Ioo (a - δ) (a + δ),
      Complex.exp (F (t : ℂ)) = 1 + Complex.exp (t : ℂ) := by
    intro t ht
    have hdist : dist t a < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ht_sum := hsum_real hdist
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at ht_sum
    have hcomplex_sum : HasSum (fun r : ℕ ↦
        ((t - a : ℝ) : ℂ) ^ r * c r) (g t : ℂ) := by
      simpa [c, Complex.ofReal_pow, Complex.ofReal_mul] using
        Complex.ofRealCLM.hasSum ht_sum
    have hF_sum : HasSum (fun r : ℕ ↦ ((t - a : ℝ) : ℂ) ^ r * c r) (F (t : ℂ)) := by
      have hmem : ((t : ℂ) - (a : ℂ)) ∈ Metric.eball (0 : ℂ) ⊤ := by simp
      have hps := hp_ball.hasSum hmem
      simp only [zero_add] at hps
      dsimp only [F]
      convert hps using 1
      ext r
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.ofReal_sub, mul_comm]
    have hFt : F (t : ℂ) = (g t : ℂ) := hF_sum.unique hcomplex_sum
    rw [hFt, ← Complex.ofReal_exp]
    have hexp_log : Real.exp (g t) = 1 + Real.exp t :=
      Real.exp_log (one_add_exp_pos t)
    rw [hexp_log, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp]
  have hLHS_an : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (F z)) Set.univ := hF_an.cexp
  have hRHS_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 + Complex.exp z) Set.univ :=
    analyticOnNhd_const.add analyticOnNhd_cexp
  have hfreq : ∃ᶠ z in 𝓝[≠] (a : ℂ), Complex.exp (F z) = 1 + Complex.exp z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let t : ℝ := a + min (ε / 2) (δ / 2)
    have hmin : 0 < min (ε / 2) (δ / 2) := lt_min (half_pos hε) (half_pos hδ)
    refine ⟨(t : ℂ), ?_, ⟨hreal_eq t ⟨by dsimp [t]; linarith [min_le_right (ε / 2) (δ / 2)],
      by dsimp [t]; linarith [min_le_right (ε / 2) (δ / 2)]⟩,
      Complex.ofReal_injective.ne (by dsimp [t]; linarith)⟩⟩
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by dsimp [t]; linarith)]
    dsimp [t]
    linarith [min_le_left (ε / 2) (δ / 2)]
  have heqAll := hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an isPreconnected_univ
    (Set.mem_univ (a : ℂ)) hfreq
  have hpi := heqAll (Set.mem_univ ((Real.pi : ℂ) * Complex.I))
  dsimp only at hpi
  rw [Complex.exp_pi_mul_I, add_neg_cancel] at hpi
  exact Complex.exp_ne_zero _ hpi

/-- Appendix A's uniform higher-derivative hypothesis is uninhabitable for `lossTerm₁` and
`lossTerm₂` simultaneously at every `a ∈ ℝ` and every `x ∈ ℝ`
(in particular every `x ∈ [0, 1]`). -/
theorem erratum_appendixA_uniform_deriv_bound_vacuous (a x : ℝ) :
    ¬ ∃ G : ℝ, (∀ r : ℕ, 3 ≤ r → |iteratedDeriv r (lossTerm₁ x) a| ≤ G) ∧
      (∀ r : ℕ, 3 ≤ r → |iteratedDeriv r (lossTerm₂ x) a| ≤ G) := by
  rintro ⟨G, h1, h2⟩
  let g : ℝ → ℝ := fun z ↦ Real.log (1 + Real.exp z)
  by_cases hx : x = 0
  · subst hx
    apply no_uniform_deriv_bound_logOnePlusExp a
    refine ⟨G, fun r hr ↦ ?_⟩
    have hfun : lossTerm₂ 0 = g := by
      ext z
      rw [lossTerm₂_apply]
      ring
    simpa [hfun] using h2 r hr
  · apply no_uniform_deriv_bound_logOnePlusExp (-a)
    refine ⟨G / |x|, fun r hr ↦ ?_⟩
    have hfun : lossTerm₁ x = fun z ↦ x * g (-z) := by
      ext z
      rw [lossTerm₁_apply]
    have hit : iteratedDeriv r (lossTerm₁ x) a = x * ((-1 : ℝ) ^ r * iteratedDeriv r g (-a)) := by
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg r g a, smul_eq_mul]
    have h1r := h1 r hr
    rw [hit, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1r
    exact (le_div_iff₀ (abs_pos.mpr hx)).mpr (by simpa [mul_comm] using h1r)

/-- Exact third derivative of `z ↦ Real.log (1 + Real.exp z)`. -/
lemma iteratedDeriv_three_logOnePlusExp (ξ : ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ Real.log (1 + Real.exp t)) ξ =
      Real.sigmoid ξ * (1 - Real.sigmoid ξ) * (1 - 2 * Real.sigmoid ξ) := by
  rw [Real.iteratedDeriv_succ_log_one_add_exp 2, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, Real.deriv_sigmoid]
  have h1sub : HasDerivAt (fun t ↦ 1 - Real.sigmoid t)
      (-(Real.sigmoid ξ * (1 - Real.sigmoid ξ))) ξ := by
    convert (hasDerivAt_const ξ 1).sub (Real.hasDerivAt_sigmoid ξ) using 1
    ring
  have hs := (Real.hasDerivAt_sigmoid ξ).mul h1sub
  convert hs.deriv using 1
  ring

/-- Sharp global cubic sigmoid bound: `|s * (1 - s) * (1 - 2 * s)| ≤ 1 / (6 * Real.sqrt 3)` for
all `s ∈ [0, 1]`. -/
lemma abs_sigmoid_cubic_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |s * (1 - s) * (1 - 2 * s)| ≤ 1 / (6 * Real.sqrt 3) := by
  have hrhs : 0 < 1 / (6 * Real.sqrt 3) := by positivity
  rw [← abs_of_pos hrhs, ← sq_le_sq]
  let w : ℝ := (2 * s - 1) ^ 2
  have hw0 : 0 ≤ w := sq_nonneg _
  have hw1 : w ≤ 1 := by
    have hbd : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq1 : |2 * s - 1| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
    simpa [w, sq_abs] using hsq1
  have hsq : (s * (1 - s) * (1 - 2 * s)) ^ 2 = w * (1 - w) ^ 2 / 16 := by
    simp only [w]
    ring
  have hdiff : (1 / (6 * Real.sqrt 3)) ^ 2 - (s * (1 - s) * (1 - 2 * s)) ^ 2 =
      ((1 - 3 * w) ^ 2 * (4 - 3 * w)) / (16 * 27) := by
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hsq, div_pow, one_pow, mul_pow]
    rw [hsqrt]
    ring
  have hnonneg : 0 ≤ (1 / (6 * Real.sqrt 3)) ^ 2 - (s * (1 - s) * (1 - 2 * s)) ^ 2 := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  linarith

/-- Sharp global bound on the third derivative of `lossTerm₁ x + lossTerm₂ x`. -/
lemma abs_iteratedDeriv_three_lossSum_le (x ξ : ℝ) :
    |iteratedDeriv 3 (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) ξ| ≤ 1 / (6 * Real.sqrt 3) := by
  have hfun : (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) =
      (fun t ↦ -x * t) + (fun t ↦ Real.log (1 + Real.exp t)) := by
    ext t
    exact lossTerm₁_add_lossTerm₂ x t
  have hlin_cd : ContDiffAt ℝ 3 (fun t ↦ -x * t) ξ := by fun_prop
  have hlog_cd : ContDiffAt ℝ 3 (fun t ↦ Real.log (1 + Real.exp t)) ξ :=
    (analyticAt_logOnePlusExp ξ).contDiffAt
  have hlin_d3 : iteratedDeriv 3 (fun t ↦ -x * t) ξ = 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero]
    have h1 : deriv (fun t ↦ -x * t) = fun _ ↦ -x := by
      ext t
      exact ((hasDerivAt_id t).const_mul (-x)).deriv.trans (mul_one (-x))
    rw [h1]
    simp
  rw [hfun, iteratedDeriv_add hlin_cd hlog_cd, hlin_d3, zero_add,
    iteratedDeriv_three_logOnePlusExp]
  exact abs_sigmoid_cubic_le (Real.sigmoid_nonneg ξ) (Real.sigmoid_le_one ξ)

/-- Sharp global second-order Taylor remainder bound for `lossTerm₁ x + lossTerm₂ x`: for every
`x, a, z, δ : ℝ` with `|z - a| ≤ δ`, the remainder is at most `δ ^ 3 / (36 * Real.sqrt 3)`. -/
theorem abs_sub_taylorWithinEval_lossSum_le (x a z δ : ℝ) (hz : |z - a| ≤ δ) :
    |lossTerm₁ x z + lossTerm₂ x z -
        taylorWithinEval (fun t ↦ lossTerm₁ x t + lossTerm₂ x t) 2 Set.univ a z| ≤
      δ ^ 3 / (36 * Real.sqrt 3) := by
  have hcd : ∀ t ∈ Set.uIcc a z,
      ContDiffAt ℝ (2 + 1) (fun s ↦ lossTerm₁ x s + lossTerm₂ x s) t := by
    intro t _
    exact ((contDiff_lossSum x).of_le le_top).contDiffAt
  have hrem := TauCeti.abs_sub_taylorWithinEval_le hcd
    (fun t _ ↦ abs_iteratedDeriv_three_lossSum_le x t)
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hz
  have hpow : |z - a| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  refine hrem.trans ?_
  have hfact : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [show (2 + 1 : ℕ) = 3 from rfl, hfact]
  calc
    1 / (6 * Real.sqrt 3) * |z - a| ^ 3 / 6
        ≤ 1 / (6 * Real.sqrt 3) * δ ^ 3 / 6 := by gcongr
    _ = δ ^ 3 / (36 * Real.sqrt 3) := by ring

/-- Sharp individual remainder bound for `lossTerm₁ x`. -/
theorem abs_sub_taylorWithinEval_lossTerm₁_le (x a z δ : ℝ) (hz : |z - a| ≤ δ) :
    |lossTerm₁ x z - taylorWithinEval (lossTerm₁ x) 2 Set.univ a z| ≤
      |x| * δ ^ 3 / (36 * Real.sqrt 3) := by
  have hcd : ∀ t ∈ Set.uIcc a z, ContDiffAt ℝ (2 + 1) (lossTerm₁ x) t := fun t _ ↦
    ((contDiff_lossTerm₁ x).of_le le_top).contDiffAt
  have hM : ∀ t ∈ Set.uIoo a z, |iteratedDeriv (2 + 1) (lossTerm₁ x) t| ≤
      |x| / (6 * Real.sqrt 3) := by
    intro t _
    let g : ℝ → ℝ := fun u ↦ Real.log (1 + Real.exp u)
    have hfun : lossTerm₁ x = fun s ↦ x * g (-s) := funext (lossTerm₁_def x)
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg, smul_eq_mul,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      iteratedDeriv_three_logOnePlusExp]
    have hsig := abs_sigmoid_cubic_le (Real.sigmoid_nonneg (-t)) (Real.sigmoid_le_one (-t))
    calc
      |x| * |Real.sigmoid (-t) * (1 - Real.sigmoid (-t)) * (1 - 2 * Real.sigmoid (-t))|
          ≤ |x| * (1 / (6 * Real.sqrt 3)) :=
        mul_le_mul_of_nonneg_left hsig (abs_nonneg x)
      _ = |x| / (6 * Real.sqrt 3) := by ring
  have hrem := TauCeti.abs_sub_taylorWithinEval_le hcd hM
  have hpow : |z - a| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  refine hrem.trans ?_
  have hfact : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [show (2 + 1 : ℕ) = 3 from rfl, hfact]
  calc
    |x| / (6 * Real.sqrt 3) * |z - a| ^ 3 / 6
        ≤ |x| / (6 * Real.sqrt 3) * δ ^ 3 / 6 := by gcongr
    _ = |x| * δ ^ 3 / (36 * Real.sqrt 3) := by ring

/-- Sharp individual remainder bound for `lossTerm₂ x`. -/
theorem abs_sub_taylorWithinEval_lossTerm₂_le (x a z δ : ℝ) (hz : |z - a| ≤ δ) :
    |lossTerm₂ x z - taylorWithinEval (lossTerm₂ x) 2 Set.univ a z| ≤
      |1 - x| * δ ^ 3 / (36 * Real.sqrt 3) := by
  have hcd : ∀ t ∈ Set.uIcc a z, ContDiffAt ℝ (2 + 1) (lossTerm₂ x) t := fun t _ ↦
    ((contDiff_lossTerm₂ x).of_le le_top).contDiffAt
  have hM : ∀ t ∈ Set.uIoo a z, |iteratedDeriv (2 + 1) (lossTerm₂ x) t| ≤
      |1 - x| / (6 * Real.sqrt 3) := by
    intro t _
    have hfun : lossTerm₂ x = fun s ↦ (1 - x) * Real.log (1 + Real.exp s) :=
      funext (lossTerm₂_def x)
    rw [hfun, iteratedDeriv_const_mul_field, abs_mul, iteratedDeriv_three_logOnePlusExp]
    have hsig := abs_sigmoid_cubic_le (Real.sigmoid_nonneg t) (Real.sigmoid_le_one t)
    calc
      |1 - x| * |Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)|
          ≤ |1 - x| * (1 / (6 * Real.sqrt 3)) :=
        mul_le_mul_of_nonneg_left hsig (abs_nonneg _)
      _ = |1 - x| / (6 * Real.sqrt 3) := by ring
  have hrem := TauCeti.abs_sub_taylorWithinEval_le hcd hM
  have hpow : |z - a| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  refine hrem.trans ?_
  have hfact : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [show (2 + 1 : ℕ) = 3 from rfl, hfact]
  calc
    |1 - x| / (6 * Real.sqrt 3) * |z - a| ^ 3 / 6
        ≤ |1 - x| / (6 * Real.sqrt 3) * δ ^ 3 / 6 := by gcongr
    _ = |1 - x| * δ ^ 3 / (36 * Real.sqrt 3) := by ring

/-- Repaired Proposition 1 for the averaged $j$-th user approximation error:
`|(n : ℝ)⁻¹ * (daUserLoss W W_hat x j - daUserLossTaylor2 W W_hat x a j)| ≤ δ ^ 3 / (36 * √3)`. -/
theorem abs_daUserLoss_sub_taylor2_div_n_le {m n l : ℕ} (hn : 0 < n)
    (W : Fin m → Matrix (Fin n) (Fin l) ℝ) (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ)
    (x : Fin m → Fin n → ℝ) (a δ : ℝ) (j : Fin m)
    (hz : ∀ i : Fin n, |daLogit W W_hat x j i - a| ≤ δ) :
    |(n : ℝ)⁻¹ * (daUserLoss W W_hat x j - daUserLossTaylor2 W W_hat x a j)| ≤
      δ ^ 3 / (36 * Real.sqrt 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [daUserLoss_def, daUserLossTaylor2_def, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hn_pos)]
  have hsum : |∑ i : Fin n,
      (lossTerm₁ (x j i) (daLogit W W_hat x j i) + lossTerm₂ (x j i) (daLogit W W_hat x j i) -
        (taylorWithinEval (lossTerm₁ (x j i)) 2 Set.univ a (daLogit W W_hat x j i) +
          taylorWithinEval (lossTerm₂ (x j i)) 2 Set.univ a (daLogit W W_hat x j i)))| ≤
      (n : ℝ) * (δ ^ 3 / (36 * Real.sqrt 3)) := by
    calc
      |∑ i : Fin n,
          (lossTerm₁ (x j i) (daLogit W W_hat x j i) +
              lossTerm₂ (x j i) (daLogit W W_hat x j i) -
            (taylorWithinEval (lossTerm₁ (x j i)) 2 Set.univ a (daLogit W W_hat x j i) +
              taylorWithinEval (lossTerm₂ (x j i)) 2 Set.univ a (daLogit W W_hat x j i)))|
          ≤ ∑ i : Fin n,
            |lossTerm₁ (x j i) (daLogit W W_hat x j i) +
                lossTerm₂ (x j i) (daLogit W W_hat x j i) -
              (taylorWithinEval (lossTerm₁ (x j i)) 2 Set.univ a (daLogit W W_hat x j i) +
                taylorWithinEval (lossTerm₂ (x j i)) 2 Set.univ a (daLogit W W_hat x j i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (δ ^ 3 / (36 * Real.sqrt 3)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [taylorWithinEval_lossTerm₁_add_lossTerm₂]
        exact abs_sub_taylorWithinEval_lossSum_le (x j i) a (daLogit W W_hat x j i) δ (hz i)
      _ = (n : ℝ) * (δ ^ 3 / (36 * Real.sqrt 3)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (n : ℝ)⁻¹ * |∑ i : Fin n, _| ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (δ ^ 3 / (36 * Real.sqrt 3))) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = δ ^ 3 / (36 * Real.sqrt 3) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- The sharp cubic remainder bound tends to `0` as `δ → 0⁺`. -/
lemma tendsto_cubic_remainder_bound :
    Tendsto (fun δ : ℝ ↦ δ ^ 3 / (36 * Real.sqrt 3)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun δ : ℝ ↦ δ ^ 3 / (36 * Real.sqrt 3)) := by fun_prop
  convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  norm_num

end TaylorRemainder

/-! ### Noiseless SPOF sensitivity and differential privacy -/

section NoiselessSPOF

/-- The $n$-dimensional noiseless SPOF query `f(D)_i = α_{j,i,2} + α_{j,i,3}` for user `j`. -/
noncomputable def spofQuery {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  spofAlpha2 (D j i) + spofAlpha3 (D j i)

/-- Unfolding formula for `spofQuery`. -/
lemma spofQuery_def {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) :
    spofQuery j D = fun i ↦ spofAlpha2 (D j i) + spofAlpha3 (D j i) := by rfl

/-- Evaluation lemma for `spofQuery`. -/
@[simp] lemma spofQuery_apply {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) (i : Fin n) :
    spofQuery j D i = spofAlpha2 (D j i) + spofAlpha3 (D j i) := by rfl

/-- Algebraic simplification `spofQuery j D i = 1 / 4 - D j i / 2`. -/
lemma spofQuery_eq_quarter_sub_half {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ)
    (i : Fin n) : spofQuery j D i = 1 / 4 - D j i / 2 := by
  rw [spofQuery_apply, spofAlpha2_apply, spofAlpha3_apply]
  ring

/-- Pairwise $\ell_1$-difference of `spofQuery j` over normalized datasets is bounded by `n / 2`
and hence by `spofSensitivityBound n` (`3 * n / 2`). -/
theorem spofQuery_l1_diff_le {m n : ℕ} (j : Fin m) {D D' : Fin m → Fin n → ℝ}
    (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D') :
    ∑ i : Fin n, |spofQuery j D i - spofQuery j D' i| ≤ (n : ℝ) / 2 ∧
      ∑ i : Fin n, |spofQuery j D i - spofQuery j D' i| ≤ spofSensitivityBound n := by
  have hcoord : ∀ i : Fin n, |spofQuery j D i - spofQuery j D' i| ≤ 1 / 2 := by
    intro i
    rw [spofQuery_eq_quarter_sub_half, spofQuery_eq_quarter_sub_half]
    have hd := (isNormalizedDataset_iff D).mp hD j i
    have hd' := (isNormalizedDataset_iff D').mp hD' j i
    have hdiff : |(1 / 4 - D j i / 2) - (1 / 4 - D' j i / 2)| = |(D' j i - D j i) / 2| := by
      congr 1; ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have habs : |D' j i - D j i| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hd.2, hd'.1], by linarith [hd.1, hd'.2]⟩
    linarith
  have h1 : ∑ i : Fin n, |spofQuery j D i - spofQuery j D' i| ≤ (n : ℝ) / 2 := by
    calc
      ∑ i : Fin n, |spofQuery j D i - spofQuery j D' i| ≤ ∑ _i : Fin n, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : (n : ℝ) / 2 ≤ spofSensitivityBound n := by
    rw [spofSensitivityBound_apply]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨h1, h1.trans h2⟩

/-- Global $\ell_1$-sensitivity bound for `spofQuery j`. -/
theorem spofQuery_l1_sensitivity_le {m n : ℕ} (j : Fin m) :
    l1Sensitivity (spofQuery (n := n) j) ≤ (n : ℝ) / 2 ∧
      l1Sensitivity (spofQuery (n := n) j) ≤ spofSensitivityBound n := by
  refine ⟨l1Sensitivity_le (by positivity) fun D D' hD hD' _ ↦
      (spofQuery_l1_diff_le j hD hD').1,
    l1Sensitivity_le (by rw [spofSensitivityBound_apply]; positivity) fun D D' hD hD' _ ↦
      (spofQuery_l1_diff_le j hD hD').2⟩

/-- Appendix B.I bound: for any normalized dataset `D`,
`2 * ∑ i, (|spofAlpha2 (D j i)| + |spofAlpha3 (D j i)|) ≤ spofSensitivityBound n`. -/
theorem spof_eq_fm_bound {m n : ℕ} (j : Fin m) {D : Fin m → Fin n → ℝ}
    (hD : IsNormalizedDataset D) :
    2 * ∑ i : Fin n, (|spofAlpha2 (D j i)| + |spofAlpha3 (D j i)|) ≤
      spofSensitivityBound n := by
  have hcoord : ∀ i : Fin n, |spofAlpha2 (D j i)| + |spofAlpha3 (D j i)| ≤ 3 / 4 := by
    intro i
    have hd := (isNormalizedDataset_iff D).mp hD j i
    rw [spofAlpha2_apply, spofAlpha3_apply]
    have ha3 : |D j i / 2 - 1 / 4| = |1 / 2 - D j i| / 2 := by
      have hrewrite : D j i / 2 - 1 / 4 = -(1 / 2 - D j i) / 2 := by ring
      rw [hrewrite, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have habs : |1 / 2 - D j i| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
    linarith [ha3, habs]
  have hsum : ∑ i : Fin n, (|spofAlpha2 (D j i)| + |spofAlpha3 (D j i)|) ≤
      (n : ℝ) * (3 / 4) := by
    calc
      ∑ i : Fin n, (|spofAlpha2 (D j i)| + |spofAlpha3 (D j i)|)
          ≤ ∑ _i : Fin n, (3 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (3 / 4) := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [spofSensitivityBound_apply]
  linarith

/-- Sharpness of `spof_eq_fm_bound`: the upper bound `3 * n / 2` is attained at `D = 0`. -/
theorem spof_eq_fm_bound_sharp {m n : ℕ} (j : Fin m) :
    2 * ∑ i : Fin n, (|spofAlpha2 ((0 : Fin m → Fin n → ℝ) j i)| +
        |spofAlpha3 ((0 : Fin m → Fin n → ℝ) j i)|) =
      spofSensitivityBound n := by
  rw [spofSensitivityBound_apply]
  simp only [Pi.zero_apply, spofAlpha2_apply, spofAlpha3_apply, sub_zero, zero_div, zero_sub]
  norm_num
  ring

/-- Proposition 2 (PDF-ratio form): perturbing `spofQuery j` with Laplace noise of scale
`spofSensitivityBound n / ε` satisfies `HasPDFRatioDP ... ε`. -/
theorem prop_spof_pdf_ratio {m n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (j : Fin m) :
    HasPDFRatioDP
      (fun D q ↦ laplaceVecPDF (spofQuery (n := n) j D) (spofSensitivityBound n / ε) q) ε :=
  hasPDFRatioDP_laplaceVecPDF (spofSensitivityBound_pos hn) hε fun _ _ hD hD' _ ↦
    (spofQuery_l1_diff_le j hD hD').2

/-- Explicit density-ratio quotient inequality for Proposition 2. -/
theorem prop_spof_pdf_div_le_exp {m n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (j : Fin m)
    {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D')
    (hAdj : HammingDistOne D D') (q : Fin n → ℝ) :
    laplaceVecPDF (spofQuery j D) (spofSensitivityBound n / ε) q /
        laplaceVecPDF (spofQuery j D') (spofSensitivityBound n / ε) q ≤
      Real.exp ε :=
  (prop_spof_pdf_ratio hn hε j).div_le_exp hD hD' hAdj q
    (laplaceVecPDF_pos _ (div_pos (spofSensitivityBound_pos hn) hε) q)

/-- Proposition 2 (measure-theoretic $\varepsilon$-DP): the product Laplace mechanism for
`spofQuery j` with scale `spofSensitivityBound n / ε` is `(ε, 0)`-differentially private. -/
theorem prop_spof_isDifferentiallyPrivate {m n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (j : Fin m) :
    IsDifferentiallyPrivate
      (laplaceVecMechanism (spofQuery (n := n) j) (spofSensitivityBound n / ε)) ε 0 :=
  isDifferentiallyPrivate_laplaceVecMechanism (spofSensitivityBound_pos hn) hε
    fun _ _ hD hD' _ ↦ (spofQuery_l1_diff_le j hD hD').2

end NoiselessSPOF

/-! ### Erratum 3: Algorithm 1 Step 5 $\sqrt{2}$ divisor fails $\varepsilon$-DP -/

section Erratum3

/-- The $2n$-dimensional coefficient vector `(α_{j,i,2}, α_{j,i,3})_{i=1..n}` perturbed in
Algorithm 1 Step 5 when `c_j = 0`. -/
noncomputable def spofCoeffVec {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) :
    Fin (n + n) → ℝ :=
  Fin.append (fun i ↦ spofAlpha2 (D j i)) (fun i ↦ spofAlpha3 (D j i))

/-- Unfolding formula for `spofCoeffVec`. -/
lemma spofCoeffVec_def {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) :
    spofCoeffVec j D =
      Fin.append (fun i ↦ spofAlpha2 (D j i)) (fun i ↦ spofAlpha3 (D j i)) := by rfl

/-- Left-block evaluation of `spofCoeffVec`. -/
@[simp] lemma spofCoeffVec_castAdd {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) (i : Fin n) :
    spofCoeffVec j D (Fin.castAdd n i) = spofAlpha2 (D j i) :=
  Fin.append_left _ _ i

/-- Right-block evaluation of `spofCoeffVec` at `Fin.addNat i n`. -/
@[simp] lemma spofCoeffVec_addNat {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) (i : Fin n) :
    spofCoeffVec j D (Fin.addNat i n) = spofAlpha3 (D j i) := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right _ _ i

/-- Right-block evaluation of `spofCoeffVec` at `Fin.natAdd n i`. -/
lemma spofCoeffVec_natAdd {m n : ℕ} (j : Fin m) (D : Fin m → Fin n → ℝ) (i : Fin n) :
    spofCoeffVec j D (Fin.natAdd n i) = spofAlpha3 (D j i) :=
  Fin.append_right _ _ i

private lemma erratum3_witness_datasets {m n : ℕ} (hn : 0 < n) (j : Fin m) :
    let D : Fin m → Fin n → ℝ := fun _ _ ↦ 0
    let D' : Fin m → Fin n → ℝ := Function.update D j (fun _ ↦ 1)
    IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧ HammingDistOne D D' := by
  intro D D'
  have hD : IsNormalizedDataset D :=
    (isNormalizedDataset_iff D).mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hD' : IsNormalizedDataset D' := by
    rw [isNormalizedDataset_iff]
    intro r i
    by_cases hr : r = j
    · subst hr; simp [D']
    · simp [D', hr, D]
  have hAdj : HammingDistOne D D' := by
    rw [InformationTheory.hammingDistOne_iff]
    refine ⟨j, ?_, fun r hr ↦ by simp [D', hr]⟩
    intro hEq
    let i0 : Fin n := ⟨0, hn⟩
    have h0 := congrFun hEq i0
    simp [D, D'] at h0
  exact ⟨hD, hD', hAdj⟩

/-- Erratum 3 witness: for every `n ≥ 1`, `ε > 0`, and user `j`, perturbing the $2n$-dimensional
coefficient vector `spofCoeffVec j D` with scale `spofSensitivityBound n / (Real.sqrt 2 * ε)`
produces adjacent normalized datasets whose PDF ratio equals `exp (sqrt 2 * ε) > exp ε`. -/
theorem alg1_sqrt2_factor_pdf_ratio {m n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (j : Fin m) :
    ∃ (D D' : Fin m → Fin n → ℝ) (q : Fin (n + n) → ℝ),
      IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧ HammingDistOne D D' ∧
      laplaceVecPDF (spofCoeffVec (n := n) j D)
          (spofSensitivityBound n / (Real.sqrt 2 * ε)) q /
        laplaceVecPDF (spofCoeffVec (n := n) j D')
          (spofSensitivityBound n / (Real.sqrt 2 * ε)) q = Real.exp (Real.sqrt 2 * ε) ∧
      Real.exp ε < Real.exp (Real.sqrt 2 * ε) := by
  let D : Fin m → Fin n → ℝ := fun _ _ ↦ 0
  let D' : Fin m → Fin n → ℝ := Function.update D j (fun _ ↦ 1)
  obtain ⟨hD, hD', hAdj⟩ := erratum3_witness_datasets hn j
  let q : Fin (n + n) → ℝ := spofCoeffVec j D
  let d : ℝ := spofSensitivityBound n / (Real.sqrt 2 * ε)
  have hd : 0 < d := div_pos (spofSensitivityBound_pos hn) (mul_pos (by positivity) hε)
  have hdiv : laplaceVecPDF (spofCoeffVec j D) d q / laplaceVecPDF (spofCoeffVec j D') d q =
      Real.exp (Real.sqrt 2 * ε) := by
    rw [laplaceVecPDF_div_eq_exp _ _ hd q]
    congr 1
    have hsum_eq : ∑ r : Fin (n + n), (|q r - spofCoeffVec j D' r| - |q r - spofCoeffVec j D r|) =
        spofSensitivityBound n := by
      simp only [q, sub_self, abs_zero, sub_zero, Fin.sum_univ_add,
        spofCoeffVec_castAdd, spofCoeffVec_natAdd]
      have hL : ∑ i : Fin n, |spofAlpha2 (D j i) - spofAlpha2 (D' j i)| = (n : ℝ) := by
        have hterm : ∀ i : Fin n, |spofAlpha2 (D j i) - spofAlpha2 (D' j i)| = 1 := by
          intro i
          simp only [D, D', Function.update_self, spofAlpha2_apply]
          norm_num
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      have hR : ∑ i : Fin n, |spofAlpha3 (D j i) - spofAlpha3 (D' j i)| = (n : ℝ) / 2 := by
        have hterm : ∀ i : Fin n, |spofAlpha3 (D j i) - spofAlpha3 (D' j i)| = 1 / 2 := by
          intro i
          simp only [D, D', Function.update_self, spofAlpha3_apply]
          norm_num
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hL, hR, spofSensitivityBound_apply]
      ring
    rw [← Finset.sum_div, hsum_eq]
    have hΔne : spofSensitivityBound n ≠ 0 := (spofSensitivityBound_pos hn).ne'
    dsimp [d]
    field_simp [hΔne, hε.ne']
  have hexp_lt : Real.exp ε < Real.exp (Real.sqrt 2 * ε) := by
    rw [Real.exp_lt_exp]
    have hsqrt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    nlinarith
  exact ⟨D, D', q, hD, hD', hAdj, hdiv, hexp_lt⟩

/-- Erratum 3 (PDF-ratio refutation): perturbing `spofCoeffVec j` with scale
`spofSensitivityBound n / (Real.sqrt 2 * ε)` fails `HasPDFRatioDP ... ε` for every `n ≥ 1` and
`ε > 0`. -/
theorem alg1_sqrt2_factor_fails_dp {m n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (j : Fin m) :
    ¬ HasPDFRatioDP
      (fun D q ↦ laplaceVecPDF (spofCoeffVec (n := n) j D)
        (spofSensitivityBound n / (Real.sqrt 2 * ε)) q) ε := by
  intro hDP
  obtain ⟨D, D', q, hD, hD', hAdj, hdiv, hlt⟩ := alg1_sqrt2_factor_pdf_ratio hn hε j
  have hd : 0 < spofSensitivityBound n / (Real.sqrt 2 * ε) :=
    div_pos (spofSensitivityBound_pos hn) (mul_pos (by positivity) hε)
  have hle := hDP.div_le_exp hD hD' hAdj q (laplaceVecPDF_pos _ hd q)
  linarith

/-- Erratum 3 (measure-theoretic refutation): the product Laplace mechanism for `spofCoeffVec j`
with scale `spofSensitivityBound n / (Real.sqrt 2 * ε)` fails `(ε, 0)`-differential privacy for
every `n ≥ 1` and `ε > 0`. -/
theorem alg1_sqrt2_factor_fails_isDifferentiallyPrivate {m n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (j : Fin m) :
    ¬ IsDifferentiallyPrivate
      (laplaceVecMechanism (spofCoeffVec (n := n) j)
        (spofSensitivityBound n / (Real.sqrt 2 * ε))) ε 0 := by
  intro hDP
  let D₀ : Fin m → Fin n → ℝ := fun _ _ ↦ 0
  let D₀' : Fin m → Fin n → ℝ := Function.update D₀ j (fun _ ↦ 1)
  have hD₀ : IsNormalizedDataset D₀ :=
    (isNormalizedDataset_iff D₀).mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hD₀' : IsNormalizedDataset D₀' := by
    rw [isNormalizedDataset_iff]
    intro r i
    by_cases hr : r = j
    · subst hr; simp [D₀']
    · simp [D₀', hr, D₀]
  let D : Fin m → NormalizedUserVec n := fun r ↦ ⟨D₀ r, (isNormalizedDataset_iff D₀).mp hD₀ r⟩
  let D' : Fin m → NormalizedUserVec n := fun r ↦ ⟨D₀' r, (isNormalizedDataset_iff D₀').mp hD₀' r⟩
  have hAdj : AdjacentDatasets D D' := by
    rw [InformationTheory.adjacentDatasets_iff]
    refine ⟨j, ?_⟩
    intro r hr
    ext i
    simp [D, D', D₀', hr]
  let Scoord : Fin (n + n) → Set ℝ :=
    Fin.append (fun _ ↦ Set.Ioi (1 / 2 : ℝ)) (fun _ ↦ Set.Iic (-1 / 4 : ℝ))
  have hS_cast : ∀ i : Fin n, Scoord (Fin.castAdd n i) = Set.Ioi (1 / 2 : ℝ) :=
    fun i ↦ Fin.append_left _ _ i
  have hS_nat : ∀ i : Fin n, Scoord (Fin.natAdd n i) = Set.Iic (-1 / 4 : ℝ) :=
    fun i ↦ Fin.append_right _ _ i
  let E : Set (Fin (n + n) → ℝ) := Set.univ.pi Scoord
  have hEm : MeasurableSet E := by
    refine MeasurableSet.univ_pi fun r ↦ ?_
    cases r using Fin.addCases with
    | left i =>
      rw [hS_cast i]
      exact measurableSet_Ioi
    | right i =>
      rw [hS_nat i]
      exact measurableSet_Iic
  have hInd := ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP D D' hAdj)
    |>.approxIndistinguishableReal hEm
  let d : ℝ := spofSensitivityBound n / (Real.sqrt 2 * ε)
  have hd : 0 < d := div_pos (spofSensitivityBound_pos hn) (mul_pos (by positivity) hε)
  have hpi : ∀ μ : Fin (n + n) → ℝ,
      (laplacePiMeasure μ d).real E =
        ∏ r : Fin (n + n), (TauCeti.Probability.laplaceMeasure (μ r) d).real (Scoord r) := by
    intro μ
    have _ : ∀ r, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ r) d) :=
      fun r ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hd (μ r)
    rw [measureReal_def, InformationTheory.laplacePiMeasure_pi, ENNReal.toReal_prod]
    rfl
  have hD_val : (laplaceVecMechanism (spofCoeffVec j) d D).real E = (1 / 2 : ℝ) ^ (n + n) := by
    rw [laplaceVecMechanism_apply, hpi]
    have hnorm : normalizedToRealDataset D = D₀ := by ext r i; simp [D]
    rw [hnorm, Fin.prod_univ_add]
    have hL : ∏ i : Fin n,
        (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀ (Fin.castAdd n i)) d).real
          (Scoord (Fin.castAdd n i)) = (1 / 2 : ℝ) ^ n := by
      have hterm : ∀ i : Fin n,
          (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀ (Fin.castAdd n i)) d).real
            (Scoord (Fin.castAdd n i)) = 1 / 2 := by
        intro i
        rw [spofCoeffVec_castAdd, hS_cast]
        have hm : spofAlpha2 (D₀ j i) = (1 / 2 : ℝ) := by simp [D₀, spofAlpha2_apply]
        rw [hm, TauCeti.Probability.measureReal_Ioi_laplaceMeasure hd le_rfl]
        simp
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR : ∏ i : Fin n,
        (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀ (Fin.natAdd n i)) d).real
          (Scoord (Fin.natAdd n i)) = (1 / 2 : ℝ) ^ n := by
      have hterm : ∀ i : Fin n,
          (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀ (Fin.natAdd n i)) d).real
            (Scoord (Fin.natAdd n i)) = 1 / 2 := by
        intro i
        rw [spofCoeffVec_natAdd, hS_nat]
        have hm : spofAlpha3 (D₀ j i) = (-1 / 4 : ℝ) := by
          simp only [D₀, spofAlpha3_apply]
          norm_num
        rw [hm, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hd le_rfl]
        simp
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hL, hR, ← pow_add]
  have hD'_val : (laplaceVecMechanism (spofCoeffVec j) d D').real E =
      (1 / 2 : ℝ) ^ (n + n) * Real.exp (-(Real.sqrt 2 * ε)) := by
    rw [laplaceVecMechanism_apply, hpi]
    have hnorm : normalizedToRealDataset D' = D₀' := by ext r i; simp [D']
    rw [hnorm, Fin.prod_univ_add]
    have hL : ∏ i : Fin n,
        (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀' (Fin.castAdd n i)) d).real
          (Scoord (Fin.castAdd n i)) = (1 / 2 * Real.exp (-(1 : ℝ) / d)) ^ n := by
      have hterm : ∀ i : Fin n,
          (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀' (Fin.castAdd n i)) d).real
            (Scoord (Fin.castAdd n i)) = 1 / 2 * Real.exp (-(1 : ℝ) / d) := by
        intro i
        rw [spofCoeffVec_castAdd, hS_cast]
        have hm : spofAlpha2 (D₀' j i) = (-1 / 2 : ℝ) := by
          simp only [D₀', Function.update_self, spofAlpha2_apply]
          norm_num
        rw [hm, TauCeti.Probability.measureReal_Ioi_laplaceMeasure hd (by norm_num)]
        ring
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR : ∏ i : Fin n,
        (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀' (Fin.natAdd n i)) d).real
          (Scoord (Fin.natAdd n i)) = (1 / 2 * Real.exp (-(1 / 2 : ℝ) / d)) ^ n := by
      have hterm : ∀ i : Fin n,
          (TauCeti.Probability.laplaceMeasure (spofCoeffVec j D₀' (Fin.natAdd n i)) d).real
            (Scoord (Fin.natAdd n i)) = 1 / 2 * Real.exp (-(1 / 2 : ℝ) / d) := by
        intro i
        rw [spofCoeffVec_natAdd, hS_nat]
        have hm : spofAlpha3 (D₀' j i) = (1 / 4 : ℝ) := by
          simp only [D₀', Function.update_self, spofAlpha3_apply]
          norm_num
        rw [hm, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hd (by norm_num)]
        ring
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hL, hR, mul_pow, mul_pow]
    have hexp_eq : Real.exp (-(1 : ℝ) / d) ^ n * Real.exp (-(1 / 2 : ℝ) / d) ^ n =
        Real.exp (-(Real.sqrt 2 * ε)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hΔne : spofSensitivityBound n ≠ 0 := (spofSensitivityBound_pos hn).ne'
      have hcomb : (n : ℝ) * (-(1 : ℝ) / d) + (n : ℝ) * (-(1 / 2 : ℝ) / d) =
          -(spofSensitivityBound n / d) := by
        rw [spofSensitivityBound_apply]
        ring
      rw [hcomb]
      dsimp [d]
      field_simp [hΔne, hε.ne']
    calc
      (1 / 2 : ℝ) ^ n * Real.exp (-(1 : ℝ) / d) ^ n *
          ((1 / 2 : ℝ) ^ n * Real.exp (-(1 / 2 : ℝ) / d) ^ n)
          = ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) *
              (Real.exp (-(1 : ℝ) / d) ^ n * Real.exp (-(1 / 2 : ℝ) / d) ^ n) := by ring
      _ = (1 / 2 : ℝ) ^ (n + n) * Real.exp (-(Real.sqrt 2 * ε)) := by
        rw [← pow_add, hexp_eq]
  have hle := hInd.1
  rw [hD_val, hD'_val, add_zero] at hle
  have hpos_half : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + n) := by positivity
  have hmul : (1 / 2 : ℝ) ^ (n + n) ≤
      (1 / 2 : ℝ) ^ (n + n) * Real.exp (ε - Real.sqrt 2 * ε) := by
    calc
      (1 / 2 : ℝ) ^ (n + n)
          ≤ Real.exp ε * ((1 / 2 : ℝ) ^ (n + n) * Real.exp (-(Real.sqrt 2 * ε))) := hle
      _ = (1 / 2 : ℝ) ^ (n + n) * (Real.exp ε * Real.exp (-(Real.sqrt 2 * ε))) := by ring
      _ = (1 / 2 : ℝ) ^ (n + n) * Real.exp (ε - Real.sqrt 2 * ε) := by
        rw [← Real.exp_add, sub_eq_add_neg]
  have hexp_ge : 1 ≤ Real.exp (ε - Real.sqrt 2 * ε) :=
    (le_mul_iff_one_le_right hpos_half).mp hmul
  have hnonneg : 0 ≤ ε - Real.sqrt 2 * ε := by
    simpa [Real.log_exp] using Real.log_nonneg hexp_ge
  have hsqrt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  nlinarith

end Erratum3

end Papers.arxiv_2508_15523

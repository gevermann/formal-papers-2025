module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.MordellIntegrals
public import Papers.arxiv_2510_21157.ThirdOrderH2
public import Papers.arxiv_2510_21157.ThirdOrderH1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.Sqrt

/-!
# Main Theorems: Zwegers' Modular Transformation and Watson's Formulae

This module assembles the headline results of Garvan–Mukhopadhyay (`arXiv:2510.21157`,
Section 1) from the component-wise Appell–Lerch proofs in `ThirdOrderH0`, `ThirdOrderH1`,
`ThirdOrderH2`, `PeriodIntegrals`, and `MordellIntegrals`.

## Main declarations

* `Papers.arxiv_2510_21157.HVec_neg_one_div`,
  `Papers.arxiv_2510_21157.zwegers_main_theorem`: Theorem 1.3 (`thm:Zwthm`,
  `eq:T-transformation`, `eq:S-transformation`) for $H(\tau) = F(\tau) - G(\tau)$ on
  $\mathbb{H}$.
* `Papers.arxiv_2510_21157.FVec_neg_one_div`,
  `Papers.arxiv_2510_21157.FVec_neg_one_div_mordell`,
  `Papers.arxiv_2510_21157.watson_lemma`: Lemma 1.1 (`lem:watsontrans`) deduced from
  Theorem 1.3, Lemma 1.2, and `periodRVec_eq_watsonMordell`.
* `Papers.arxiv_2510_21157.watson_alpha_transformation`: Watson's $\alpha$-transformation
  (Section 1, line 126) for $\mathrm{Re}(\alpha) > 0$.
* `Papers.arxiv_2510_21157.h1_duplicate_mu_unrepaired_false`,
  `Papers.arxiv_2510_21157.gabints_sqrt_i_unrepaired_false`: erratum counterexamples.

## Source correspondence

Corresponds to Section 1 (line 126, `lem:watsontrans`, `thm:Zwthm`, `eq:T-transformation`,
`eq:S-transformation`), Section 2.1 (`thm:gabints`, line 408), and Section 4.2 (line 1101) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

Documents and refutes two compiled typographical errors in `arXiv:2510.21157`: the printed
denominator $\sqrt{i(z+\tau)}$ in Theorem 2.4 (`thm:gabints`, line 408; refuted by
`gabints_sqrt_i_unrepaired_false`, repaired in `eichlerIntegral_unaryTheta_half_add`) and the
duplicate uncompleted $\mu$ term in the Section 4.2 display for $h_1(\tau)$ (line 1101; refuted
by `h1_duplicate_mu_unrepaired_false`, repaired in `h1_eq_eta_sub_completedMu`). See also
`README.md#formalization-notes`.
-/

public section

open Complex MeasureTheory Filter
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. Theorem 1.3 (`thm:Zwthm`): Vector-Valued Modular Transformations of $H(\tau)$ -/

/-- Theorem 1.3 (`eq:S-transformation`): for $\tau \in \mathbb{H}$,
$$
\frac{1}{\sqrt{-i\tau}}\, H\!\left(-\frac{1}{\tau}\right)
  = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix} H(\tau).
$$ -/
theorem HVec_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) • HVec (-1 / τ) = matS.mulVec (HVec τ) := by
  rw [matS_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, HVec_zero,
      Matrix.cons_val_zero, HVec_one]
    exact h0_neg_one_div hτ
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, HVec_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, HVec_zero]
    exact h1_neg_one_div hτ
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, HVec_two,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination -(h2_neg_one_div hτ)

/-- Theorem 1.3 (`thm:Zwthm`, Zwegers Theorem 3.6): the completed vector-valued function
$H(\tau) = F(\tau) - G(\tau)$ satisfies both the $T$-transformation (`eq:T-transformation`)
and the $S$-transformation (`eq:S-transformation`) on $\mathbb{H}$. -/
theorem zwegers_main_theorem {τ : ℂ} (hτ : 0 < τ.im) :
    HVec (τ + 1) = matT.mulVec (HVec τ) ∧
      (1 / Complex.sqrt (-I * τ)) • HVec (-1 / τ) = matS.mulVec (HVec τ) :=
  ⟨HVec_add_one τ, HVec_neg_one_div hτ⟩

/-! ### 2. Lemma 1.1 (`lem:watsontrans`) and Watson's $\alpha$-Transformation -/

/-- Lemma 1.1 ($S$-transformation in period-integral form): for $\tau \in \mathbb{H}$,
$$
\frac{1}{\sqrt{-i\tau}}\, F\!\left(-\frac{1}{\tau}\right)
  = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & -1 \end{pmatrix} F(\tau) + R(\tau).
$$ -/
theorem FVec_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) • FVec (-1 / τ) = matS.mulVec (FVec τ) + periodRVec τ := by
  have hF : ∀ z : ℂ, FVec z = HVec z + GVec z := fun z ↦ by
    rw [HVec_eq_FVec_sub_GVec]; abel
  rw [hF (-1 / τ), hF τ, smul_add, Matrix.mulVec_add, HVec_neg_one_div hτ, GVec_neg_one_div hτ]
  abel

/-- Lemma 1.1 ($S$-transformation with Watson's Mordell integrals, repaired first component
$j_2(\tau)$): for $\tau \in \mathbb{H}$,
$$
\frac{1}{\sqrt{-i\tau}}\, F\!\left(-\frac{1}{\tau}\right)
  = M_S F(\tau) + 4\sqrt{3}\sqrt{-i\tau}\,(j_2(\tau), -j_1(\tau), j_3(\tau))^T.
$$ -/
theorem FVec_neg_one_div_mordell {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) • FVec (-1 / τ) =
      matS.mulVec (FVec τ) +
        (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * τ)) •
          ![watsonJ2 τ, -watsonJ1 τ, watsonJ3 τ] := by
  rw [FVec_neg_one_div hτ, periodRVec_eq_watsonMordell hτ]

/-- Lemma 1.1 (`lem:watsontrans`, Watson 1936): full $T$- and $S$-transformation laws for
$F(\tau) = (f_0(\tau), f_1(\tau), f_2(\tau))^T$ on $\mathbb{H}$. -/
theorem watson_lemma {τ : ℂ} (hτ : 0 < τ.im) :
    FVec (τ + 1) = matT.mulVec (FVec τ) ∧
      (1 / Complex.sqrt (-I * τ)) • FVec (-1 / τ) =
        matS.mulVec (FVec τ) +
          (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * τ)) •
            ![watsonJ2 τ, -watsonJ1 τ, watsonJ3 τ] :=
  ⟨FVec_add_one τ, FVec_neg_one_div_mordell hτ⟩

private lemma csqrt_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (Complex.sqrt z).re :=
  (Complex.sqrt_re_pos_iff z).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl hz))

private lemma eq_of_sq_eq_of_re_pos {w₁ w₂ : ℂ} (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re)
    (hsq : w₁ ^ 2 = w₂ ^ 2) : w₁ = w₂ := by
  have hmul : (w₁ - w₂) * (w₁ + w₂) = 0 := by linear_combination hsq
  have hne : w₁ + w₂ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

/-- Watson's $\alpha$-transformation (Section 1, line 126): for $\alpha \in \mathbb{C}$ with
$\mathrm{Re}(\alpha) > 0$, setting $q = e^{-\alpha}$, $\beta = \pi^2 / \alpha$, and
$q_1 = e^{-\beta}$,
$$
e^{\alpha / 24} f(q)
  = 2 \sqrt{\frac{2\pi}{\alpha}}\, e^{-4\beta / 3} \omega(q_1^2)
    + 4 \sqrt{\frac{3\alpha}{2\pi}}
      \int_0^\infty \frac{\sinh(\alpha t)}{\sinh(3\alpha t / 2)}\, e^{-3\alpha t^2 / 2}\, dt.
$$ -/
theorem watson_alpha_transformation {α : ℂ} (hα : 0 < α.re) :
    let q : ℂ := Complex.exp (-α)
    let β : ℂ := (π : ℂ) ^ 2 / α
    let q1 : ℂ := Complex.exp (-β)
    Complex.exp (α / 24) * mockThetaF q =
      2 * Complex.sqrt (2 * π / α) * Complex.exp (-4 * β / 3) * mockThetaOmega (q1 ^ 2) +
        4 * Complex.sqrt (3 * α / (2 * π)) *
          ∫ t in Set.Ioi (0 : ℝ),
            (Complex.sinh (α * (t : ℂ)) / Complex.sinh (3 * α * (t : ℂ) / 2)) *
              Complex.exp (-3 * α * (t : ℂ) ^ 2 / 2) := by
  dsimp only
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have h2pi_ne : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  let τ : ℂ := I * α / (2 * (π : ℂ))
  have hτ_im : 0 < τ.im := by
    dsimp only [τ]
    rw [show I * α / (2 * (π : ℂ)) = I * α * (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, mul_im, I_re, I_im, zero_mul, one_mul,
      zero_add]
    exact mul_pos hα (inv_pos.mpr h2pi_pos)
  have hnegIτ : -I * τ = α / (2 * (π : ℂ)) := by
    dsimp only [τ]
    calc -I * (I * α / (2 * (π : ℂ))) = (-(I * I) * α) / (2 * (π : ℂ)) := by ring
      _ = α / (2 * (π : ℂ)) := by rw [I_mul_I]; ring
  have hinvτ : -1 / τ = 2 * (π : ℂ) * I / α := by
    dsimp only [τ]
    field_simp [hα_ne, h2pi_ne]
    rw [I_sq]
  have hz_re : 0 < (α / (2 * (π : ℂ))).re := by
    rw [show α / (2 * (π : ℂ)) = α * (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_pos hα (inv_pos.mpr h2pi_pos)
  have h2pi_div_re : 0 < (2 * (π : ℂ) / α).re := by
    rw [show 2 * (π : ℂ) / α = ((2 * π : ℝ) : ℂ) * α⁻¹ by push_cast; ring,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.inv_re]
    exact mul_pos h2pi_pos (div_pos hα (Complex.normSq_pos.mpr hα_ne))
  have h3z_re : 0 < (3 * α / (2 * (π : ℂ))).re := by
    rw [show 3 * α / (2 * (π : ℂ)) = ((3 : ℝ) : ℂ) * (α / (2 * (π : ℂ))) by push_cast; ring,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos (by norm_num) hz_re
  have hsq_inv : 1 / Complex.sqrt (α / (2 * (π : ℂ))) = Complex.sqrt (2 * (π : ℂ) / α) := by
    have hs := csqrt_re_pos_of_re_pos hz_re
    have hs_ne : Complex.sqrt (α / (2 * (π : ℂ))) ≠ 0 := fun h ↦ by simp [h] at hs
    have hre1 : 0 < (1 / Complex.sqrt (α / (2 * (π : ℂ)))).re := by
      rw [one_div, Complex.inv_re]
      exact div_pos hs (Complex.normSq_pos.mpr hs_ne)
    refine eq_of_sq_eq_of_re_pos hre1 (csqrt_re_pos_of_re_pos h2pi_div_re) ?_
    rw [div_pow, one_pow, Complex.sq_sqrt, Complex.sq_sqrt]
    field_simp [hα_ne, h2pi_ne]
  have hsq_mul3 : (Real.sqrt 3 : ℂ) * Complex.sqrt (α / (2 * (π : ℂ))) =
      Complex.sqrt (3 * α / (2 * (π : ℂ))) := by
    have hre1 : 0 < ((Real.sqrt 3 : ℂ) * Complex.sqrt (α / (2 * (π : ℂ)))).re := by
      rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (csqrt_re_pos_of_re_pos hz_re)
    refine eq_of_sq_eq_of_re_pos hre1 (csqrt_re_pos_of_re_pos h3z_re) ?_
    rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num), Complex.sq_sqrt, Complex.sq_sqrt]
    push_cast; ring
  have hcomp1 := congrFun (FVec_neg_one_div_mordell hτ_im) 1
  simp only [Pi.smul_apply, smul_eq_mul, FVec_one, Pi.add_apply, matS_mulVec,
    Matrix.cons_val_one, Matrix.cons_val_zero, FVec_zero] at hcomp1
  have hF0 : F0 τ = Complex.exp (α / 24) * mockThetaF (Complex.exp (-α)) := by
    rw [F0_def]
    have h1 : -2 * π * I * τ / 24 = α / 24 := by
      rw [show -2 * π * I * τ = 2 * π * (-I * τ) by ring, hnegIτ]; field_simp [h2pi_ne]
    have h2 : 2 * π * I * τ = -α := by
      rw [show 2 * π * I * τ = -(2 * π * (-I * τ)) by ring, hnegIτ]; field_simp [h2pi_ne]
    rw [h1, h2]
  have hF1 : F1 (-1 / τ) =
      2 * Complex.exp (-4 * ((π : ℂ) ^ 2 / α) / 3) *
        mockThetaOmega (Complex.exp (-((π : ℂ) ^ 2 / α)) ^ 2) := by
    rw [F1_def, hinvτ]
    have h1 : 2 * π * I * (2 * (π : ℂ) * I / α) / 3 = -4 * ((π : ℂ) ^ 2 / α) / 3 := by
      calc 2 * π * I * (2 * (π : ℂ) * I / α) / 3
          = 4 * (π : ℂ) ^ 2 * (I * I) / α / 3 := by ring
        _ = -4 * ((π : ℂ) ^ 2 / α) / 3 := by rw [I_mul_I]; ring
    have h2 : Complex.exp (π * I * (2 * (π : ℂ) * I / α)) =
        Complex.exp (-((π : ℂ) ^ 2 / α)) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast
      calc (π : ℂ) * I * (2 * (π : ℂ) * I / α) = 2 * (π : ℂ) ^ 2 * (I * I) / α := by ring
        _ = 2 * -((π : ℂ) ^ 2 / α) := by rw [I_mul_I]; ring
    rw [h1, h2]
  have hj1 : watsonJ1 τ =
      ∫ t in Set.Ioi (0 : ℝ),
        (Complex.sinh (α * (t : ℂ)) / Complex.sinh (3 * α * (t : ℂ) / 2)) *
          Complex.exp (-3 * α * (t : ℂ) ^ 2 / 2) := by
    rw [watsonJ1_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp : 3 * π * I * τ * (t : ℂ) ^ 2 = -3 * α * (t : ℂ) ^ 2 / 2 := by
      rw [show 3 * π * I * τ = -(3 * π * (-I * τ)) by ring, hnegIτ]; field_simp [h2pi_ne]
    have hsin2 : Complex.sin (2 * π * τ * (t : ℂ)) = I * Complex.sinh (α * (t : ℂ)) := by
      rw [show 2 * π * τ * (t : ℂ) = α * (t : ℂ) * I by dsimp only [τ]; field_simp [h2pi_ne],
        Complex.sin_mul_I]
      ring
    have hsin3 : Complex.sin (3 * π * τ * (t : ℂ)) =
        I * Complex.sinh (3 * α * (t : ℂ) / 2) := by
      rw [show 3 * π * τ * (t : ℂ) = (3 * α * (t : ℂ) / 2) * I by
        dsimp only [τ]; field_simp [h2pi_ne], Complex.sin_mul_I]
      ring
    rw [hexp, hsin2, hsin3, mul_div_mul_left _ _ I_ne_zero]; ring
  rw [hnegIτ, hsq_inv, hF0, hF1, hj1] at hcomp1
  linear_combination -hcomp1 +
    4 * (∫ t in Set.Ioi (0 : ℝ),
      (Complex.sinh (α * (t : ℂ)) / Complex.sinh (3 * α * (t : ℂ) / 2)) *
        Complex.exp (-3 * α * (t : ℂ) ^ 2 / 2)) * hsq_mul3

/-! ### 3. Counterexamples to Two Minor Printed Typos -/

/-- Counterexample to the printed display for $h_1(\tau)$ in Section 4.2 (line 1101 of
`MockThetaWWatson.tex`), which erroneously retains both $-4i q^{-1/24}\mu(3\tau/2,\tau;3\tau)$
and $-4i q^{-1/24}\widetilde{\mu}(3\tau/2,\tau;3\tau)$: at $\tau = i$, the uncompleted
Appell–Lerch sum $\mu(3i/2, i; 3i)$ is nonzero. -/
theorem h1_duplicate_mu_unrepaired_false :
    ∃ τ : ℂ, 0 < τ.im ∧
      h1 τ ≠
        2 * (ModularForm.eta (3 * τ) ^ 4 /
            (ModularForm.eta τ * ModularForm.eta (3 * τ / 2) ^ 2)) -
          4 * I * Complex.exp (-2 * π * I * τ / 24) * appellLerchMu (3 * τ / 2) τ (3 * τ) -
          4 * I * Complex.exp (-2 * π * I * τ / 24) * completedMu (3 * τ / 2) τ (3 * τ) := by
  have hI : 0 < (I : ℂ).im := by simp
  refine ⟨I, hI, fun hbad ↦ ?_⟩
  have htrue := h1_eq_eta_sub_completedMu hI
  have hmu0 : 4 * I * Complex.exp (-2 * π * I * I / 24) *
      appellLerchMu (3 * I / 2) I (3 * I) = 0 := by
    linear_combination hbad - htrue
  have hF1_eq : F1 I =
      2 * (ModularForm.eta (3 * I) ^ 4 /
        (ModularForm.eta I * ModularForm.eta (3 * I / 2) ^ 2)) := by
    linear_combination F1_eq_eta_sub_mu hI - hmu0
  set r : ℝ := Real.exp (-π)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 20 := by
    have hpi : (3.1 : ℝ) < π := by linarith [Real.pi_gt_d2]
    have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (2.71 : ℝ) ^ 3 < Real.exp 3 := by
      calc (2.71 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
        _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 3).symm
        _ = Real.exp 3 := by norm_num
    have h10 : (1.1 : ℝ) ≤ Real.exp (0.1 : ℝ) := by linarith [Real.add_one_le_exp (0.1 : ℝ)]
    have h31 : Real.exp (3.1 : ℝ) = Real.exp 3 * Real.exp (0.1 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have h20 : (20 : ℝ) < Real.exp π := by
      have hpow : (2.71 : ℝ) ^ 3 = 19.902511 := by norm_num
      have hlt : Real.exp (3.1 : ℝ) < Real.exp π := Real.exp_lt_exp.mpr hpi
      have hm1 : 19.902511 * (1.1 : ℝ) < Real.exp 3 * (1.1 : ℝ) := by nlinarith
      have hm2 : Real.exp 3 * (1.1 : ℝ) ≤ Real.exp 3 * Real.exp (0.1 : ℝ) :=
        mul_le_mul_of_nonneg_left h10 (Real.exp_pos 3).le
      linarith
    rw [show r = (Real.exp π)⁻¹ from Real.exp_neg π]
    exact ((inv_lt_inv₀ (Real.exp_pos π) (by norm_num)).mpr h20).trans_eq (by norm_num)
  have hr1 : r < 1 := by linarith
  have hexp_pi : Complex.exp (π * I * I) = (r : ℂ) := by
    rw [mul_assoc, I_mul_I, mul_neg_one, ← ofReal_neg, Complex.ofReal_exp]
  have hF1_eval : F1 I = 2 * ((Real.exp (-2 * π / 3) : ℝ) : ℂ) * mockThetaOmega (r : ℂ) := by
    rw [F1_def, hexp_pi,
      show Complex.exp (2 * π * I * I / 3) = ((Real.exp (-2 * π / 3) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        calc 2 * (π : ℂ) * I * I / 3 = 2 * (π : ℂ) * (I * I) / 3 := by ring
          _ = -2 * (π : ℂ) / 3 := by rw [I_mul_I]; ring]
  have heta_eval :
      2 * (ModularForm.eta (3 * I) ^ 4 /
        (ModularForm.eta I * ModularForm.eta (3 * I / 2) ^ 2)) =
      2 * ((Real.exp (-2 * π / 3) : ℝ) : ℂ) *
        (eulerProd ((r ^ 6 : ℝ) : ℂ) ^ 4 /
          (eulerProd ((r ^ 2 : ℝ) : ℂ) * eulerProd ((r ^ 3 : ℝ) : ℂ) ^ 2)) := by
    have h3 : 0 < (3 * I).im := by simp
    have h32 : 0 < (3 * I / 2).im := by simp [div_ofNat_im]
    rw [dedekindEta_eq_exp_mul_eulerProd h3, dedekindEta_eq_exp_mul_eulerProd hI,
      dedekindEta_eq_exp_mul_eulerProd h32]
    have hpow : ∀ m : ℕ, Complex.exp ((m : ℂ) * (π * I * I)) = ((r ^ m : ℝ) : ℂ) := fun m ↦ by
      rw [Complex.exp_nat_mul, hexp_pi, ofReal_pow]
    have hp6 : Complex.exp (2 * π * I * (3 * I)) = ((r ^ 6 : ℝ) : ℂ) := by
      rw [show 2 * π * I * (3 * I) = ((6 : ℕ) : ℂ) * (π * I * I) by push_cast; ring, hpow 6]
    have hp2 : Complex.exp (2 * π * I * I) = ((r ^ 2 : ℝ) : ℂ) := by
      rw [show 2 * π * I * I = ((2 : ℕ) : ℂ) * (π * I * I) by push_cast; ring, hpow 2]
    have hp3 : Complex.exp (2 * π * I * (3 * I / 2)) = ((r ^ 3 : ℝ) : ℂ) := by
      rw [show 2 * π * I * (3 * I / 2) = ((3 : ℕ) : ℂ) * (π * I * I) by push_cast; ring, hpow 3]
    rw [hp6, hp2, hp3]
    set ea := Complex.exp (2 * π * I * (3 * I) / 24)
    set eb := Complex.exp (2 * π * I * I / 24)
    set ec := Complex.exp (2 * π * I * (3 * I / 2) / 24)
    have hexp_fac : ea ^ 4 / (eb * ec ^ 2) = ((Real.exp (-2 * π / 3) : ℝ) : ℂ) := by
      dsimp only [ea, eb, ec]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub,
        Complex.ofReal_exp]
      congr 1; push_cast
      calc (4 : ℂ) * (2 * π * I * (3 * I) / 24) -
            (2 * π * I * I / 24 + 2 * (2 * π * I * (3 * I / 2) / 24))
          = (2 * (π : ℂ) / 3) * (I * I) := by ring
        _ = -2 * (π : ℂ) / 3 := by rw [I_mul_I]; ring
    have he2_ne := eulerProd_ne_zero (by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le 2)]
      exact pow_lt_one₀ hr_pos.le hr1 (by decide) : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1)
    have he3_ne := eulerProd_ne_zero (by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le 3)]
      exact pow_lt_one₀ hr_pos.le hr1 (by decide) : ‖((r ^ 3 : ℝ) : ℂ)‖ < 1)
    have heb_ne : eb ≠ 0 := Complex.exp_ne_zero _
    have hec_ne : ec ≠ 0 := Complex.exp_ne_zero _
    calc 2 * ((ea * eulerProd ((r ^ 6 : ℝ) : ℂ)) ^ 4 /
            (eb * eulerProd ((r ^ 2 : ℝ) : ℂ) * (ec * eulerProd ((r ^ 3 : ℝ) : ℂ)) ^ 2))
        = 2 * (ea ^ 4 / (eb * ec ^ 2)) *
            (eulerProd ((r ^ 6 : ℝ) : ℂ) ^ 4 /
              (eulerProd ((r ^ 2 : ℝ) : ℂ) * eulerProd ((r ^ 3 : ℝ) : ℂ) ^ 2)) := by
            field_simp [he2_ne, he3_ne, heb_ne, hec_ne]
      _ = _ := by rw [hexp_fac]
  have hscale_ne : (2 * ((Real.exp (-2 * π / 3) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hmain_eq : mockThetaOmega (r : ℂ) =
      eulerProd ((r ^ 6 : ℝ) : ℂ) ^ 4 /
        (eulerProd ((r ^ 2 : ℝ) : ℂ) * eulerProd ((r ^ 3 : ℝ) : ℂ) ^ 2) :=
    mul_left_cancel₀ hscale_ne (by rw [← hF1_eval, ← heta_eval, hF1_eq])
  have hω_re_ge : 1 / (1 - r) ^ 2 ≤ (mockThetaOmega (r : ℂ)).re := by
    rw [mockThetaOmega_def]
    let term : ℕ → ℝ := fun n ↦
      r ^ (2 * n * (n + 1)) / (∏ k ∈ Finset.range (n + 1), (1 - r * (r ^ 2) ^ k)) ^ 2
    have hcast : (∑' n : ℕ, (r : ℂ) ^ (2 * n * (n + 1)) /
          TauCeti.qPochhammer (r : ℂ) ((r : ℂ) ^ 2) (n + 1) ^ 2) =
        ((∑' n : ℕ, term n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      dsimp only [term]; rw [TauCeti.qPochhammer_def]; push_cast; rfl
    have hterm_nn : ∀ n : ℕ, 0 ≤ term n := fun n ↦ by dsimp only [term]; positivity
    have hterm_le : ∀ n : ℕ, term n ≤ r ^ (2 * n) / (1 - r) ^ 2 * (1 / (1 - r) ^ 2) ^ n := by
      intro n
      dsimp only [term]
      have hprod_ge : (1 - r) ^ (n + 1) ≤ ∏ k ∈ Finset.range (n + 1), (1 - r * (r ^ 2) ^ k) := by
        calc (1 - r) ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), (1 - r) := by
              rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ k ∈ Finset.range (n + 1), (1 - r * (r ^ 2) ^ k) := by
              gcongr with k _
              have h1 : (r ^ 2) ^ k ≤ 1 :=
                pow_le_one₀ (by positivity) (by nlinarith only [hr_pos, hr1])
              nlinarith only [hr_pos, h1]
      have hsq_ge : (1 - r) ^ (2 * (n + 1)) ≤
          (∏ k ∈ Finset.range (n + 1), (1 - r * (r ^ 2) ^ k)) ^ 2 := by
        calc (1 - r) ^ (2 * (n + 1)) = ((1 - r) ^ (n + 1)) ^ 2 := by rw [← pow_mul]; ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod_ge 2
      have hpow_le : r ^ (2 * n * (n + 1)) ≤ r ^ (2 * n) :=
        pow_le_pow_of_le_one hr_pos.le hr1.le (by nlinarith)
      calc r ^ (2 * n * (n + 1)) / (∏ k ∈ Finset.range (n + 1), (1 - r * (r ^ 2) ^ k)) ^ 2
          ≤ r ^ (2 * n) / (1 - r) ^ (2 * (n + 1)) :=
            div_le_div₀ (by positivity) hpow_le (by positivity) hsq_ge
        _ = r ^ (2 * n) / (1 - r) ^ 2 * (1 / (1 - r) ^ 2) ^ n := by
            rw [div_pow, one_pow, show (1 - r) ^ (2 * (n + 1)) =
              (1 - r) ^ 2 * ((1 - r) ^ 2) ^ n by rw [← pow_mul]; ring]
            field_simp [show (1 - r) ≠ 0 by linarith]
    have hgeom : Summable fun n : ℕ ↦ r ^ (2 * n) / (1 - r) ^ 2 * (1 / (1 - r) ^ 2) ^ n := by
      have hq_lt : r ^ 2 / (1 - r) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      refine ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left
        (1 / (1 - r) ^ 2)).congr fun n ↦ ?_
      rw [div_pow, ← pow_mul, div_pow, one_pow]; field_simp [show (1 - r) ≠ 0 by linarith]
    have hsum : Summable term := hgeom.of_nonneg_of_le hterm_nn hterm_le
    rw [hcast, ofReal_re]
    have h0 := hsum.le_tsum 0 (fun n _ ↦ hterm_nn n)
    have ht0 : term 0 = 1 / (1 - r) ^ 2 := by dsimp only [term]; simp
    linarith
  have he_bounds : ∀ {x : ℝ}, 0 ≤ x → x < 1 / 2 →
      1 - x / (1 - x) ≤ (eulerProd (x : ℂ)).re ∧
        (eulerProd (x : ℂ)).re ≤ 1 ∧ (eulerProd (x : ℂ)).im = 0 := fun {x} hx0 hx1 ↦ by
    have hnorm : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith
    have hreal_part : ∀ N : ℕ,
        TauCeti.qPochhammer (x : ℂ) (x : ℂ) N = ((TauCeti.qPochhammer x x N : ℝ) : ℂ) := fun N ↦ by
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]; push_cast; rfl
    have hfin : ∀ N : ℕ, 1 - (∑ k ∈ Finset.range N, x ^ (k + 1)) ≤ TauCeti.qPochhammer x x N ∧
        TauCeti.qPochhammer x x N ≤ 1 ∧ 0 ≤ TauCeti.qPochhammer x x N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [TauCeti.qPochhammer_succ, Finset.sum_range_succ, ← pow_succ']
        have hxN_nn : 0 ≤ x ^ (N + 1) := pow_nonneg hx0 _
        have hxN_le : x ^ (N + 1) ≤ 1 := pow_le_one₀ hx0 (by linarith)
        refine ⟨?_, ?_, mul_nonneg ih.2.2 (by linarith)⟩ <;> nlinarith [ih.1, ih.2.1, ih.2.2]
    have hlimC : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (x : ℂ) (x : ℂ) N)
        Filter.atTop (nhds (eulerProd (x : ℂ))) := by
      rw [eulerProd_def]; exact TauCeti.tendsto_qPochhammer hnorm (x : ℂ)
    have hlim_re : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer x x N)
        Filter.atTop (nhds (eulerProd (x : ℂ)).re) :=
      ((Complex.continuous_re.tendsto _).comp hlimC).congr fun N ↦ by
        simp [Function.comp_apply, hreal_part N]
    have hlim_im : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ))
        Filter.atTop (nhds (eulerProd (x : ℂ)).im) :=
      ((Complex.continuous_im.tendsto _).comp hlimC).congr fun N ↦ by
        simp [Function.comp_apply, hreal_part N]
    refine ⟨?_, le_of_tendsto hlim_re (Filter.Eventually.of_forall fun N ↦ (hfin N).2.1),
      tendsto_nhds_unique hlim_im tendsto_const_nhds⟩
    refine ge_of_tendsto hlim_re (Filter.Eventually.of_forall fun N ↦ ?_)
    have hsum_le : (∑ k ∈ Finset.range N, x ^ (k + 1)) ≤ x / (1 - x) := by
      have hlt1 : x < 1 := by linarith
      have hgeom : (∑ k ∈ Finset.range N, x ^ k) ≤ (1 - x)⁻¹ :=
        ((summable_geometric_of_lt_one hx0 hlt1).sum_le_tsum (Finset.range N)
          (fun _ _ ↦ pow_nonneg hx0 _)).trans_eq (tsum_geometric_of_lt_one hx0 hlt1)
      calc ∑ k ∈ Finset.range N, x ^ (k + 1)
          = x * ∑ k ∈ Finset.range N, x ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
        _ ≤ x * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left hgeom hx0
        _ = x / (1 - x) := by rw [div_eq_mul_inv]
    linarith [(hfin N).1]
  have hr6_lt : r ^ 6 < 1 / 2 := (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
  have hr2_lt : r ^ 2 < 1 / 2 := (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
  have hr3_lt : r ^ 3 < 1 / 2 := (pow_lt_pow_left₀ hr_lt hr_pos.le (by decide)).trans (by norm_num)
  obtain ⟨hb6_lo, hb6_hi, hb6_im⟩ := he_bounds (pow_nonneg hr_pos.le 6) hr6_lt
  obtain ⟨hb2_lo, _, hb2_im⟩ := he_bounds (pow_nonneg hr_pos.le 2) hr2_lt
  obtain ⟨hb3_lo, _, hb3_im⟩ := he_bounds (pow_nonneg hr_pos.le 3) hr3_lt
  set e6 := (eulerProd ((r ^ 6 : ℝ) : ℂ)).re
  set e2 := (eulerProd ((r ^ 2 : ℝ) : ℂ)).re
  set e3 := (eulerProd ((r ^ 3 : ℝ) : ℂ)).re
  have hof : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz ↦ Complex.ext rfl (by simpa using hz)
  have hrhs_re : (eulerProd ((r ^ 6 : ℝ) : ℂ) ^ 4 /
      (eulerProd ((r ^ 2 : ℝ) : ℂ) * eulerProd ((r ^ 3 : ℝ) : ℂ) ^ 2)).re =
      e6 ^ 4 / (e2 * e3 ^ 2) := by
    rw [hof _ hb6_im, hof _ hb2_im, hof _ hb3_im]; norm_cast
  have heq_re : (mockThetaOmega (r : ℂ)).re = e6 ^ 4 / (e2 * e3 ^ 2) := by
    rw [hmain_eq, hrhs_re]
  have he6_pos : 0 ≤ e6 := by
    have : r ^ 6 / (1 - r ^ 6) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have he6_4 : e6 ^ 4 ≤ 1 := pow_le_one₀ he6_pos hb6_hi
  have hr2_bound : r ^ 2 / (1 - r ^ 2) < r / 10 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hr3_bound : r ^ 3 / (1 - r ^ 3) < r / 100 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have he2_ge : 1 - r / 10 < e2 := by linarith
  have he3_ge : 1 - r / 100 < e3 := by linarith
  have he2_pos : 0 < e2 := by linarith
  have he3_pos : 0 < e3 := by linarith
  have hden_gt : (1 - r) ^ 2 < e2 * e3 ^ 2 := by
    have he3_sq : (1 - r / 100) ^ 2 < e3 ^ 2 := by nlinarith only [hr_pos, hr_lt, he3_ge]
    have hprod_lt : (1 - r) ^ 2 < (1 - r / 10) * (1 - r / 100) ^ 2 := by
      have h1 : (1 - r / 10) * (1 - r / 100) ^ 2 - (1 - r) ^ 2 =
          r * (188 / 100 - r * (9979 / 10000 + r / 100000)) := by ring
      have h2 : 0 < 188 / 100 - r * (9979 / 10000 + r / 100000) := by
        nlinarith only [hr_pos, hr_lt]
      nlinarith only [hr_pos, h1, h2]
    have h1 : (1 - r / 10) * (1 - r / 100) ^ 2 < e2 * e3 ^ 2 :=
      mul_lt_mul he2_ge he3_sq.le (sq_pos_of_pos (by linarith only [hr_lt]))
        (by linarith only [he2_pos])
    linarith only [hprod_lt, h1]
  have hquot_lt : e6 ^ 4 / (e2 * e3 ^ 2) < 1 / (1 - r) ^ 2 := by
    calc e6 ^ 4 / (e2 * e3 ^ 2) ≤ 1 / (e2 * e3 ^ 2) :=
          div_le_div_of_nonneg_right he6_4 (by positivity)
      _ < 1 / (1 - r) ^ 2 := one_div_lt_one_div_of_lt (by positivity) hden_gt
  linarith

/-- Counterexample to the printed denominator $\sqrt{i(z+\tau)}$ (missing minus sign) in
Theorem 2.4 (`thm:gabints`, line 408 of `MockThetaWWatson.tex`): along the ray
$z = -\tau + i v$ ($v > 2\mathrm{Im}\tau$), the principal square root satisfies
$\sqrt{i(z+\tau)} = i\sqrt{-i(z+\tau)}$, dividing the integral by $i$; at $\tau = i$, $a = 0$,
$b = -1/4$, the integral is nonzero, so the printed identity fails. -/
theorem gabints_sqrt_i_unrepaired_false :
    ∃ (τ : ℂ) (a b : ℝ), 0 < τ.im ∧ (-1 / 2 : ℝ) < a ∧ a < 1 / 2 ∧
      (I * ∫ v in Set.Ioi (2 * τ.im),
          unaryTheta (a + 1 / 2) (b + 1 / 2) (-τ + I * (v : ℂ)) /
            Complex.sqrt (I * ((-τ + I * (v : ℂ)) + τ))) ≠
        -Complex.exp (-π * I * (a : ℂ) ^ 2 * τ + 2 * π * I * (a : ℂ) * ((b : ℂ) + 1 / 2)) *
          zwegersR ((a : ℂ) * τ - (b : ℂ)) τ := by
  have hI : 0 < (I : ℂ).im := by simp
  refine ⟨I, 0, -(1 / 4), hI, by norm_num, by norm_num, fun hbad ↦ ?_⟩
  have htrue := eichlerIntegral_unaryTheta_half_add (a := 0) (b := -(1 / 4))
    (by norm_num) (by norm_num) hI
  have hsqrt_rel : ∀ v : ℝ, 0 < v →
      Complex.sqrt (I * ((-I + I * (v : ℂ)) + I)) = I * (Real.sqrt v : ℂ) := fun v hv ↦ by
    have harg : I * ((-I + I * (v : ℂ)) + I) = ((-v : ℝ) : ℂ) := by
      push_cast; calc I * (-I + I * (v : ℂ) + I) = (I * I) * (v : ℂ) := by ring
        _ = -(v : ℂ) := by rw [I_mul_I]; ring
    rw [harg]
    have hnslit : ((-v : ℝ) : ℂ) ∉ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; push Not; exact ⟨by simp [hv.le], by simp⟩
    have hre : (Complex.sqrt ((-v : ℝ) : ℂ)).re = 0 :=
      le_antisymm (not_lt.mp ((Complex.sqrt_re_pos_iff _).not.mpr hnslit))
        (Complex.sqrt_re_nonneg _)
    have him_nn : 0 ≤ (Complex.sqrt ((-v : ℝ) : ℂ)).im :=
      Complex.sqrt_im_nonneg (by simp)
    have hsq := congrArg Complex.re (Complex.sq_sqrt ((-v : ℝ) : ℂ))
    simp only [sq, mul_re, hre, mul_zero, zero_sub, ofReal_re] at hsq
    have him : (Complex.sqrt ((-v : ℝ) : ℂ)).im = Real.sqrt v := by
      have hsq' : (Complex.sqrt ((-v : ℝ) : ℂ)).im ^ 2 = Real.sqrt v ^ 2 := by
        rw [Real.sq_sqrt hv.le]; linarith
      nlinarith [Real.sqrt_nonneg v]
    exact Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
  have hrel :
      (I * ∫ v in Set.Ioi (2 * (I : ℂ).im),
          unaryTheta (((0 : ℝ) : ℂ) + 1 / 2) (((-(1 / 4) : ℝ) : ℂ) + 1 / 2) (-I + I * (v : ℂ)) /
            Complex.sqrt (I * ((-I + I * (v : ℂ)) + I))) =
      (-I) * eichlerIntegral (unaryTheta (((0 : ℝ) : ℂ) + 1 / 2)
        (((-(1 / 4) : ℝ) : ℂ) + 1 / 2)) I := by
    rw [eichlerIntegral_def]
    have hcongr :
        (∫ v in Set.Ioi (2 * (I : ℂ).im),
          unaryTheta (((0 : ℝ) : ℂ) + 1 / 2) (((-(1 / 4) : ℝ) : ℂ) + 1 / 2) (-I + I * (v : ℂ)) /
            Complex.sqrt (I * ((-I + I * (v : ℂ)) + I))) =
        (-I) * ∫ v in Set.Ioi (2 * (I : ℂ).im),
          unaryTheta (((0 : ℝ) : ℂ) + 1 / 2) (((-(1 / 4) : ℝ) : ℂ) + 1 / 2) (-I + I * (v : ℂ)) /
            (Real.sqrt v : ℂ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv0 : 0 < v := by simp only [Set.mem_Ioi, I_im, mul_one] at hv; linarith
      rw [hsqrt_rel v hv0]
      set u := unaryTheta (((0 : ℝ) : ℂ) + 1 / 2) (((-(1 / 4) : ℝ) : ℂ) + 1 / 2)
        (-I + I * (v : ℂ))
      have hsqv : (Real.sqrt v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv0).ne'
      calc u / (I * (Real.sqrt v : ℂ))
          = (-(I * I) * u) / (I * (Real.sqrt v : ℂ)) := by rw [I_mul_I]; ring
        _ = -I * (u / (Real.sqrt v : ℂ)) := by field_simp [I_ne_zero, hsqv]
    rw [hcongr]; ring
  rw [hrel, htrue] at hbad
  simp only [ofReal_zero, zero_mul, zero_add, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat,
    zero_pow two_ne_zero, mul_zero, add_zero, Complex.exp_zero, neg_mul, one_mul,
    zero_sub, neg_neg] at hbad htrue
  have hR0 : zwegersR (1 / 4) I = 0 := by
    have h1 : (I + 1) * zwegersR (1 / 4) I = 0 := by linear_combination hbad
    have hne1 : (I + 1 : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (mul_eq_zero.mp h1).resolve_left hne1
  have heich0 : eichlerIntegral (unaryTheta (1 / 2) (1 / 4)) I = 0 := by
    rw [show (-(1 / 4 : ℂ) + 1 / 2) = 1 / 4 by norm_num] at htrue
    rw [htrue, hR0, neg_zero]
  have hg_val : ∀ u : ℝ, 1 < u →
      I * unaryTheta (1 / 2) (1 / 4) (I * (u : ℂ)) =
        ((-2 * ∑' n : ℕ, ((n : ℝ) + 1 / 2) * Real.sin (π * ((n : ℝ) + 1 / 2) / 2) *
          Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * u) : ℝ) : ℂ) := by
    intro u hu
    rw [unaryTheta_def]
    let f : ℤ → ℂ := fun n ↦
      ((n : ℂ) + 1 / 2) * Complex.exp (2 * π * I * ((n : ℂ) + 1 / 2) * (1 / 4)) *
        Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (I * (u : ℂ)))
    have hu0 : 0 < u := by linarith
    have hsum_f : Summable f := by
      have h := summable_abs_mul_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos hu0) (1 / 2)
      refine Summable.of_norm_bounded h fun n ↦ ?_
      dsimp only [f]
      have harg : π * I * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2 * (I * (u : ℂ)) =
          ((-(π * u) * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        calc (π : ℂ) * I * ((n : ℂ) + 1 / 2) ^ 2 * (I * (u : ℂ))
            = (I * I) * ((π : ℂ) * (u : ℂ) * ((n : ℂ) + 1 / 2) ^ 2) := by ring
          _ = -((π : ℂ) * (u : ℂ)) * ((n : ℂ) + 1 / 2) ^ 2 := by rw [I_mul_I]; ring
      rw [norm_mul, norm_mul,
        show ((n : ℂ) + 1 / 2) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs,
        show 2 * π * I * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * (1 / 4) =
          (((π * ((n : ℝ) + 1 / 2) / 2 : ℝ) : ℂ)) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, harg, Complex.norm_exp_ofReal]
    have hpos : Summable fun m : ℕ ↦ f m := hsum_f.comp_injective Nat.cast_injective
    have hneg : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) :=
      hsum_f.comp_injective fun a b (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega
    have hpair : (∑' n : ℤ, f n) =
        ∑' m : ℕ, ((2 * I * (((m : ℝ) + 1 / 2) * Real.sin (π * ((m : ℝ) + 1 / 2) / 2) *
          Real.exp (-π * ((m : ℝ) + 1 / 2) ^ 2 * u) : ℝ)) : ℂ) := by
      rw [tsum_of_nat_of_neg_add_one hpos hneg, ← hpos.tsum_add hneg]
      refine tsum_congr fun m ↦ ?_
      dsimp only [f]
      have hexp_sq : ∀ x : ℝ,
          Complex.exp (π * I * (x : ℂ) ^ 2 * (I * (u : ℂ))) =
            ((Real.exp (-π * x ^ 2 * u) : ℝ) : ℂ) := fun x ↦ by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        calc (π : ℂ) * I * (x : ℂ) ^ 2 * (I * (u : ℂ))
            = (I * I) * ((π : ℂ) * (x : ℂ) ^ 2 * (u : ℂ)) := by ring
          _ = -(π : ℂ) * (x : ℂ) ^ 2 * (u : ℂ) := by rw [I_mul_I]; ring
      have h1 := hexp_sq ((m : ℝ) + 1 / 2)
      have h2 : Complex.exp (π * I * ((-((m : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 * (I * (u : ℂ))) =
          ((Real.exp (-π * ((m : ℝ) + 1 / 2) ^ 2 * u) : ℝ) : ℂ) := by
        rw [show ((-((m : ℤ) + 1) : ℂ) + 1 / 2) ^ 2 = ((((m : ℝ) + 1 / 2 : ℝ) : ℂ)) ^ 2 by
          push_cast; ring, h1]
      rw [show (((m : ℤ) : ℂ) + 1 / 2) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        show (((-((m : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) = -(((m : ℝ) + 1 / 2 : ℝ) : ℂ) by
          push_cast; ring,
        h1, show (-(((m : ℝ) + 1 / 2 : ℝ) : ℂ)) ^ 2 = ((((m : ℝ) + 1 / 2 : ℝ) : ℂ)) ^ 2 by ring,
        h1]
      set θ : ℝ := π * ((m : ℝ) + 1 / 2) / 2
      have he_pos : Complex.exp (2 * π * I * (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * (1 / 4)) =
          Complex.exp ((θ : ℂ) * I) := by congr 1; dsimp only [θ]; push_cast; ring
      have he_neg : Complex.exp (2 * π * I * (-(((m : ℝ) + 1 / 2 : ℝ) : ℂ)) * (1 / 4)) =
          Complex.exp (-(θ : ℂ) * I) := by congr 1; dsimp only [θ]; push_cast; ring
      rw [he_pos, he_neg, Complex.exp_mul_I,
        show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin, ← ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsum_cast : (∑' m : ℕ, (2 * I *
          ((((m : ℝ) + 1 / 2) * Real.sin (π * ((m : ℝ) + 1 / 2) / 2) *
            Real.exp (-π * ((m : ℝ) + 1 / 2) ^ 2 * u) : ℝ) : ℂ))) =
        2 * I * ((∑' m : ℕ, ((m : ℝ) + 1 / 2) * Real.sin (π * ((m : ℝ) + 1 / 2) / 2) *
          Real.exp (-π * ((m : ℝ) + 1 / 2) ^ 2 * u) : ℝ) : ℂ) := by
      rw [tsum_mul_left, Complex.ofReal_tsum]
    have hlhs : unaryTheta (1 / 2) (1 / 4) (I * (u : ℂ)) = ∑' n : ℤ, f n := by
      rw [unaryTheta_def]; refine tsum_congr fun n ↦ ?_
      dsimp only [f]; rw [Complex.exp_add]; ring
    rw [← unaryTheta_def, hlhs, hpair, hsum_cast, ofReal_mul, ofReal_neg, ofReal_ofNat]
    set Sval : ℂ := ((∑' m : ℕ, ((m : ℝ) + 1 / 2) * Real.sin (π * ((m : ℝ) + 1 / 2) / 2) *
      Real.exp (-π * ((m : ℝ) + 1 / 2) ^ 2 * u) : ℝ) : ℂ)
    calc I * (2 * I * Sval) = (I * I) * (2 * Sval) := by ring
      _ = -2 * Sval := by rw [I_mul_I]; ring
  let S : ℝ → ℝ := fun u ↦
    ∑' n : ℕ, ((n : ℝ) + 1 / 2) * Real.sin (π * ((n : ℝ) + 1 / 2) / 2) *
      Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * u)
  have hS_bounds : ∀ u : ℝ, 1 < u →
      (1 / 4 : ℝ) * Real.exp (-π / 4 * u) ≤ S u ∧ S u ≤ Real.exp (-π / 4 * u) := by
    intro u hu
    let g : ℕ → ℝ := fun n ↦
      ((n : ℝ) + 1 / 2) * Real.sin (π * ((n : ℝ) + 1 / 2) / 2) *
        Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * u)
    have hg_sum : Summable g := by
      have hdom := (summable_abs_mul_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos (by linarith))
        (1 / 2)).comp_injective Nat.cast_injective
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      dsimp only [g, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Int.cast_natCast]
      have hsin : |Real.sin (π * ((n : ℝ) + 1 / 2) / 2)| ≤ 1 := Real.abs_sin_le_one _
      have hexp : Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * u) =
          Real.exp (-(π * u) * ((n : ℝ) + 1 / 2) ^ 2) := by congr 1; ring
      rw [hexp]
      calc |((n : ℝ) + 1 / 2)| * |Real.sin (π * ((n : ℝ) + 1 / 2) / 2)| *
              Real.exp (-(π * u) * ((n : ℝ) + 1 / 2) ^ 2)
          ≤ |((n : ℝ) + 1 / 2)| * 1 * Real.exp (-(π * u) * ((n : ℝ) + 1 / 2) ^ 2) := by gcongr
        _ = |((n : ℝ) + 1 / 2)| * Real.exp (-(π * u) * ((n : ℝ) + 1 / 2) ^ 2) := by rw [mul_one]
    have hsplit : S u = g 0 + ∑' n : ℕ, g (n + 1) := hg_sum.tsum_eq_zero_add
    have hg0 : g 0 = (1 / (2 * Real.sqrt 2)) * Real.exp (-π / 4 * u) := by
      dsimp only [g]
      rw [Nat.cast_zero, zero_add, show π * (1 / 2) / 2 = π / 4 by ring, Real.sin_pi_div_four]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [show -π * (1 / 2 : ℝ) ^ 2 * u = -π / 4 * u by ring]
      field_simp [hsq2]; rw [Real.sq_sqrt (by norm_num)]
    have hg0_ge : (1 / 3 : ℝ) * Real.exp (-π / 4 * u) ≤ g 0 := by
      rw [hg0]
      have hsq : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hdiv : (1 / 3 : ℝ) < 1 / (2 * Real.sqrt 2) := by
        rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
      nlinarith [Real.exp_pos (-π / 4 * u)]
    have hg0_le : g 0 ≤ (1 / 2 : ℝ) * Real.exp (-π / 4 * u) := by
      rw [hg0]
      have hsq : (1 : ℝ) < Real.sqrt 2 := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hdiv : 1 / (2 * Real.sqrt 2) < (1 / 2 : ℝ) := by
        rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
      nlinarith [Real.exp_pos (-π / 4 * u)]
    have htail_le : |∑' n : ℕ, g (n + 1)| ≤ (1 / 12 : ℝ) * Real.exp (-π / 4 * u) := by
      have hsh : Summable fun n : ℕ ↦ g (n + 1) := (summable_nat_add_iff 1).mpr hg_sum
      have hbound : ∀ n : ℕ, ‖g (n + 1)‖ ≤
          (2 * Real.exp (-π / 4 * u) * Real.exp (-6)) * (Real.exp (-2)) ^ n := fun n ↦ by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 / 2)]
        have hsin : |Real.sin (π * (((n + 1 : ℕ) : ℝ) + 1 / 2) / 2)| ≤ 1 := Real.abs_sin_le_one _
        have hlin : ((n + 1 : ℕ) : ℝ) + 1 / 2 ≤ 2 * Real.exp ((n : ℝ)) := by
          have := Real.add_one_le_exp (n : ℝ)
          push_cast; linarith
        have hexp_dec : Real.exp (-π * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * u) ≤
            Real.exp (-π / 4 * u) * Real.exp (-6) * Real.exp (-3 * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hpi : 3 < π := Real.pi_gt_three
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          push_cast
          have hdiff : (((n : ℝ) + 1 + 1 / 2) ^ 2 - 1 / 4) = (n : ℝ) ^ 2 + 3 * (n : ℝ) + 2 := by
            ring
          have hpiu : 3 < π * u := by nlinarith
          have hq : 2 + 3 * (n : ℝ) ≤ ((n : ℝ) + 1 + 1 / 2) ^ 2 - 1 / 4 := by
            nlinarith [hdiff, sq_nonneg (n : ℝ)]
          have hmul : 3 * (2 + 3 * (n : ℝ)) ≤ (π * u) * (((n : ℝ) + 1 + 1 / 2) ^ 2 - 1 / 4) := by
            nlinarith
          linarith
        have hmul_exp : 2 * Real.exp (n : ℝ) *
            (Real.exp (-π / 4 * u) * Real.exp (-6) * Real.exp (-3 * (n : ℝ))) =
            2 * Real.exp (-π / 4 * u) * Real.exp (-6) * (Real.exp (-2)) ^ n := by
          rw [← Real.exp_nat_mul]
          calc 2 * Real.exp (n : ℝ) *
                (Real.exp (-π / 4 * u) * Real.exp (-6) * Real.exp (-3 * (n : ℝ)))
              = 2 * Real.exp (-π / 4 * u) * Real.exp (-6) *
                  (Real.exp (n : ℝ) * Real.exp (-3 * (n : ℝ))) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
        calc (((n + 1 : ℕ) : ℝ) + 1 / 2) * |Real.sin (π * (((n + 1 : ℕ) : ℝ) + 1 / 2) / 2)| *
              Real.exp (-π * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * u)
            ≤ (((n + 1 : ℕ) : ℝ) + 1 / 2) * 1 *
                Real.exp (-π * (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 * u) := by gcongr
          _ ≤ (2 * Real.exp (n : ℝ)) *
                (Real.exp (-π / 4 * u) * Real.exp (-6) * Real.exp (-3 * (n : ℝ))) := by
              rw [mul_one]
              exact mul_le_mul hlin hexp_dec (Real.exp_pos _).le (by positivity)
          _ = _ := hmul_exp
      have hr_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left
        (2 * Real.exp (-π / 4 * u) * Real.exp (-6))
      have hnorm_le : ‖∑' n : ℕ, g (n + 1)‖ ≤
          (2 * Real.exp (-π / 4 * u) * Real.exp (-6)) / (1 - Real.exp (-2)) := by
        calc ‖∑' n : ℕ, g (n + 1)‖
            ≤ ∑' n : ℕ, ‖g (n + 1)‖ := norm_tsum_le_tsum_norm hsh.norm
          _ ≤ ∑' n : ℕ, (2 * Real.exp (-π / 4 * u) * Real.exp (-6)) * (Real.exp (-2)) ^ n :=
              hsh.norm.tsum_le_tsum hbound hgeom
          _ = (2 * Real.exp (-π / 4 * u) * Real.exp (-6)) / (1 - Real.exp (-2)) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt1]; ring
      rw [Real.norm_eq_abs] at hnorm_le
      have he2_le : Real.exp (-2) ≤ 1 / 7 := by
        have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : (7 : ℝ) ≤ Real.exp 2 := by
          calc (7 : ℝ) ≤ (2.71 : ℝ) ^ 2 := by norm_num
            _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1.le 2
            _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
            _ = Real.exp 2 := by norm_num
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have he6_le : Real.exp (-6) ≤ 1 / 343 := by
        rw [show (-6 : ℝ) = ((3 : ℕ) : ℝ) * (-2) by norm_num, Real.exp_nat_mul]
        calc Real.exp (-2) ^ 3 ≤ (1 / 7 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he2_le 3
          _ = 1 / 343 := by norm_num
      have hfac_le : 2 * Real.exp (-6) / (1 - Real.exp (-2)) ≤ 1 / 12 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc |∑' n : ℕ, g (n + 1)|
          ≤ Real.exp (-π / 4 * u) * (2 * Real.exp (-6) / (1 - Real.exp (-2))) := by
            linarith [show (2 * Real.exp (-π / 4 * u) * Real.exp (-6)) / (1 - Real.exp (-2)) =
              Real.exp (-π / 4 * u) * (2 * Real.exp (-6) / (1 - Real.exp (-2))) by ring]
        _ ≤ Real.exp (-π / 4 * u) * (1 / 12) := by gcongr
        _ = (1 / 12 : ℝ) * Real.exp (-π / 4 * u) := by ring
    constructor
    · linarith [neg_abs_le (∑' n : ℕ, g (n + 1))]
    · linarith [le_abs_self (∑' n : ℕ, g (n + 1))]
  rw [eichlerIntegral_def, ← MeasureTheory.integral_const_mul] at heich0
  have hint_eq : (∫ v in Set.Ioi (2 * (I : ℂ).im),
      I * (unaryTheta (1 / 2) (1 / 4) (-I + I * (v : ℂ)) / (Real.sqrt v : ℂ))) =
      ((-2 * ∫ v in Set.Ioi (2 : ℝ), S (v - 1) / Real.sqrt v : ℝ) : ℂ) := by
    simp only [I_im, mul_one]
    have hcast_int : ((∫ v in Set.Ioi (2 : ℝ), S (v - 1) / Real.sqrt v : ℝ) : ℂ) =
        ∫ v in Set.Ioi (2 : ℝ), ((S (v - 1) / Real.sqrt v : ℝ) : ℂ) :=
      (integral_ofReal (f := fun v : ℝ ↦ S (v - 1) / Real.sqrt v)).symm
    rw [ofReal_mul, hcast_int, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv2 : 2 < v := hv
    have hshift : -I + I * (v : ℂ) = I * (((v - 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [← mul_div_assoc, hshift, hg_val (v - 1) (by linarith),
      ofReal_div, ofReal_mul, ofReal_neg, ofReal_ofNat]
    dsimp only [S]; ring
  rw [hint_eq] at heich0
  have hint_zero : (∫ v in Set.Ioi (2 : ℝ), S (v - 1) / Real.sqrt v) = 0 := by
    have hre := congrArg Complex.re heich0
    simp only [ofReal_re, zero_re] at hre
    linarith
  have hS_int : IntegrableOn (fun v : ℝ ↦ S (v - 1) / Real.sqrt v) (Set.Ioi (2 : ℝ)) := by
    have hdom : IntegrableOn (fun v : ℝ ↦ Real.exp (π / 4) * Real.exp (-(π / 4) * v))
        (Set.Ioi (2 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (a := -(π / 4)) (by linarith [Real.pi_pos]) (2 : ℝ)).const_mul _
    have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ S (v - 1) / Real.sqrt v)
        (volume.restrict (Set.Ioi (2 : ℝ))) := by
      have hS_meas : AEStronglyMeasurable (fun v : ℝ ↦ S (v - 1))
          (volume.restrict (Set.Ioi (2 : ℝ))) :=
        AEStronglyMeasurable.tsum fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)
      have hinv_meas : AEStronglyMeasurable (fun v : ℝ ↦ (Real.sqrt v)⁻¹)
          (volume.restrict (Set.Ioi (2 : ℝ))) :=
        ContinuousOn.aestronglyMeasurable (fun v hv ↦
          ((Continuous.continuousAt (by fun_prop)).inv₀
            (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hv])).ne').continuousWithinAt)
          measurableSet_Ioi
      exact (hS_meas.mul hinv_meas).congr (Filter.Eventually.of_forall fun v ↦
        (div_eq_mul_inv (S (v - 1)) (Real.sqrt v)).symm)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv2 : 2 < v := hv
    have hbd := hS_bounds (v - 1) (by linarith)
    have hsq_ge : (1 : ℝ) ≤ Real.sqrt v := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt v := Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [Real.exp_pos (-π / 4 * (v - 1))])
      (Real.sqrt_pos.mpr (by linarith)))]
    calc S (v - 1) / Real.sqrt v
        ≤ Real.exp (-π / 4 * (v - 1)) / 1 :=
          div_le_div₀ (Real.exp_pos _).le hbd.2 zero_lt_one hsq_ge
      _ = Real.exp (π / 4) * Real.exp (-(π / 4) * v) := by
          rw [div_one, ← Real.exp_add]; congr 1; ring
  have hpos_int : 0 < ∫ v in Set.Ioi (2 : ℝ), S (v - 1) / Real.sqrt v := by
    have hsplit : (∫ v in Set.Ioi (2 : ℝ), S (v - 1) / Real.sqrt v) =
        (∫ v in Set.Ioc (2 : ℝ) 3, S (v - 1) / Real.sqrt v) +
          ∫ v in Set.Ioi (3 : ℝ), S (v - 1) / Real.sqrt v := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (2 : ℝ) ≤ 3),
        MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hS_int.mono_set Set.Ioc_subset_Ioi_self)
          (hS_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    have hge0 : 0 ≤ ∫ v in Set.Ioi (3 : ℝ), S (v - 1) / Real.sqrt v :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv ↦ by
        have hv3 : 3 < v := hv
        have hbd := hS_bounds (v - 1) (by linarith)
        have hSpos : 0 < S (v - 1) := by linarith [Real.exp_pos (-π / 4 * (v - 1))]
        exact (div_pos hSpos (Real.sqrt_pos.mpr (by linarith))).le
    have hgt0 : (1 / 8 : ℝ) * Real.exp (-π / 2) ≤
        ∫ v in Set.Ioc (2 : ℝ) 3, S (v - 1) / Real.sqrt v := by
      have hconst : (∫ _ in Set.Ioc (2 : ℝ) 3, (1 / 8 : ℝ) * Real.exp (-π / 2)) =
          (1 / 8 : ℝ) * Real.exp (-π / 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le (by norm_num)]
        ring
      rw [← hconst]
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hS_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun v hv ↦ ?_
      have hsq_le : Real.sqrt v ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [hv.2]
      have hexp_ge : Real.exp (-π / 2) ≤ Real.exp (-π / 4 * (v - 1)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hv.2])
      calc (1 / 8 : ℝ) * Real.exp (-π / 2)
          = (1 / 4 : ℝ) * Real.exp (-π / 2) / 2 := by ring
        _ ≤ (1 / 4 : ℝ) * Real.exp (-π / 4 * (v - 1)) / Real.sqrt v :=
            div_le_div₀ (by positivity) (by gcongr) (Real.sqrt_pos.mpr (by linarith [hv.1])) hsq_le
        _ ≤ S (v - 1) / Real.sqrt v :=
            div_le_div_of_nonneg_right (hS_bounds (v - 1) (by linarith [hv.1])).1
              (Real.sqrt_pos.mpr (by linarith [hv.1])).le
    linarith [Real.exp_pos (-π / 2)]
  linarith

end Papers.arxiv_2510_21157

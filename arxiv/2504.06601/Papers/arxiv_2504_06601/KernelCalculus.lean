module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "Rounding of discrete variables", arXiv:2504.06601 (arXiv:2504.06601v1),
https://arxiv.org/abs/2504.06601. Original paper copyright (c) 2025 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2504_06601.RoundingAndKernels

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# First and Second Derivatives of the Rounding Auxiliary Kernels

This module computes the first and second derivatives of the rounding auxiliary kernels
`roundingKernel` and `centeredRoundingKernel` at `0` and at nonzero grid multiples `2 * π * j`
(`1 ≤ j < q`), together with the norm-squared identity for `deriv (roundingKernel q) (2 * π * j)`
(`arXiv:2504.06601v1`, Sections 5–7).

## Main declarations

- **Trigonometric and norm helpers**:
  `Papers.«arxiv-2504.06601».sin_pi_mul_div_ne_zero_of_Ico`,
  `Papers.«arxiv-2504.06601».norm_deriv_roundingKernel_two_pi_mul`,
  `Papers.«arxiv-2504.06601».roundingKernel_deriv_norm_sq`.
- **First derivatives**: `Papers.«arxiv-2504.06601».deriv_roundingKernel_zero`,
  `Papers.«arxiv-2504.06601».deriv_roundingKernel_two_pi_mul`,
  `Papers.«arxiv-2504.06601».deriv_centeredRoundingKernel_zero_of_even`,
  `Papers.«arxiv-2504.06601».deriv_centeredRoundingKernel_two_pi_mul_of_even`,
  `Papers.«arxiv-2504.06601».deriv_centeredRoundingKernel_zero_of_odd`,
  `Papers.«arxiv-2504.06601».deriv_centeredRoundingKernel_two_pi_mul_of_odd`,
  `Papers.«arxiv-2504.06601».deriv_centeredRoundingKernel_two_pi_mul_of_odd_sin`.
- **Second derivatives**:
  `Papers.«arxiv-2504.06601».iteratedDeriv_two_roundingKernel_zero`,
  `Papers.«arxiv-2504.06601».iteratedDeriv_two_roundingKernel_two_pi_mul`,
  `Papers.«arxiv-2504.06601».iteratedDeriv_two_centeredRoundingKernel_zero_of_even`,
  `Papers.«arxiv-2504.06601».iteratedDeriv_two_centeredRoundingKernel_two_pi_mul_of_even`,
  `Papers.«arxiv-2504.06601».iteratedDeriv_two_centeredRoundingKernel_zero_of_odd`,
  `Papers.«arxiv-2504.06601».iteratedDeriv_two_centeredRoundingKernel_two_pi_mul_of_odd`.

## Source correspondence

- `main.tex` (`arXiv:2504.06601v1`), Section 5 (`\label{Smean}`),
  `\eqref{m2}`–`\eqref{m3}`, `\eqref{w2e}`–`\eqref{w3o}`: first-derivative evaluations of
  `roundingKernel` and `centeredRoundingKernel` at `0` and `2πj` (`1 ≤ j < q`).
- Section 6 (`\label{SMM}`), `\eqref{e2}`–`\eqref{e3}`, `\eqref{em2}`–`\eqref{em3o}`:
  second-derivative evaluations of `roundingKernel` and `centeredRoundingKernel` at `0` and `2πj`
  (`1 ≤ j < q`).
- Section 7 (`\label{Sex}`), `\eqref{jw6}`: `norm_deriv_roundingKernel_two_pi_mul` and
  `roundingKernel_deriv_norm_sq`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2504_06601

/-! ### Trigonometric, exponential, and calculus helpers -/

private lemma sin_pi_mul_div_pos_of_Ico {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    0 < Real.sin (Real.pi * j / q) := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  have hq0 : (0 : ℝ) < q := by positivity
  have hj0R : (0 : ℝ) < j := by exact_mod_cast hj0
  have hjqR : (j : ℝ) < q := by exact_mod_cast hjq
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hj0R) hq0) ?_
  rw [div_lt_iff₀ hq0]
  nlinarith [Real.pi_pos]

/-- Nonvanishing of `Real.sin (Real.pi * j / q)` for `1 ≤ j < q`. -/
theorem sin_pi_mul_div_ne_zero_of_Ico {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    Real.sin (Real.pi * j / q) ≠ 0 :=
  (sin_pi_mul_div_pos_of_Ico hj0 hjq).ne'

private lemma exp_sub_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * hI

private lemma one_sub_exp_neg_two_mul_I (θ : ℝ) :
    1 - Complex.exp (-2 * (θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [← exp_sub_exp_neg_mul_I θ, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero,
    show -(θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = -2 * (θ : ℂ) * Complex.I by ring]

private lemma one_add_exp_neg_two_mul_I (θ : ℝ) :
    1 + Complex.exp (-2 * (θ : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.cos]
  calc
    1 + Complex.exp (-2 * (θ : ℂ) * Complex.I)
        = (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) *
            Complex.exp (-(θ : ℂ) * Complex.I) := by
          rw [add_mul, ← Complex.exp_add, ← Complex.exp_add,
            show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero,
            show -(θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = -2 * (θ : ℂ) * Complex.I by ring]
    _ = 2 * ((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2) *
          Complex.exp (-(θ : ℂ) * Complex.I) := by ring

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
      (c * Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_comm c] using (((hasDerivAt_id t).ofReal_comp.const_mul c).cexp)

private lemma contDiff_cexp_const_mul (n : WithTop ℕ∞) (c : ℂ) :
    ContDiff ℝ n (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma iteratedDeriv_cexp_const_mul (n : ℕ) (c : ℂ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t =
      c ^ n * Complex.exp (c * (t : ℂ)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv :
        deriv (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) =
          fun s : ℝ ↦ c * Complex.exp (c * (s : ℂ)) :=
      funext fun s ↦ (hasDerivAt_cexp_const_mul c s).deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih, pow_succ', mul_assoc]

private lemma deriv_exp_mul {h : ℝ → ℂ} {t : ℝ} (hh : DifferentiableAt ℝ h t) (c : ℂ) :
    deriv (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * h s) t =
      Complex.exp (c * (t : ℂ)) * (c * h t + deriv h t) := by
  have hexp := hasDerivAt_cexp_const_mul c t
  rw [deriv_fun_mul hexp.differentiableAt hh, hexp.deriv]
  ring

private lemma iteratedDeriv_two_mul {f g : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    iteratedDeriv 2 (fun s ↦ f s * g s) t =
      f t * iteratedDeriv 2 g t + 2 * deriv f t * deriv g t + iteratedDeriv 2 f t * g t := by
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, one_mul, iteratedDeriv_zero,
    iteratedDeriv_one]

private lemma iteratedDeriv_two_exp_mul {h : ℝ → ℂ} {t : ℝ} (hh : ContDiffAt ℝ 2 h t) (c : ℂ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * h s) t =
      Complex.exp (c * (t : ℂ)) * (c ^ 2 * h t + 2 * c * deriv h t + iteratedDeriv 2 h t) := by
  have hexp : ContDiffAt ℝ 2 (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) t :=
    (contDiff_cexp_const_mul _ c).contDiffAt
  rw [iteratedDeriv_two_mul hexp hh, (hasDerivAt_cexp_const_mul c t).deriv,
    iteratedDeriv_cexp_const_mul]
  ring

private lemma sum_range_natCast (q : ℕ) :
    2 * ∑ k ∈ Finset.range q, (k : ℂ) = (q : ℂ) * ((q : ℂ) - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_natCast_sq (q : ℕ) :
    6 * ∑ k ∈ Finset.range q, (k : ℂ) ^ 2 = (q : ℂ) * ((q : ℂ) - 1) * (2 * (q : ℂ) - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma iteratedDeriv_roundingKernel_zero (q n : ℕ) :
    iteratedDeriv n (roundingKernel q) 0 =
      (q : ℂ)⁻¹ * ∑ k ∈ Finset.range q, (-Complex.I * (k : ℂ) / (q : ℂ)) ^ n := by
  have hfun : roundingKernel q = fun t : ℝ ↦
      (q : ℂ)⁻¹ * ∑ k ∈ Finset.range q,
        Complex.exp ((-Complex.I * (k : ℂ) / (q : ℂ)) * (t : ℂ)) := by
    ext t
    rw [roundingKernel_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [iteratedDeriv_cexp_const_mul]
  · intro k _
    exact (contDiff_cexp_const_mul _ _).contDiffAt

private lemma exp_neg_two_pi_I_mul_nat (j : ℕ) :
    Complex.exp (-Complex.I * ((2 * Real.pi * j : ℝ) : ℂ)) = 1 := by
  have h : -Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) = (-j : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma roundingKernel_eventuallyEq_near_two_pi_mul {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    roundingKernel q =ᶠ[𝓝 (2 * Real.pi * j)] fun t : ℝ ↦
      (1 - Complex.exp (-Complex.I * (t : ℂ))) *
        ((q : ℂ) * (1 - Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))))⁻¹ := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  have hne : Complex.exp (-Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / (q : ℂ)) ≠ 1 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using exp_neg_I_div_ne_one_of_Ico hj0 hjq
  have hcont : ContinuousAt
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))) (2 * Real.pi * j) :=
    ((contDiff_cexp_const_mul ⊤ (-Complex.I / (q : ℂ))).continuous.congr fun t ↦ by
      congr 1; ring).continuousAt
  filter_upwards [hcont.eventually_ne hne] with t ht
  rw [roundingKernel_eq_one_sub_div hq ht, div_eq_mul_inv]

private lemma deriv_one_sub_cexp_neg_I (t : ℝ) :
    deriv (fun s : ℝ ↦ 1 - Complex.exp (-Complex.I * (s : ℂ))) t =
      Complex.I * Complex.exp (-Complex.I * (t : ℂ)) := by
  have h := (hasDerivAt_cexp_const_mul (-Complex.I) t).const_sub (1 : ℂ)
  simpa using h.deriv

private lemma deriv_one_sub_cexp_neg_I_two_pi_mul (j : ℕ) :
    deriv (fun s : ℝ ↦ 1 - Complex.exp (-Complex.I * (s : ℂ))) (2 * Real.pi * j) = Complex.I := by
  rw [deriv_one_sub_cexp_neg_I, exp_neg_two_pi_I_mul_nat, mul_one]

private lemma iteratedDeriv_two_one_sub_cexp_neg_I_two_pi_mul (j : ℕ) :
    iteratedDeriv 2 (fun s : ℝ ↦ 1 - Complex.exp (-Complex.I * (s : ℂ))) (2 * Real.pi * j) = 1 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, funext deriv_one_sub_cexp_neg_I,
    ((hasDerivAt_cexp_const_mul (-Complex.I) (2 * Real.pi * j)).const_mul Complex.I).deriv,
    exp_neg_two_pi_I_mul_nat]
  simp

private lemma denom_ne_zero_at_two_pi_mul {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    (q : ℂ) * (1 - Complex.exp (-Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / (q : ℂ))) ≠ 0 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : Complex.exp (-Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / (q : ℂ)) ≠ 1 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using exp_neg_I_div_ne_one_of_Ico hj0 hjq
  exact mul_ne_zero hqC (sub_ne_zero.mpr hne.symm)

private lemma hasDerivAt_inv_denom_two_pi_mul {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    HasDerivAt
      (fun t : ℝ ↦ ((q : ℂ) * (1 - Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))))⁻¹)
      (-(Complex.I * Complex.exp (-2 * Real.pi * Complex.I * j / q)) /
        ((q : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) ^ 2)
      (2 * Real.pi * j) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (q : ℂ) * (1 - Complex.exp (-Complex.I * (s : ℂ) / (q : ℂ))))
        (Complex.I * Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) / (q : ℂ)))
        ((-Complex.I / (q : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))) t := by
      have hfun : (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) / (q : ℂ))) =
          fun s : ℝ ↦ Complex.exp ((-Complex.I / (q : ℂ)) * (s : ℂ)) := by
        ext s; congr 1; ring
      rw [hfun]
      have hcexp := hasDerivAt_cexp_const_mul (-Complex.I / (q : ℂ)) t
      rwa [show (-Complex.I / (q : ℂ)) * (t : ℂ) = -Complex.I * (t : ℂ) / (q : ℂ) by ring] at hcexp
    have hmul := (hexp.const_sub (1 : ℂ)).const_mul (q : ℂ)
    convert hmul using 1
    field_simp [hqC]
  have hinv := (hbase (2 * Real.pi * j)).inv (denom_ne_zero_at_two_pi_mul hj0 hjq)
  convert hinv using 1
  rw [show -Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / (q : ℂ) =
    -2 * Real.pi * Complex.I * j / q by push_cast; ring]

private lemma contDiffAt_inv_denom_two_pi_mul {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    ContDiffAt ℝ 2
      (fun t : ℝ ↦ ((q : ℂ) * (1 - Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))))⁻¹)
      (2 * Real.pi * j) := by
  have hexp : ContDiffAt ℝ 2 (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ)))
      (2 * Real.pi * j) := by
    have hfun : (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) / (q : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((-Complex.I / (q : ℂ)) * (t : ℂ)) := by
      ext t; congr 1; ring
    rw [hfun]
    exact (contDiff_cexp_const_mul 2 (-Complex.I / (q : ℂ))).contDiffAt
  exact (contDiffAt_const.mul (contDiffAt_const.sub hexp)).inv
    (denom_ne_zero_at_two_pi_mul hj0 hjq)

/-! ### First derivatives of the auxiliary kernels -/

/-- First derivative of `roundingKernel q` at `0` for `1 ≤ q`. -/
theorem deriv_roundingKernel_zero {q : ℕ} (hq : 1 ≤ q) :
    deriv (roundingKernel q) 0 = -Complex.I * ((q - 1 : ℝ) / (2 * q)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← iteratedDeriv_one, iteratedDeriv_roundingKernel_zero]
  simp only [pow_one]
  have hfactor :
      ∑ k ∈ Finset.range q, (-Complex.I * (k : ℂ) / (q : ℂ)) =
        (-Complex.I / (q : ℂ)) * ∑ k ∈ Finset.range q, (k : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum : ∑ k ∈ Finset.range q, (k : ℂ) = (q : ℂ) * ((q : ℂ) - 1) / 2 := by
    linear_combination (sum_range_natCast q) / 2
  rw [hfactor, hsum]
  push_cast
  field_simp [hqC]

/-- First derivative of `roundingKernel q` at `2πj` for `1 ≤ j < q`. -/
theorem deriv_roundingKernel_two_pi_mul {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    deriv (roundingKernel q) (2 * Real.pi * j) =
      Complex.I / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) := by
  rw [(roundingKernel_eventuallyEq_near_two_pi_mul hj0 hjq).deriv_eq]
  have hN : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - Complex.exp (-Complex.I * (t : ℂ)))
      (2 * Real.pi * j) :=
    (contDiffAt_const.sub (contDiff_cexp_const_mul 1 (-Complex.I)).contDiffAt).differentiableAt
      one_ne_zero
  have hD := hasDerivAt_inv_denom_two_pi_mul hj0 hjq
  rw [deriv_fun_mul hN hD.differentiableAt, deriv_one_sub_cexp_neg_I_two_pi_mul,
    exp_neg_two_pi_I_mul_nat, sub_self, zero_mul, add_zero,
    show -Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / (q : ℂ) =
      -2 * Real.pi * Complex.I * j / q by push_cast; ring]
  ring

/-- Euclidean norm of `deriv (roundingKernel q) (2 * π * j)` for `1 ≤ j < q`. -/
theorem norm_deriv_roundingKernel_two_pi_mul {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    ‖deriv (roundingKernel q) (2 * Real.pi * j)‖ =
      1 / (2 * (q : ℝ) * Real.sin (Real.pi * j / q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (hj0.trans hjq.le)
  have hsin := sin_pi_mul_div_pos_of_Ico hj0 hjq
  have hexp :
      1 - Complex.exp (-2 * Real.pi * Complex.I * j / q) =
        2 * Complex.I * (Real.sin (Real.pi * j / q) : ℂ) *
          Complex.exp (-((Real.pi * j / q : ℝ) : ℂ) * Complex.I) := by
    rw [show -2 * Real.pi * Complex.I * j / q =
      -2 * ((Real.pi * j / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_sub_exp_neg_two_mul_I (Real.pi * j / q)
  rw [deriv_roundingKernel_two_pi_mul hj0 hjq, hexp, norm_div, norm_mul, Complex.norm_I,
    norm_natCast, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg hsin.le,
    show -((Real.pi * j / q : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi * j / q) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
  field_simp [hqR.ne', hsin.ne']

/-- Squared modulus `Complex.normSq` of `deriv (roundingKernel q) (2 * π * j)` for `1 ≤ j < q`. -/
theorem roundingKernel_deriv_norm_sq {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    Complex.normSq (deriv (roundingKernel q) (2 * Real.pi * j)) =
      1 / (4 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) := by
  rw [Complex.normSq_eq_norm_sq, norm_deriv_roundingKernel_two_pi_mul hj0 hjq]
  ring

/-- First derivative of `centeredRoundingKernel q` at `0` for even `q` (`1 ≤ q`). -/
theorem deriv_centeredRoundingKernel_zero_of_even {q : ℕ} (hq : 1 ≤ q) (heven : Even q) :
    deriv (centeredRoundingKernel q) 0 = Complex.I / (2 * q) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦ Complex.exp ((Complex.I / 2) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_even hq heven t]
    congr 2
    ring
  rw [hfun, deriv_exp_mul ((contDiff_roundingKernel q).differentiable one_ne_zero 0),
    roundingKernel_zero hq, deriv_roundingKernel_zero hq]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one]
  push_cast
  field_simp [hqC]
  ring

/-- First derivative of `centeredRoundingKernel q` at `2πj` for even `q` and `1 ≤ j < q`. -/
theorem deriv_centeredRoundingKernel_two_pi_mul_of_even {q j : ℕ} (heven : Even q)
    (hj0 : 1 ≤ j) (hjq : j < q) :
    deriv (centeredRoundingKernel q) (2 * Real.pi * j) =
      Complex.I * (-1 : ℂ) ^ j / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦ Complex.exp ((Complex.I / 2) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_even hq heven t]
    congr 2
    ring
  have hexp :
      Complex.exp ((Complex.I / 2) * ((2 * Real.pi * j : ℝ) : ℂ)) = (-1 : ℂ) ^ j := by
    have h : (Complex.I / 2) * ((2 * Real.pi * j : ℝ) : ℂ) = (j : ℕ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hfun, deriv_exp_mul ((contDiff_roundingKernel q).differentiable one_ne_zero _), hexp,
    roundingKernel_two_pi_mul_eq_zero hj0 hjq, mul_zero, zero_add,
    deriv_roundingKernel_two_pi_mul hj0 hjq]
  ring

/-- First derivative of `centeredRoundingKernel q` at `0` for odd `q`. -/
theorem deriv_centeredRoundingKernel_zero_of_odd {q : ℕ} (hodd : Odd q) :
    deriv (centeredRoundingKernel q) 0 = 0 := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt hodd.pos
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦
        Complex.exp ((Complex.I * ((q - 1 : ℝ) / (2 * q))) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_odd hq hodd t]
  rw [hfun, deriv_exp_mul ((contDiff_roundingKernel q).differentiable one_ne_zero 0),
    roundingKernel_zero hq, deriv_roundingKernel_zero hq]
  simp

/-- First derivative of `centeredRoundingKernel q` at `2πj` for odd `q` and `1 ≤ j < q`
(exponential denominator form). -/
theorem deriv_centeredRoundingKernel_two_pi_mul_of_odd {q j : ℕ} (hodd : Odd q)
    (hj0 : 1 ≤ j) (hjq : j < q) :
    deriv (centeredRoundingKernel q) (2 * Real.pi * j) =
      Complex.I * (-1 : ℂ) ^ j /
        (q * (Complex.exp (Real.pi * Complex.I * j / q) -
          Complex.exp (-Real.pi * Complex.I * j / q))) := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦
        Complex.exp ((Complex.I * ((q - 1 : ℝ) / (2 * q))) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_odd hq hodd t]
  have hexp :
      Complex.exp ((Complex.I * ((q - 1 : ℝ) / (2 * q))) * ((2 * Real.pi * j : ℝ) : ℂ)) =
        (-1 : ℂ) ^ j * Complex.exp (-Real.pi * Complex.I * j / q) := by
    have h :
        (Complex.I * ((q - 1 : ℝ) / (2 * q))) * ((2 * Real.pi * j : ℝ) : ℂ) =
          (j : ℕ) * (Real.pi * Complex.I) + (-Real.pi * Complex.I * j / q) := by
      push_cast
      field_simp [hqC]
      ring
    rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hfun, deriv_exp_mul ((contDiff_roundingKernel q).differentiable one_ne_zero _), hexp,
    roundingKernel_two_pi_mul_eq_zero hj0 hjq, mul_zero, zero_add,
    deriv_roundingKernel_two_pi_mul hj0 hjq]
  set e := Complex.exp (Real.pi * Complex.I * j / q)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have he_neg : Complex.exp (-Real.pi * Complex.I * j / q) = e⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  have he_neg2 : Complex.exp (-2 * Real.pi * Complex.I * j / q) = e⁻¹ ^ 2 := by
    rw [← he_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he_neg, he_neg2]
  have hden : e - e⁻¹ ≠ 0 := by
    have hsin : e - e⁻¹ = 2 * Complex.I * (Real.sin (Real.pi * j / q) : ℂ) := by
      have he_eq : e = Complex.exp (((Real.pi * j / q : ℝ) : ℂ) * Complex.I) := by
        simp only [e]; congr 1; push_cast; ring
      have he_neg_eq : e⁻¹ = Complex.exp (-((Real.pi * j / q : ℝ) : ℂ) * Complex.I) := by
        rw [he_eq, ← Complex.exp_neg]; congr 1; ring
      rw [he_neg_eq, he_eq, exp_sub_exp_neg_mul_I]
    rw [hsin]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (sin_pi_mul_div_ne_zero_of_Ico hj0 hjq))
  have h1e2 : 1 - e⁻¹ ^ 2 ≠ 0 := by
    intro h0
    apply hden
    have he2 : e ^ 2 = 1 := by
      field_simp [he] at h0
      linear_combination h0
    field_simp [he]
    rw [he2, sub_self, mul_zero]
  field_simp [hqC, he, hden, h1e2]

/-- First derivative of `centeredRoundingKernel q` at `2πj` for odd `q` and `1 ≤ j < q`
(sine denominator form). -/
theorem deriv_centeredRoundingKernel_two_pi_mul_of_odd_sin {q j : ℕ} (hodd : Odd q)
    (hj0 : 1 ≤ j) (hjq : j < q) :
    deriv (centeredRoundingKernel q) (2 * Real.pi * j) =
      (((-1 : ℝ) ^ j / (2 * q * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsinC : (Real.sin (Real.pi * j / q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pi_mul_div_ne_zero_of_Ico hj0 hjq)
  rw [deriv_centeredRoundingKernel_two_pi_mul_of_odd hodd hj0 hjq]
  have hexp :
      Complex.exp (Real.pi * Complex.I * j / q) - Complex.exp (-Real.pi * Complex.I * j / q) =
        2 * Complex.I * (Real.sin (Real.pi * j / q) : ℂ) := by
    rw [show Real.pi * Complex.I * j / q = ((Real.pi * j / q : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show -Real.pi * Complex.I * j / q = -((Real.pi * j / q : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact exp_sub_exp_neg_mul_I (Real.pi * j / q)
  rw [hexp]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  field_simp [hqC, hsinC, Complex.I_ne_zero]

/-! ### Second derivatives of the auxiliary kernels -/

/-- Second derivative of `roundingKernel q` at `0` for `1 ≤ q`. -/
theorem iteratedDeriv_two_roundingKernel_zero {q : ℕ} (hq : 1 ≤ q) :
    iteratedDeriv 2 (roundingKernel q) 0 = -((2 * (q : ℂ) ^ 2 - 3 * q + 1) / (6 * q ^ 2)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iteratedDeriv_roundingKernel_zero]
  have hfactor :
      ∑ k ∈ Finset.range q, (-Complex.I * (k : ℂ) / (q : ℂ)) ^ 2 =
        (-(q : ℂ) ^ 2)⁻¹ * ∑ k ∈ Finset.range q, (k : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, mul_pow, neg_pow_two, Complex.I_sq]
    field_simp [hqC]
  have hsum :
      ∑ k ∈ Finset.range q, (k : ℂ) ^ 2 = (q : ℂ) * ((q : ℂ) - 1) * (2 * (q : ℂ) - 1) / 6 := by
    linear_combination (sum_range_natCast_sq q) / 6
  rw [hfactor, hsum]
  field_simp [hqC]
  ring

/-- Second derivative of `roundingKernel q` at `2πj` for `1 ≤ j < q`. -/
theorem iteratedDeriv_two_roundingKernel_two_pi_mul {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    iteratedDeriv 2 (roundingKernel q) (2 * Real.pi * j) =
      1 / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) +
        2 * Complex.exp (-2 * Real.pi * Complex.I * j / q) /
          (q ^ 2 * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)) ^ 2) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(roundingKernel_eventuallyEq_near_two_pi_mul hj0 hjq).iteratedDeriv_eq 2]
  have hN : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 - Complex.exp (-Complex.I * (t : ℂ)))
      (2 * Real.pi * j) :=
    contDiffAt_const.sub (contDiff_cexp_const_mul 2 (-Complex.I)).contDiffAt
  have hD := contDiffAt_inv_denom_two_pi_mul hj0 hjq
  rw [iteratedDeriv_two_mul hN hD, deriv_one_sub_cexp_neg_I_two_pi_mul,
    iteratedDeriv_two_one_sub_cexp_neg_I_two_pi_mul,
    (hasDerivAt_inv_denom_two_pi_mul hj0 hjq).deriv,
    exp_neg_two_pi_I_mul_nat, sub_self, zero_mul, zero_add, one_mul,
    show -Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / (q : ℂ) =
      -2 * Real.pi * Complex.I * j / q by push_cast; ring]
  set w := Complex.exp (-2 * Real.pi * Complex.I * j / q)
  have h1w : 1 - w ≠ 0 := by
    have := denom_ne_zero_at_two_pi_mul hj0 hjq
    rw [show -Complex.I * ((2 * Real.pi * j : ℝ) : ℂ) / (q : ℂ) =
      -2 * Real.pi * Complex.I * j / q by push_cast; ring] at this
    exact (mul_ne_zero_iff.mp this).2
  field_simp [hqC, h1w]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Second derivative of `centeredRoundingKernel q` at `0` for even `q` (`1 ≤ q`). -/
theorem iteratedDeriv_two_centeredRoundingKernel_zero_of_even {q : ℕ} (hq : 1 ≤ q)
    (heven : Even q) :
    iteratedDeriv 2 (centeredRoundingKernel q) 0 = -(((q : ℂ) ^ 2 + 2) / (12 * q ^ 2)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦ Complex.exp ((Complex.I / 2) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_even hq heven t]
    congr 2
    ring
  rw [hfun, iteratedDeriv_two_exp_mul ((contDiff_roundingKernel q).contDiffAt),
    roundingKernel_zero hq, deriv_roundingKernel_zero hq, iteratedDeriv_two_roundingKernel_zero hq]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one]
  push_cast
  field_simp [hqC]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Second derivative of `centeredRoundingKernel q` at `2πj` for even `q` and `1 ≤ j < q`. -/
theorem iteratedDeriv_two_centeredRoundingKernel_two_pi_mul_of_even {q j : ℕ} (heven : Even q)
    (hj0 : 1 ≤ j) (hjq : j < q) :
    iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * j) =
      (((-1 : ℝ) ^ (j + 1) / (2 * q ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsinC : (Real.sin (Real.pi * j / q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pi_mul_div_ne_zero_of_Ico hj0 hjq)
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦ Complex.exp ((Complex.I / 2) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_even hq heven t]
    congr 2
    ring
  have hexp :
      Complex.exp ((Complex.I / 2) * ((2 * Real.pi * j : ℝ) : ℂ)) = (-1 : ℂ) ^ j := by
    have h : (Complex.I / 2) * ((2 * Real.pi * j : ℝ) : ℂ) = (j : ℕ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hfun, iteratedDeriv_two_exp_mul ((contDiff_roundingKernel q).contDiffAt), hexp,
    roundingKernel_two_pi_mul_eq_zero hj0 hjq, mul_zero, zero_add,
    deriv_roundingKernel_two_pi_mul hj0 hjq, iteratedDeriv_two_roundingKernel_two_pi_mul hj0 hjq]
  set e := Complex.exp (-((Real.pi * j / q : ℝ) : ℂ) * Complex.I)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hsub : 1 - Complex.exp (-2 * Real.pi * Complex.I * j / q) =
      2 * Complex.I * (Real.sin (Real.pi * j / q) : ℂ) * e := by
    rw [show -2 * Real.pi * Complex.I * j / q =
      -2 * ((Real.pi * j / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_sub_exp_neg_two_mul_I (Real.pi * j / q)
  have hw : Complex.exp (-2 * Real.pi * Complex.I * j / q) = e ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hsub, hw]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  field_simp [hqC, hsinC, he, Complex.I_ne_zero]
  rw [pow_succ]
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

/-- Second derivative of `centeredRoundingKernel q` at `0` for odd `q` (`1 ≤ q`). -/
theorem iteratedDeriv_two_centeredRoundingKernel_zero_of_odd {q : ℕ} (hq : 1 ≤ q)
    (hodd : Odd q) :
    iteratedDeriv 2 (centeredRoundingKernel q) 0 = -(((q : ℂ) ^ 2 - 1) / (12 * q ^ 2)) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦
        Complex.exp ((Complex.I * ((q - 1 : ℝ) / (2 * q))) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_odd hq hodd t]
  rw [hfun, iteratedDeriv_two_exp_mul ((contDiff_roundingKernel q).contDiffAt),
    roundingKernel_zero hq, deriv_roundingKernel_zero hq, iteratedDeriv_two_roundingKernel_zero hq]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one]
  push_cast
  field_simp [hqC]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Second derivative of `centeredRoundingKernel q` at `2πj` for odd `q` and `1 ≤ j < q`. -/
theorem iteratedDeriv_two_centeredRoundingKernel_two_pi_mul_of_odd {q j : ℕ} (hodd : Odd q)
    (hj0 : 1 ≤ j) (hjq : j < q) :
    iteratedDeriv 2 (centeredRoundingKernel q) (2 * Real.pi * j) =
      (((-1 : ℝ) ^ (j + 1) * Real.cos (Real.pi * j / q) /
        (2 * q ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsinC : (Real.sin (Real.pi * j / q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pi_mul_div_ne_zero_of_Ico hj0 hjq)
  have hfun : centeredRoundingKernel q =
      fun t : ℝ ↦
        Complex.exp ((Complex.I * ((q - 1 : ℝ) / (2 * q))) * (t : ℂ)) * roundingKernel q t := by
    ext t
    rw [centeredRoundingKernel_eq_mul_of_odd hq hodd t]
  have hexp :
      Complex.exp ((Complex.I * ((q - 1 : ℝ) / (2 * q))) * ((2 * Real.pi * j : ℝ) : ℂ)) =
        (-1 : ℂ) ^ j * Complex.exp (-((Real.pi * j / q : ℝ) : ℂ) * Complex.I) := by
    have h :
        (Complex.I * ((q - 1 : ℝ) / (2 * q))) * ((2 * Real.pi * j : ℝ) : ℂ) =
          (j : ℕ) * (Real.pi * Complex.I) + (-((Real.pi * j / q : ℝ) : ℂ) * Complex.I) := by
      push_cast
      field_simp [hqC]
      ring
    rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hfun, iteratedDeriv_two_exp_mul ((contDiff_roundingKernel q).contDiffAt), hexp,
    roundingKernel_two_pi_mul_eq_zero hj0 hjq, mul_zero, zero_add,
    deriv_roundingKernel_two_pi_mul hj0 hjq, iteratedDeriv_two_roundingKernel_two_pi_mul hj0 hjq]
  set e := Complex.exp (-((Real.pi * j / q : ℝ) : ℂ) * Complex.I)
  set s : ℂ := (Real.sin (Real.pi * j / q) : ℂ)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hsub : 1 - Complex.exp (-2 * Real.pi * Complex.I * j / q) = 2 * Complex.I * s * e := by
    rw [show -2 * Real.pi * Complex.I * j / q =
      -2 * ((Real.pi * j / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_sub_exp_neg_two_mul_I (Real.pi * j / q)
  have hw : Complex.exp (-2 * Real.pi * Complex.I * j / q) = e ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hadd : 1 + e ^ 2 = 2 * (Real.cos (Real.pi * j / q) : ℂ) * e := by
    rw [← hw, show -2 * Real.pi * Complex.I * j / q =
      -2 * ((Real.pi * j / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_exp_neg_two_mul_I (Real.pi * j / q)
  have h1e2 : 1 - e ^ 2 = 2 * Complex.I * s * e := by rw [← hw, hsub]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hsub, hw]
  have hsum :
      2 * (Complex.I * ((q - 1 : ℝ) / (2 * q))) * (Complex.I / (q * (2 * Complex.I * s * e))) +
        (1 / (q * (2 * Complex.I * s * e)) +
          2 * e ^ 2 / (q ^ 2 * (2 * Complex.I * s * e) ^ 2)) =
        (1 + e ^ 2) / (q ^ 2 * (2 * Complex.I * s * e) ^ 2) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
    field_simp [hqC, hsinC, he, Complex.I_ne_zero]
    ring_nf
    rw [hI3]
    linear_combination -h1e2
  rw [hsum, hadd]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  change (-1 : ℂ) ^ j * e *
      (2 * (Real.cos (Real.pi * j / q) : ℂ) * e /
        ((q : ℂ) ^ 2 * (2 * Complex.I * s * e) ^ 2)) =
    (-1 : ℂ) ^ (j + 1) * (Real.cos (Real.pi * j / q) : ℂ) / (2 * (q : ℂ) ^ 2 * s ^ 2)
  field_simp [hqC, hsinC, he, Complex.I_ne_zero]
  rw [pow_succ]
  ring_nf
  rw [Complex.I_sq]
  ring

end Papers.arxiv_2504_06601

end

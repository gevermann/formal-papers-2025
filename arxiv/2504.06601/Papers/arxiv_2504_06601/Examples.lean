module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "Rounding of discrete variables", arXiv:2504.06601 (arXiv:2504.06601v1),
https://arxiv.org/abs/2504.06601. Original paper copyright (c) 2025 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2504_06601.FirstSecondMoments

/-!
# Half-Integer Rounding, Uniform Grid Laws, and Trigonometric Sums

This module formalizes the half-integer (`q = 2`) rounding moment formulas and the uniform grid law
specializations (`U_q` and `\tilde{U}_q`) that yield the exact cosecant-squared sum
`∑_{j=1}^{q-1} 1 / sin^2(π j / q) = (q^2 - 1) / 3` (`arXiv:2504.06601v1`, Section 7).

## Main declarations

- **Half-integer rounding (`q = 2`)**:
  `Papers.«arxiv-2504.06601».ae_roundHalfUp_eq_ceil_of_two_mul`,
  `Papers.«arxiv-2504.06601».integral_floor_two_mul_eq`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_two_mul_eq`,
  `Papers.«arxiv-2504.06601».integral_ceil_two_mul_eq`,
  `Papers.«arxiv-2504.06601».integral_floor_sq_two_mul_eq`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_sq_two_mul_eq`,
  `Papers.«arxiv-2504.06601».integral_ceil_sq_two_mul_eq`.
- **Uniform grid law `U_q` and cosecant-squared sum**:
  `Papers.«arxiv-2504.06601».charFun_unifGridMeasure_two_pi_mul_eq_zero`,
  `Papers.«arxiv-2504.06601».integral_floor_unifGridMeasure_eq_zero`,
  `Papers.«arxiv-2504.06601».integral_floor_sq_unifGridMeasure_eq_zero`,
  `Papers.«arxiv-2504.06601».integral_unifGridMeasure_eq_of_floor`,
  `Papers.«arxiv-2504.06601».sum_roundingKernel_deriv_mul_charFun_unifGridMeasure`,
  `Papers.«arxiv-2504.06601».integral_sq_unifGridMeasure_eq`,
  `Papers.«arxiv-2504.06601».rounding_unifGridMeasure_sq_identity`,
  `Papers.«arxiv-2504.06601».sum_Ico_one_div_sin_sq`,
  `Papers.«arxiv-2504.06601».sum_Ico_one_div_sin_sq_lt`.
- **Centered uniform grid law `\tilde{U}_q` consistency**:
  `Papers.«arxiv-2504.06601».charFun_centeredUnifGridMeasure_two_pi_mul_eq_zero`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_centeredUnifGridMeasure_eq_zero`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_sq_centeredUnifGridMeasure_eq_zero`,
  `Papers.«arxiv-2504.06601».integral_sq_centeredUnifGridMeasure_of_even`,
  `Papers.«arxiv-2504.06601».integral_sq_centeredUnifGridMeasure_of_odd`,
  `Papers.«arxiv-2504.06601».rounding_centeredUnifGridMeasure_sq_identity_of_even`,
  `Papers.«arxiv-2504.06601».rounding_centeredUnifGridMeasure_sq_identity_of_odd`.

## Source correspondence

- `main.tex` (`arXiv:2504.06601v1`), Section 7 (`\label{Sex}`),
  Example `\ref{E2}` (`\eqref{jw1a}`–`\eqref{jw2b}`): `ae_roundHalfUp_eq_ceil_of_two_mul`,
  `integral_floor_two_mul_eq`, `integral_roundHalfUp_two_mul_eq`, `integral_ceil_two_mul_eq`,
  `integral_floor_sq_two_mul_eq`, `integral_roundHalfUp_sq_two_mul_eq`, and
  `integral_ceil_sq_two_mul_eq`.
- Section 7, Example `\ref{E0}` (`\eqref{jw3}`–`\eqref{jw8}`) and `\eqref{ew1}`:
  `charFun_unifGridMeasure_two_pi_mul_eq_zero`, `integral_floor_unifGridMeasure_eq_zero`,
  `integral_floor_sq_unifGridMeasure_eq_zero`, `integral_unifGridMeasure_eq_of_floor`,
  `sum_roundingKernel_deriv_mul_charFun_unifGridMeasure`, `integral_sq_unifGridMeasure_eq`,
  `rounding_unifGridMeasure_sq_identity`, `sum_Ico_one_div_sin_sq`, `sum_Ico_one_div_sin_sq_lt`,
  and the `\tilde{U}_q` second-moment specializations
  `integral_roundHalfUp_sq_centeredUnifGridMeasure_eq_zero`,
  `integral_sq_centeredUnifGridMeasure_of_even`, `integral_sq_centeredUnifGridMeasure_of_odd`,
  `rounding_centeredUnifGridMeasure_sq_identity_of_even`, and
  `rounding_centeredUnifGridMeasure_sq_identity_of_odd`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2504_06601

/-! ### Half-integer rounding (`q = 2`, Example `\ref{E2}`) -/

section HalfInteger

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma roundHalfUp_eq_ceil_of_two_mul {x : ℝ} {k : ℤ} (hx : (2 : ℝ) * x = k) :
    roundHalfUp x = ⌈x⌉ := by
  rw [roundHalfUp_eq_iff]
  have hlt : (⌈x⌉ : ℝ) - 1 < x := by linarith [Int.ceil_lt_add_one x]
  have hle : x ≤ ⌈x⌉ := Int.le_ceil x
  have hkZ : 2 * ⌈x⌉ - 2 < k := by
    have hR : ((2 * ⌈x⌉ - 2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hkZ' : (2 * (⌈x⌉ : ℝ) - 1 : ℝ) ≤ (k : ℝ) := by
    have hZ : 2 * ⌈x⌉ - 1 ≤ k := by omega
    have hR : ((2 * ⌈x⌉ - 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hZ
    push_cast at hR
    exact hR
  exact ⟨by linarith, by linarith⟩

private lemma exp_pi_I_div_two_simpl :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 2) = -1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

private lemma exp_neg_pi_I_div_two_simpl :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / 2) = -1 := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- If `2 * X` is almost surely an integer (so `X` takes values in `(1 / 2)ℤ` almost surely), then
`roundHalfUp (X ω)` agrees with `⌈X ω⌉` almost surely. -/
theorem ae_roundHalfUp_eq_ceil_of_two_mul {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (2 : ℝ) * X ω = k) :
    ∀ᵐ ω ∂P, roundHalfUp (X ω) = ⌈X ω⌉ := by
  filter_upwards [hX] with ω ⟨k, hk⟩
  exact roundHalfUp_eq_ceil_of_two_mul hk

/-- Mean of `⌊X⌋` for an integrable `(1 / 2)ℤ`-valued random variable `X`:
`E[⌊X⌋] = E[X] - 1 / 4 + φ_X(2π) / 4`. -/
theorem integral_floor_two_mul_eq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (2 : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (⌊X ω⌋ : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P - 1 / 4 + charFun (P.map X) (2 * Real.pi) / 4 := by
  have hX2 : ∀ᵐ ω ∂P, ∃ k : ℤ, ((2 : ℕ) : ℝ) * X ω = k := by simpa using hX
  rw [integral_floor_eq (by decide) hX2 hXi, Nat.Ico_succ_singleton, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [exp_neg_pi_I_div_two_simpl]
  ring

/-- Mean of `roundHalfUp X` for an integrable `(1 / 2)ℤ`-valued random variable `X`:
`E[roundHalfUp X] = E[X] + 1 / 4 - φ_X(2π) / 4`. -/
theorem integral_roundHalfUp_two_mul_eq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (2 : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P + 1 / 4 - charFun (P.map X) (2 * Real.pi) / 4 := by
  have hX2 : ∀ᵐ ω ∂P, ∃ k : ℤ, ((2 : ℕ) : ℝ) * X ω = k := by simpa using hX
  rw [integral_roundHalfUp_eq_of_even (by decide) even_two hX2 hXi,
    show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one, mul_one]
  rw [exp_neg_pi_I_div_two_simpl]
  ring

/-- Mean of `⌈X⌉` for an integrable `(1 / 2)ℤ`-valued random variable `X`:
`E[⌈X⌉] = E[X] + 1 / 4 - φ_X(2π) / 4`. -/
theorem integral_ceil_two_mul_eq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (2 : ℝ) * X ω = k) (hXi : Integrable X P) :
    ((∫ ω, (⌈X ω⌉ : ℝ) ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ∂P + 1 / 4 - charFun (P.map X) (2 * Real.pi) / 4 := by
  have hae : (fun ω ↦ (⌈X ω⌉ : ℝ)) =ᶠ[ae P] fun ω ↦ (roundHalfUp (X ω) : ℝ) := by
    filter_upwards [ae_roundHalfUp_eq_ceil_of_two_mul hX] with ω hω
    rw [hω]
  rw [integral_congr_ae hae, integral_roundHalfUp_two_mul_eq hX hXi]

/-- Second moment of `⌊X⌋` for a square-integrable `(1 / 2)ℤ`-valued random variable `X`:
`E[⌊X⌋^2] = E[X^2] + 1 / 8 - (1 / 2) E[X] - (i / 2) φ_X'(2π) - (1 / 8) φ_X(2π)`. -/
theorem integral_floor_sq_two_mul_eq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (2 : ℝ) * X ω = k) (hX2 : MemLp X 2 P) :
    ((∫ ω, (⌊X ω⌋ : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ^ 2 ∂P + 1 / 8 - 1 / 2 * ∫ ω, X ω ∂P -
        Complex.I / 2 * deriv (charFun (P.map X)) (2 * Real.pi) -
        1 / 8 * charFun (P.map X) (2 * Real.pi) := by
  have hXq : ∀ᵐ ω ∂P, ∃ k : ℤ, ((2 : ℕ) : ℝ) * X ω = k := by simpa using hX
  rw [integral_floor_sq_eq (by decide) hXq hX2, Nat.Ico_succ_singleton, Finset.sum_singleton,
    Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [exp_neg_pi_I_div_two_simpl]
  ring

/-- Second moment of `roundHalfUp X` for a square-integrable `(1 / 2)ℤ`-valued random variable `X`:
`E[(roundHalfUp X)^2] = E[X^2] + 1 / 8 + (1 / 2) E[X] + (i / 2) φ_X'(2π) - (1 / 8) φ_X(2π)`. -/
theorem integral_roundHalfUp_sq_two_mul_eq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (2 : ℝ) * X ω = k) (hX2 : MemLp X 2 P) :
    ((∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ^ 2 ∂P + 1 / 8 + 1 / 2 * ∫ ω, X ω ∂P +
        Complex.I / 2 * deriv (charFun (P.map X)) (2 * Real.pi) -
        1 / 8 * charFun (P.map X) (2 * Real.pi) := by
  have hXq : ∀ᵐ ω ∂P, ∃ k : ℤ, ((2 : ℕ) : ℝ) * X ω = k := by simpa using hX
  rw [integral_roundHalfUp_sq_eq_of_even (by decide) even_two hXq hX2,
    show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one, mul_one]
  rw [exp_neg_pi_I_div_two_simpl, Real.sin_pi_div_two]
  push_cast
  ring

/-- Second moment of `⌈X⌉` for a square-integrable `(1 / 2)ℤ`-valued random variable `X`, proved
directly from the mirror-symmetry ceiling formula `integral_ceil_sq_eq`:
`E[⌈X⌉^2] = E[X^2] + 1 / 8 + (1 / 2) E[X] + (i / 2) φ_X'(2π) - (1 / 8) φ_X(2π)`. -/
theorem integral_ceil_sq_two_mul_eq [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ k : ℤ, (2 : ℝ) * X ω = k) (hX2 : MemLp X 2 P) :
    ((∫ ω, (⌈X ω⌉ : ℝ) ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, X ω ^ 2 ∂P + 1 / 8 + 1 / 2 * ∫ ω, X ω ∂P +
        Complex.I / 2 * deriv (charFun (P.map X)) (2 * Real.pi) -
        1 / 8 * charFun (P.map X) (2 * Real.pi) := by
  have hXq : ∀ᵐ ω ∂P, ∃ k : ℤ, ((2 : ℕ) : ℝ) * X ω = k := by simpa using hX
  rw [integral_ceil_sq_eq (by decide) hXq hX2, Nat.Ico_succ_singleton, Finset.sum_singleton,
    Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
  rw [exp_pi_I_div_two_simpl]
  ring

end HalfInteger

/-! ### Complex conjugation calculus helpers -/

private lemma deriv_star_comp {f : ℝ → ℂ} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s : ℝ ↦ star (f s)) t = star (deriv f t) :=
  (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt)).deriv

private lemma iteratedDeriv_two_star_comp {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ star (f s)) t = star (iteratedDeriv 2 f t) := by
  have hdf0 : Differentiable ℝ f := hf.differentiable (by decide)
  have hdf1 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2.differentiable one_ne_zero
  rw [iteratedDeriv_succ', iteratedDeriv_one, funext (deriv_star_comp hdf0),
    deriv_star_comp hdf1, ← iteratedDeriv_one, ← iteratedDeriv_succ']

private lemma integral_sq_eq_of_charFun_eq_star {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {K : ℝ → ℂ} (hK : ContDiff ℝ 2 K) (hcf : ∀ t, charFun μ t = star (K t))
    {c : ℝ} (hc : iteratedDeriv 2 K 0 = -((c : ℝ) : ℂ)) :
    ∫ x : ℝ, x ^ 2 ∂μ = c := by
  have hid := iteratedDeriv_charFun_zero (n := 2) h2
  simp only [Complex.I_sq, neg_one_mul] at hid
  have hstar : iteratedDeriv 2 (charFun μ) 0 = -((c : ℝ) : ℂ) := by
    rw [funext hcf, iteratedDeriv_two_star_comp hK, hc, star_neg, Complex.star_def,
      Complex.conj_ofReal]
  exact Complex.ofReal_inj.mp (neg_inj.mp (hid.symm.trans hstar))

/-! ### Uniform grid law `U_q` and the cosecant-squared sum (Example `\ref{E0}`) -/

/-- The characteristic function of `unifGridMeasure q` vanishes at `2 * π * j` for `1 ≤ j < q`. -/
theorem charFun_unifGridMeasure_two_pi_mul_eq_zero {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    charFun (unifGridMeasure q) (2 * Real.pi * j) = 0 := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  rw [charFun_unifGridMeasure_eq_star hq, roundingKernel_two_pi_mul_eq_zero hj0 hjq, star_zero]

/-- Under `unifGridMeasure q` (`1 ≤ q`), the expected floor `∫ x, ⌊x⌋ ∂unifGridMeasure q` is `0`.
-/
theorem integral_floor_unifGridMeasure_eq_zero {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, (⌊x⌋ : ℝ) ∂unifGridMeasure q = 0 := by
  have hae : (fun x : ℝ ↦ (⌊x⌋ : ℝ)) =ᶠ[ae (unifGridMeasure q)] 0 := by
    filter_upwards [ae_unifGridMeasure_floor_eq_zero hq] with x hx
    simp [hx]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- Under `unifGridMeasure q` (`1 ≤ q`), the second moment `∫ x, ⌊x⌋^2 ∂unifGridMeasure q` is `0`.
-/
theorem integral_floor_sq_unifGridMeasure_eq_zero {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, (⌊x⌋ : ℝ) ^ 2 ∂unifGridMeasure q = 0 := by
  have hae : (fun x : ℝ ↦ (⌊x⌋ : ℝ) ^ 2) =ᶠ[ae (unifGridMeasure q)] 0 := by
    filter_upwards [ae_unifGridMeasure_floor_eq_zero hq] with x hx
    simp [hx]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- Derivation of `∫ x, x ∂unifGridMeasure q = (q - 1) / (2 * q)` for `1 ≤ q` from the Fourier
first-moment identity `integral_floor_eq` and `⌊U_q⌋ = 0` a.s. -/
theorem integral_unifGridMeasure_eq_of_floor {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, x ∂unifGridMeasure q = (q - 1 : ℝ) / (2 * q) := by
  have hprob := isProbabilityMeasure_unifGridMeasure hq
  have hXi : Integrable (id : ℝ → ℝ) (unifGridMeasure q) :=
    memLp_one_iff_integrable.mp (memLp_unifGridMeasure hq 1)
  have hfl := integral_floor_eq hq (ae_unifGridMeasure_grid hq) hXi
  rw [Measure.map_id'] at hfl
  rw [integral_floor_unifGridMeasure_eq_zero hq, Complex.ofReal_zero] at hfl
  have hsum :
      ∑ j ∈ Finset.Ico 1 q,
          (1 / ((q : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            charFun (unifGridMeasure q) (2 * Real.pi * j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [charFun_unifGridMeasure_two_pi_mul_eq_zero hj.1 hj.2, mul_zero]
  rw [hsum, add_zero] at hfl
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heqC : ((∫ x, x ∂unifGridMeasure q : ℝ) : ℂ) = (((q - 1 : ℝ) / (2 * q) : ℝ) : ℂ) := by
    push_cast
    field_simp [hqC] at hfl ⊢
    linear_combination -hfl
  exact Complex.ofReal_inj.mp heqC

/-- Evaluation of the derivative-kernel sum for `unifGridMeasure q` (`1 ≤ q`) as a cosecant-squared
sum: `(1 / (4 * q^2)) * ∑_{j=1}^{q-1} 1 / sin^2(π j / q)`. -/
theorem sum_roundingKernel_deriv_mul_charFun_unifGridMeasure {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Ico 1 q,
        (Complex.I / (q * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
          deriv (charFun (unifGridMeasure q)) (2 * Real.pi * j) =
      ((1 / (4 * (q : ℝ) ^ 2) *
        ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 : ℝ) : ℂ) := by
  have hcf : charFun (unifGridMeasure q) = fun t ↦ star (roundingKernel q t) :=
    funext (charFun_unifGridMeasure_eq_star hq)
  have hdcf (t : ℝ) :
      deriv (charFun (unifGridMeasure q)) t = star (deriv (roundingKernel q) t) := by
    rw [hcf]
    exact deriv_star_comp ((contDiff_roundingKernel q).differentiable one_ne_zero) t
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [← deriv_roundingKernel_two_pi_mul hj.1 hj.2, hdcf, Complex.star_def, Complex.mul_conj,
    roundingKernel_deriv_norm_sq hj.1 hj.2]
  push_cast
  ring

/-- Second moment of `unifGridMeasure q` (`1 ≤ q`), proved via `-φ_{U_q}''(0) = -star (h_q''(0))`:
`∫ x, x^2 ∂unifGridMeasure q = (2 * q^2 - 3 * q + 1) / (6 * q^2)`. -/
theorem integral_sq_unifGridMeasure_eq {q : ℕ} (hq : 1 ≤ q) :
    ∫ x : ℝ, x ^ 2 ∂unifGridMeasure q = (2 * (q : ℝ) ^ 2 - 3 * q + 1) / (6 * q ^ 2) := by
  have hprob := isProbabilityMeasure_unifGridMeasure hq
  refine integral_sq_eq_of_charFun_eq_star (memLp_unifGridMeasure hq 2)
    (contDiff_roundingKernel q) (charFun_unifGridMeasure_eq_star hq) ?_
  rw [iteratedDeriv_two_roundingKernel_zero hq]
  push_cast
  rfl

/-- Specialization of the floor second-moment formula `integral_floor_sq_eq` to
`unifGridMeasure q` (`1 ≤ q`), linking `∫ x, x^2 ∂unifGridMeasure q` and the cosecant-squared sum.
-/
theorem rounding_unifGridMeasure_sq_identity {q : ℕ} (hq : 1 ≤ q) :
    (0 : ℝ) =
      ∫ x : ℝ, x ^ 2 ∂unifGridMeasure q + (2 * (q : ℝ) ^ 2 - 3 * q + 1) / (6 * q ^ 2) -
        (q - 1 : ℝ) ^ 2 / (2 * q ^ 2) -
        (1 / (2 * q ^ 2)) * ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 := by
  have hprob := isProbabilityMeasure_unifGridMeasure hq
  have hmom := integral_floor_sq_eq hq (ae_unifGridMeasure_grid hq) (memLp_unifGridMeasure hq 2)
  rw [Measure.map_id'] at hmom
  have hsum2 :
      ∑ j ∈ Finset.Ico 1 q,
          (1 / ((q : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q))) +
            2 * Complex.exp (-2 * Real.pi * Complex.I * j / q) /
              ((q : ℂ) ^ 2 * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)) ^ 2)) *
            charFun (unifGridMeasure q) (2 * Real.pi * j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [charFun_unifGridMeasure_two_pi_mul_eq_zero hj.1 hj.2, mul_zero]
  rw [integral_floor_sq_unifGridMeasure_eq_zero hq, integral_unifGridMeasure_eq_of_floor hq,
    sum_roundingKernel_deriv_mul_charFun_unifGridMeasure hq, hsum2, sub_zero] at hmom
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Complex.ofReal_inj.mp
  push_cast at hmom ⊢
  rw [hmom]
  field_simp [hqC]
  ring

/-- Exact finite cosecant-squared sum for `1 ≤ q`:
`∑_{j=1}^{q-1} 1 / sin^2(π j / q) = (q^2 - 1) / 3`. -/
theorem sum_Ico_one_div_sin_sq {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 = ((q : ℝ) ^ 2 - 1) / 3 := by
  have hid := rounding_unifGridMeasure_sq_identity hq
  rw [integral_sq_unifGridMeasure_eq hq] at hid
  have hqR : (q : ℝ) ≠ 0 := by positivity
  field_simp [hqR] at hid ⊢
  linarith

/-- Strict upper bound `∑_{j=1}^{q-1} 1 / sin^2(π j / q) < q^2 / 3` for `1 ≤ q`. -/
theorem sum_Ico_one_div_sin_sq_lt {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 < (q : ℝ) ^ 2 / 3 := by
  rw [sum_Ico_one_div_sin_sq hq]
  linarith

/-! ### Centered uniform grid law `\tilde{U}_q` consistency -/

/-- The characteristic function of `centeredUnifGridMeasure q` vanishes at `2 * π * j` for
`1 ≤ j < q`. -/
theorem charFun_centeredUnifGridMeasure_two_pi_mul_eq_zero {q j : ℕ} (hj0 : 1 ≤ j) (hjq : j < q) :
    charFun (centeredUnifGridMeasure q) (2 * Real.pi * j) = 0 := by
  have hq : 1 ≤ q := hj0.trans hjq.le
  rw [charFun_centeredUnifGridMeasure_eq_star hq,
    centeredRoundingKernel_two_pi_mul_eq_zero hj0 hjq, star_zero]

/-- Under `centeredUnifGridMeasure q` (`1 ≤ q`), `∫ x, roundHalfUp x ∂centeredUnifGridMeasure q`
is `0`. -/
theorem integral_roundHalfUp_centeredUnifGridMeasure_eq_zero {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, (roundHalfUp x : ℝ) ∂centeredUnifGridMeasure q = 0 := by
  have hae : (fun x : ℝ ↦ (roundHalfUp x : ℝ)) =ᶠ[ae (centeredUnifGridMeasure q)] 0 := by
    filter_upwards [ae_centeredUnifGridMeasure_roundHalfUp_eq_zero hq] with x hx
    simp [hx]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- Under `centeredUnifGridMeasure q` (`1 ≤ q`),
`∫ x, (roundHalfUp x)^2 ∂centeredUnifGridMeasure q` is `0`. -/
theorem integral_roundHalfUp_sq_centeredUnifGridMeasure_eq_zero {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, (roundHalfUp x : ℝ) ^ 2 ∂centeredUnifGridMeasure q = 0 := by
  have hae : (fun x : ℝ ↦ (roundHalfUp x : ℝ) ^ 2) =ᶠ[ae (centeredUnifGridMeasure q)] 0 := by
    filter_upwards [ae_centeredUnifGridMeasure_roundHalfUp_eq_zero hq] with x hx
    simp [hx]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- Second moment of `centeredUnifGridMeasure q` when `q` is even (`1 ≤ q`):
`∫ x, x^2 ∂centeredUnifGridMeasure q = (q^2 + 2) / (12 * q^2)`. -/
theorem integral_sq_centeredUnifGridMeasure_of_even {q : ℕ} (hq : 1 ≤ q) (heven : Even q) :
    ∫ x : ℝ, x ^ 2 ∂centeredUnifGridMeasure q = ((q : ℝ) ^ 2 + 2) / (12 * q ^ 2) := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  refine integral_sq_eq_of_charFun_eq_star (memLp_centeredUnifGridMeasure hq 2)
    (contDiff_centeredRoundingKernel q) (charFun_centeredUnifGridMeasure_eq_star hq) ?_
  rw [iteratedDeriv_two_centeredRoundingKernel_zero_of_even hq heven]
  push_cast
  rfl

/-- Second moment of `centeredUnifGridMeasure q` when `q` is odd:
`∫ x, x^2 ∂centeredUnifGridMeasure q = (q^2 - 1) / (12 * q^2)`. -/
theorem integral_sq_centeredUnifGridMeasure_of_odd {q : ℕ} (hodd : Odd q) :
    ∫ x : ℝ, x ^ 2 ∂centeredUnifGridMeasure q = ((q : ℝ) ^ 2 - 1) / (12 * q ^ 2) := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt hodd.pos
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  refine integral_sq_eq_of_charFun_eq_star (memLp_centeredUnifGridMeasure hq 2)
    (contDiff_centeredRoundingKernel q) (charFun_centeredUnifGridMeasure_eq_star hq) ?_
  rw [iteratedDeriv_two_centeredRoundingKernel_zero_of_odd hq hodd]
  push_cast
  rfl

/-- Specialization of `integral_roundHalfUp_sq_eq_of_even` to `centeredUnifGridMeasure q` for even
`q` (`1 ≤ q`), yielding both the `\tilde{U}_q` second-moment identity and an independent derivation
of `∑_{j=1}^{q-1} 1 / sin^2(π j / q) = (q^2 - 1) / 3`. -/
theorem rounding_centeredUnifGridMeasure_sq_identity_of_even {q : ℕ} (hq : 1 ≤ q)
    (heven : Even q) :
    (0 : ℝ) =
      ∫ x : ℝ, x ^ 2 ∂centeredUnifGridMeasure q + 1 / 12 + 1 / (6 * (q : ℝ) ^ 2) -
        1 / (2 * (q : ℝ) ^ 2) -
        (1 / (2 * (q : ℝ) ^ 2)) * ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 ∧
      ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 = ((q : ℝ) ^ 2 - 1) / 3 := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  have hmom := integral_roundHalfUp_sq_eq_of_even hq heven
    (ae_centeredUnifGridMeasure_grid hq) (memLp_centeredUnifGridMeasure hq 2)
  rw [Measure.map_id'] at hmom
  have hcf : charFun (centeredUnifGridMeasure q) = fun t ↦ star (centeredRoundingKernel q t) :=
    funext (charFun_centeredUnifGridMeasure_eq_star hq)
  have hdcf (t : ℝ) :
      deriv (charFun (centeredUnifGridMeasure q)) t =
        star (deriv (centeredRoundingKernel q) t) := by
    rw [hcf]
    exact deriv_star_comp ((contDiff_centeredRoundingKernel q).differentiable one_ne_zero) t
  have hsum1 :
      ∑ j ∈ Finset.Ico 1 q,
          (Complex.I * (-1 : ℂ) ^ j /
            ((q : ℂ) * (1 - Complex.exp (-2 * Real.pi * Complex.I * j / q)))) *
            deriv (charFun (centeredUnifGridMeasure q)) (2 * Real.pi * j) =
        ((1 / (4 * (q : ℝ) ^ 2) *
          ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hd_eq :
        deriv (centeredRoundingKernel q) (2 * Real.pi * j) =
          (-1 : ℂ) ^ j * deriv (roundingKernel q) (2 * Real.pi * j) := by
      rw [deriv_centeredRoundingKernel_two_pi_mul_of_even heven hj.1 hj.2,
        deriv_roundingKernel_two_pi_mul hj.1 hj.2]
      ring
    rw [← deriv_centeredRoundingKernel_two_pi_mul_of_even heven hj.1 hj.2, hdcf, Complex.star_def,
      Complex.mul_conj, hd_eq, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow,
      one_mul, roundingKernel_deriv_norm_sq hj.1 hj.2]
    push_cast
    ring
  have hsum2 :
      ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
            charFun (centeredUnifGridMeasure q) (2 * Real.pi * j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [charFun_centeredUnifGridMeasure_two_pi_mul_eq_zero hj.1 hj.2, mul_zero]
  rw [integral_roundHalfUp_sq_centeredUnifGridMeasure_eq_zero hq,
    integral_centeredUnifGridMeasure_of_even hq heven, hsum1, hsum2, add_zero] at hmom
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid : (0 : ℝ) =
      ∫ x : ℝ, x ^ 2 ∂centeredUnifGridMeasure q + 1 / 12 + 1 / (6 * (q : ℝ) ^ 2) -
        1 / (2 * (q : ℝ) ^ 2) -
        (1 / (2 * (q : ℝ) ^ 2)) * ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 := by
    apply Complex.ofReal_inj.mp
    push_cast at hmom ⊢
    rw [hmom]
    field_simp [hqC]
    ring
  refine ⟨hid, ?_⟩
  rw [integral_sq_centeredUnifGridMeasure_of_even hq heven] at hid
  have hqR : (q : ℝ) ≠ 0 := by positivity
  field_simp [hqR] at hid ⊢
  linarith

/-- Specialization of `integral_roundHalfUp_sq_eq_of_odd` to `centeredUnifGridMeasure q` for odd
`q`, yielding both the `\tilde{U}_q` second-moment identity and an independent derivation of
`∑_{j=1}^{q-1} 1 / sin^2(π j / q) = (q^2 - 1) / 3`. -/
theorem rounding_centeredUnifGridMeasure_sq_identity_of_odd {q : ℕ} (hodd : Odd q) :
    (0 : ℝ) =
      ∫ x : ℝ, x ^ 2 ∂centeredUnifGridMeasure q + 1 / 12 - 1 / (12 * (q : ℝ) ^ 2) -
        (1 / (2 * (q : ℝ) ^ 2)) * ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 ∧
      ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 = ((q : ℝ) ^ 2 - 1) / 3 := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt hodd.pos
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  have hmom := integral_roundHalfUp_sq_eq_of_odd hodd
    (ae_centeredUnifGridMeasure_grid hq) (memLp_centeredUnifGridMeasure hq 2)
  rw [Measure.map_id'] at hmom
  have hcf : charFun (centeredUnifGridMeasure q) = fun t ↦ star (centeredRoundingKernel q t) :=
    funext (charFun_centeredUnifGridMeasure_eq_star hq)
  have hdcf (t : ℝ) :
      deriv (charFun (centeredUnifGridMeasure q)) t =
        star (deriv (centeredRoundingKernel q) t) := by
    rw [hcf]
    exact deriv_star_comp ((contDiff_centeredRoundingKernel q).differentiable one_ne_zero) t
  have hsum1 :
      ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            deriv (charFun (centeredUnifGridMeasure q)) (2 * Real.pi * j) =
        ((1 / (2 * (q : ℝ) ^ 2) *
          ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [hdcf, deriv_centeredRoundingKernel_two_pi_mul_of_odd_sin hodd hj.1 hj.2,
      Complex.star_def, Complex.conj_ofReal]
    have hpow : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
      rw [← pow_add, ← two_mul, even_two_mul j |>.neg_one_pow]
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      ((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q))) *
          ((-1 : ℝ) ^ j / (2 * (q : ℝ) * Real.sin (Real.pi * j / q)))
          = (((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j)) /
              (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) := by ring
      _ = 1 / (2 * (q : ℝ) ^ 2) * (1 / Real.sin (Real.pi * j / q) ^ 2) := by
          rw [hpow]; ring
  have hsum2 :
      ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
            charFun (centeredUnifGridMeasure q) (2 * Real.pi * j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [charFun_centeredUnifGridMeasure_two_pi_mul_eq_zero hj.1 hj.2, mul_zero]
  rw [integral_roundHalfUp_sq_centeredUnifGridMeasure_eq_zero hq, hsum1, hsum2, add_zero] at hmom
  have hid : (0 : ℝ) =
      ∫ x : ℝ, x ^ 2 ∂centeredUnifGridMeasure q + 1 / 12 - 1 / (12 * (q : ℝ) ^ 2) -
        (1 / (2 * (q : ℝ) ^ 2)) * ∑ j ∈ Finset.Ico 1 q, 1 / Real.sin (Real.pi * j / q) ^ 2 := by
    apply Complex.ofReal_inj.mp
    push_cast at hmom ⊢
    exact hmom
  refine ⟨hid, ?_⟩
  rw [integral_sq_centeredUnifGridMeasure_of_odd hodd] at hid
  have hqR : (q : ℝ) ≠ 0 := by positivity
  field_simp [hqR] at hid ⊢
  linarith

end Papers.arxiv_2504_06601

end

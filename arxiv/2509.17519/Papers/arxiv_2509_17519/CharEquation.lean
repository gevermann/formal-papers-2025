module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruqaya Hussein, Sergey Kryzhevich, Khosro
   Tajbakhsh, "Residual fertility and delay in sterile insect population dynamics",
   arXiv:2509.17519v1, https://arxiv.org/abs/2509.17519. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayDifferential.Quasipolynomial
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2509_17519.Model

/-!
# Positive-Equilibrium Characteristic Quasipolynomial and Zero-Delay Routh–Hurwitz `(H2)`

Formalization of the Section 4 positive-equilibrium characteristic quasipolynomial eq. (4.7)–(4.8),
the Ruan–Wei right-half-plane zero-count invariance Lemma 1 (`ODE.ruanWei_rhpZeroCount_eq`), and
the zero-delay Routh–Hurwitz criterion eq. (4.9) / `(H2)` around an arbitrary reference state `e`.

## Main declarations

* **Characteristic quasipolynomial coefficients & formulas**:
  `Papers.arxiv_2509_17519.delta1`–`delta7`, `Papers.arxiv_2509_17519.posCharPoly`,
  `Papers.arxiv_2509_17519.posCharPolyShifted`,
  `Papers.arxiv_2509_17519.posCharPolyShifted_eq_mul_exp`,
  `Papers.arxiv_2509_17519.posCharPolyShifted_eq_zero_iff`,
  `Papers.arxiv_2509_17519.discreteDelayCharFun_sitJac_eq`,
  `Papers.arxiv_2509_17519.posCharPoly_conj`.
* **Ruan–Wei two-delay representation & Lemma 1**:
  `Papers.arxiv_2509_17519.sitQuasipolyCoeffs`,
  `Papers.arxiv_2509_17519.posCharPoly_eq_retardedQuasipoly`,
  `Papers.arxiv_2509_17519.posCharPoly_eq_retardedQuasipoly_fn`,
  `Papers.arxiv_2509_17519.posCharPoly_ruanWei_rhpZeroCount_eq`,
  `Papers.arxiv_2509_17519.posCharPoly_ruanWei_forall_re_neg`.
* **Zero-delay Routh–Hurwitz `(H2)`**: `Papers.arxiv_2509_17519.CondH2`,
  `Papers.arxiv_2509_17519.posCharPoly_zero_delay`,
  `Papers.arxiv_2509_17519.forall_re_neg_posCharPoly_zero_iff_condH2`,
  `Papers.arxiv_2509_17519.isHurwitzStable_sitJac_iff_condH2`,
  `Papers.arxiv_2509_17519.posCharPoly_zero_ne_zero_of_condH2`.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1), Section 4 (lines 298–360):
- eq. `\label{4.7}`–`\label{4.8}` and Lemma `\label{lemm.eq}`: `delta1`–`delta7`, `posCharPoly`,
  `posCharPolyShifted`, `discreteDelayCharFun_sitJac_eq`, `posCharPoly_eq_retardedQuasipoly`,
  `posCharPoly_ruanWei_rhpZeroCount_eq`, `posCharPoly_ruanWei_forall_re_neg`.
- Case (a), eq. `\label{4.9}` and `\label{h2}`: `CondH2`,
  `forall_re_neg_posCharPoly_zero_iff_condH2`, `isHurwitzStable_sitJac_iff_condH2`,
  `posCharPoly_zero_ne_zero_of_condH2`.

## Formalization Notes

None.
-/

public section

open Filter Set

namespace Papers.arxiv_2509_17519

noncomputable section

section CharacteristicEquation

/-- Coefficient `δ₁` in the positive-equilibrium characteristic equation (4.7). -/
def delta1 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  coeffA2 p e * coeffB6 p e * coeffC2 p e + coeffA3 p e * coeffB4 p e * coeffC3 p e -
    coeffA2 p e * coeffB7 p e * coeffC3 p e - coeffA3 p e * coeffB6 p e * coeffC8 p e

/-- Coefficient `δ₂` in the positive-equilibrium characteristic equation (4.7). -/
def delta2 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -coeffA3 p e * coeffB4 p e + coeffA2 p e * coeffB7 p e + coeffA2 p e * coeffC3 p e -
    coeffB6 p e * coeffC2 p e + coeffB7 p e * coeffC3 p e

/-- Coefficient `δ₃` in the positive-equilibrium characteristic equation (4.7). -/
def delta3 (p : Parameters) (e : Fin 3 → ℝ) : ℝ := -coeffA2 p e - coeffB7 p e - coeffC3 p e

/-- Coefficient `δ₄` in the positive-equilibrium characteristic equation (4.7). -/
def delta4 (p : Parameters) (e : Fin 3 → ℝ) : ℝ := -coeffA4 p e * coeffC8 p e

/-- Coefficient `δ₅` in the positive-equilibrium characteristic equation (4.7). -/
def delta5 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -coeffA4 p e * coeffB4 p e * coeffC2 p e - coeffA3 p e * coeffB6 p e * coeffC4 p e +
    coeffA4 p e * coeffB7 p e * coeffC8 p e

/-- Coefficient `δ₆` in the positive-equilibrium characteristic equation (4.7). -/
def delta6 (p : Parameters) (e : Fin 3 → ℝ) : ℝ := -coeffA4 p e * coeffC4 p e

/-- Coefficient `δ₇` in the positive-equilibrium characteristic equation (4.7). -/
def delta7 (p : Parameters) (e : Fin 3 → ℝ) : ℝ := coeffA4 p e * coeffB7 p e * coeffC4 p e

lemma delta1_def (p : Parameters) (e : Fin 3 → ℝ) :
    delta1 p e = coeffA2 p e * coeffB6 p e * coeffC2 p e +
      coeffA3 p e * coeffB4 p e * coeffC3 p e - coeffA2 p e * coeffB7 p e * coeffC3 p e -
      coeffA3 p e * coeffB6 p e * coeffC8 p e := by
  rfl

lemma delta2_def (p : Parameters) (e : Fin 3 → ℝ) :
    delta2 p e = -coeffA3 p e * coeffB4 p e + coeffA2 p e * coeffB7 p e +
      coeffA2 p e * coeffC3 p e - coeffB6 p e * coeffC2 p e + coeffB7 p e * coeffC3 p e := by
  rfl

lemma delta3_def (p : Parameters) (e : Fin 3 → ℝ) :
    delta3 p e = -coeffA2 p e - coeffB7 p e - coeffC3 p e := by
  rfl

lemma delta4_def (p : Parameters) (e : Fin 3 → ℝ) :
    delta4 p e = -coeffA4 p e * coeffC8 p e := by
  rfl

lemma delta5_def (p : Parameters) (e : Fin 3 → ℝ) :
    delta5 p e = -coeffA4 p e * coeffB4 p e * coeffC2 p e -
      coeffA3 p e * coeffB6 p e * coeffC4 p e + coeffA4 p e * coeffB7 p e * coeffC8 p e := by
  rfl

lemma delta6_def (p : Parameters) (e : Fin 3 → ℝ) :
    delta6 p e = -coeffA4 p e * coeffC4 p e := by
  rfl

lemma delta7_def (p : Parameters) (e : Fin 3 → ℝ) :
    delta7 p e = coeffA4 p e * coeffB7 p e * coeffC4 p e := by
  rfl

/-- Characteristic quasipolynomial eq. (4.7) of the linearized sterile insect model around `e`. -/
def posCharPoly (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2 +
    ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) +
    ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ))

lemma posCharPoly_def (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) :
    posCharPoly p e τ = fun z ↦
      z ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2 +
        ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) +
        ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ)) := by
  rfl

@[simp, grind =]
lemma posCharPoly_apply (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharPoly p e τ z =
      z ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2 +
        ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) +
        ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-2 * z * (τ : ℂ)) := by
  rfl

/-- Shifted characteristic quasipolynomial eq. (4.8), obtained by multiplying `posCharPoly` by
`exp (z * τ)`. -/
def posCharPolyShifted (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  (z ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2) *
      Complex.exp (z * (τ : ℂ)) +
    ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) +
    ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-z * (τ : ℂ))

lemma posCharPolyShifted_def (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) :
    posCharPolyShifted p e τ = fun z ↦
      (z ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2) *
          Complex.exp (z * (τ : ℂ)) +
        ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) +
        ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) := by
  rfl

@[simp, grind =]
lemma posCharPolyShifted_apply (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharPolyShifted p e τ z =
      (z ^ 3 + (delta1 p e : ℂ) + (delta2 p e : ℂ) * z + (delta3 p e : ℂ) * z ^ 2) *
          Complex.exp (z * (τ : ℂ)) +
        ((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) +
        ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * Complex.exp (-z * (τ : ℂ)) := by
  rfl

/-- `posCharPolyShifted` equals `posCharPoly * exp (z * τ)`. -/
theorem posCharPolyShifted_eq_mul_exp (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharPolyShifted p e τ z = posCharPoly p e τ z * Complex.exp (z * (τ : ℂ)) := by
  have h1 : Complex.exp (-z * (τ : ℂ)) * Complex.exp (z * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (-2 * z * (τ : ℂ)) * Complex.exp (z * (τ : ℂ)) =
      Complex.exp (-z * (τ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [posCharPolyShifted_apply, posCharPoly_apply]
  linear_combination -((delta4 p e : ℂ) * z + (delta5 p e : ℂ)) * h1 -
    ((delta6 p e : ℂ) * z + (delta7 p e : ℂ)) * h2

/-- Vanishing equivalence between eq. (4.8) and eq. (4.7). -/
theorem posCharPolyShifted_eq_zero_iff (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharPolyShifted p e τ z = 0 ↔ posCharPoly p e τ z = 0 := by
  rw [posCharPolyShifted_eq_mul_exp, mul_eq_zero]
  exact ⟨fun h ↦ h.elim id fun hexp ↦ absurd hexp (Complex.exp_ne_zero _), Or.inl⟩

/-- **Exact characteristic determinant identity**: `det (z I - sitJac0 - exp (-z τ) sitJac1)`
equals `posCharPoly p e τ z` for all `p, e, τ, z`. -/
theorem discreteDelayCharFun_sitJac_eq (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    ODE.discreteDelayCharFun (sitJac0 p e) (sitJac1 p e) τ z = posCharPoly p e τ z := by
  rw [congrFun (ODE.discreteDelayCharFun_def (sitJac0 p e) (sitJac1 p e) τ) z,
    Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
    sitJac0_zero_zero, sitJac0_zero_one, sitJac0_zero_two, sitJac0_one_zero, sitJac0_one_one,
    sitJac0_one_two, sitJac0_two_zero, sitJac0_two_one, sitJac0_two_two, sitJac1_zero_zero,
    sitJac1_zero_one, sitJac1_zero_two, sitJac1_one_zero, sitJac1_one_one, sitJac1_one_two,
    sitJac1_two_zero, sitJac1_two_one, sitJac1_two_two, Fin.isValue]
  have hexp2 : Complex.exp (-z * (τ : ℂ)) * Complex.exp (-z * (τ : ℂ)) =
      Complex.exp (-2 * z * (τ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [posCharPoly_apply, delta1_def, delta2_def, delta3_def, delta4_def, delta5_def, delta6_def,
    delta7_def]
  push_cast
  linear_combination (-(coeffA4 p e : ℂ) * (coeffC4 p e : ℂ) * z +
    (coeffA4 p e : ℂ) * (coeffB7 p e : ℂ) * (coeffC4 p e : ℂ)) * hexp2

/-- Conjugate symmetry of `posCharPoly`. -/
@[grind =]
theorem posCharPoly_conj (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharPoly p e τ (star z) = star (posCharPoly p e τ z) := by
  simp only [← discreteDelayCharFun_sitJac_eq, ODE.discreteDelayCharFun_conj]

/-- Coefficient table expressing `posCharPoly` as a monic degree-3 retarded exponential
quasipolynomial with two delays `τ` and `2 τ`. -/
def sitQuasipolyCoeffs (p : Parameters) (e : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℂ
  | 0, 0 => delta1 p e | 0, 1 => delta2 p e | 0, 2 => delta3 p e
  | 1, 0 => delta5 p e | 1, 1 => delta4 p e | 1, 2 => 0
  | 2, 0 => delta7 p e | 2, 1 => delta6 p e | 2, 2 => 0

lemma sitQuasipolyCoeffs_def (p : Parameters) (e : Fin 3 → ℝ) :
    sitQuasipolyCoeffs p e = fun i j ↦ match i, j with
      | 0, 0 => delta1 p e | 0, 1 => delta2 p e | 0, 2 => delta3 p e
      | 1, 0 => delta5 p e | 1, 1 => delta4 p e | 1, 2 => 0
      | 2, 0 => delta7 p e | 2, 1 => delta6 p e | 2, 2 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact representation of `posCharPoly` as `ODE.retardedQuasipoly` with delays `![τ, 2 * τ]`. -/
theorem posCharPoly_eq_retardedQuasipoly (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharPoly p e τ z = ODE.retardedQuasipoly (sitQuasipolyCoeffs p e) ![τ, 2 * τ] z := by
  rw [ODE.retardedQuasipoly_apply, posCharPoly_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Fin.sum_univ_three, sitQuasipolyCoeffs_def, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one, zero_mul, add_zero]
  have hexp : Complex.exp (-z * ((2 * τ : ℝ) : ℂ)) = Complex.exp (-2 * z * (τ : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp]; ring

/-- Retarded quasipolynomial representation of `posCharPoly` with delay family
`fun j : Fin 2 ↦ ((j : ℕ) + 1 : ℝ) * τ`. -/
theorem posCharPoly_eq_retardedQuasipoly_fn (p : Parameters) (e : Fin 3 → ℝ) (τ : ℝ) (z : ℂ) :
    posCharPoly p e τ z =
      ODE.retardedQuasipoly (sitQuasipolyCoeffs p e)
        (fun j : Fin 2 ↦ ((j : ℕ) + 1 : ℝ) * τ) z := by
  have hvec : (fun j : Fin 2 ↦ ((j : ℕ) + 1 : ℝ) * τ) = ![τ, 2 * τ] := by
    ext j
    match j with
    | 0 => simp
    | 1 =>
      simp only [Fin.val_one, Nat.cast_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring
  rw [hvec, posCharPoly_eq_retardedQuasipoly]

/-- **Lemma 1 (Ruan–Wei right-half-plane zero count invariance for `posCharPoly`)**. -/
theorem posCharPoly_ruanWei_rhpZeroCount_eq (p : Parameters) (e : Fin 3 → ℝ) {a b : ℝ}
    (ha : 0 ≤ a)
    (himag : ∀ τ ∈ Icc a b, ∀ ω : ℝ, posCharPoly p e τ (Complex.I * (ω : ℂ)) ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Icc a b) :
    ODE.rhpZeroCount (posCharPoly p e τ) = ODE.rhpZeroCount (posCharPoly p e a) := by
  let γ : ℝ → Fin 2 → ℝ := fun s j ↦ ((j : ℕ) + 1 : ℝ) * s
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    continuousOn_pi.mpr fun _ ↦ (continuous_const.mul continuous_id).continuousOn
  have hγ_nonneg : ∀ s ∈ Icc a b, ∀ j, 0 ≤ γ s j := fun s hs _ ↦
    mul_nonneg (by positivity) (ha.trans hs.1)
  have hfun : ∀ s : ℝ, posCharPoly p e s =
      ODE.retardedQuasipoly (sitQuasipolyCoeffs p e) (γ s) :=
    fun s ↦ funext (posCharPoly_eq_retardedQuasipoly_fn p e s)
  rw [hfun τ, hfun a]
  exact ODE.ruanWei_rhpZeroCount_eq (sitQuasipolyCoeffs p e) hγ_cont hγ_nonneg
    (fun s hs ω ↦ by simpa only [← hfun s] using himag s hs ω) hτ

/-- **Lemma 1 (Ruan–Wei stability preservation for `posCharPoly`)**. -/
theorem posCharPoly_ruanWei_forall_re_neg (p : Parameters) (e : Fin 3 → ℝ) {a b : ℝ}
    (ha : 0 ≤ a)
    (hinit : ∀ z : ℂ, posCharPoly p e a z = 0 → z.re < 0)
    (himag : ∀ τ ∈ Icc a b, ∀ ω : ℝ, posCharPoly p e τ (Complex.I * (ω : ℂ)) ≠ 0)
    {τ : ℝ} (hτ : τ ∈ Icc a b) {z : ℂ} (hz : posCharPoly p e τ z = 0) :
    z.re < 0 := by
  simp only [← discreteDelayCharFun_sitJac_eq] at hinit himag hz
  exact ODE.discreteDelayCharFun_forall_re_neg_on_Icc (sitJac0 p e) (sitJac1 p e) ha
    hinit himag hτ hz

end CharacteristicEquation

section ZeroDelayRouthHurwitz

/-- Routh–Hurwitz condition `(H2)` for the zero-delay cubic characteristic polynomial eq. (4.9). -/
def CondH2 (p : Parameters) (e : Fin 3 → ℝ) : Prop :=
  0 < delta2 p e + delta4 p e + delta6 p e ∧ 0 < delta3 p e ∧
    0 < delta1 p e + delta5 p e + delta7 p e ∧
    delta1 p e + delta5 p e + delta7 p e < (delta2 p e + delta4 p e + delta6 p e) * delta3 p e

lemma condH2_def (p : Parameters) (e : Fin 3 → ℝ) :
    CondH2 p e = (0 < delta2 p e + delta4 p e + delta6 p e ∧ 0 < delta3 p e ∧
      0 < delta1 p e + delta5 p e + delta7 p e ∧
      delta1 p e + delta5 p e + delta7 p e <
        (delta2 p e + delta4 p e + delta6 p e) * delta3 p e) := by
  rfl

@[simp, grind =]
lemma condH2_iff (p : Parameters) (e : Fin 3 → ℝ) :
    CondH2 p e ↔ 0 < delta2 p e + delta4 p e + delta6 p e ∧ 0 < delta3 p e ∧
      0 < delta1 p e + delta5 p e + delta7 p e ∧
      delta1 p e + delta5 p e + delta7 p e <
        (delta2 p e + delta4 p e + delta6 p e) * delta3 p e := by
  rfl

/-- At `τ = 0`, `posCharPoly p e 0 z` reduces to the cubic polynomial eq. (4.9). -/
theorem posCharPoly_zero_delay (p : Parameters) (e : Fin 3 → ℝ) (z : ℂ) :
    posCharPoly p e 0 z = z ^ 3 + (delta3 p e : ℂ) * z ^ 2 +
      ((delta2 p e + delta4 p e + delta6 p e : ℝ) : ℂ) * z +
      ((delta1 p e + delta5 p e + delta7 p e : ℝ) : ℂ) := by
  simp only [posCharPoly_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_add]
  ring

/-- **Case (a) Routh–Hurwitz criterion**: all roots of `posCharPoly p e 0` have negative real part
if and only if `CondH2 p e` holds. -/
theorem forall_re_neg_posCharPoly_zero_iff_condH2 (p : Parameters) (e : Fin 3 → ℝ) :
    (∀ z : ℂ, posCharPoly p e 0 z = 0 → z.re < 0) ↔ CondH2 p e := by
  have heq : (∀ z : ℂ, posCharPoly p e 0 z = 0 → z.re < 0) ↔
      (∀ z : ℂ, z ^ 3 + (delta3 p e : ℂ) * z ^ 2 +
        ((delta2 p e + delta4 p e + delta6 p e : ℝ) : ℂ) * z +
        ((delta1 p e + delta5 p e + delta7 p e : ℝ) : ℂ) = 0 → z.re < 0) := by
    simp only [posCharPoly_zero_delay]
  rw [heq, Polynomial.forall_re_neg_of_cubic_iff, condH2_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, h3, by linarith⟩,
    fun ⟨h2, h1, h3, h4⟩ ↦ ⟨h1, h2, h3, by linarith⟩⟩

/-- Matrix Hurwitz-stability characterization of `sitJac0 p e + sitJac1 p e` via `CondH2 p e`. -/
theorem isHurwitzStable_sitJac_iff_condH2 (p : Parameters) (e : Fin 3 → ℝ) :
    (sitJac0 p e + sitJac1 p e).IsHurwitzStable ↔ CondH2 p e := by
  rw [Matrix.isHurwitzStable_iff, ← forall_re_neg_posCharPoly_zero_iff_condH2]
  refine forall_congr' fun z ↦ ?_
  have hchar : Polynomial.aeval z (sitJac0 p e + sitJac1 p e).charpoly = posCharPoly p e 0 z := by
    have hmap : (sitJac0 p e + sitJac1 p e).map Complex.ofReal =
        (sitJac0 p e + sitJac1 p e).map (algebraMap ℝ ℂ) := rfl
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, ← hmap, Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin 3) z = z • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc, ← ODE.discreteDelayCharFun_zero_delay, discreteDelayCharFun_sitJac_eq]
  rw [hchar]

/-- Under `CondH2 p e`, `z = 0` is never a root of `posCharPoly p e τ` for any delay `τ`. -/
theorem posCharPoly_zero_ne_zero_of_condH2 (p : Parameters) (e : Fin 3 → ℝ)
    (hH2 : CondH2 p e) (τ : ℝ) : posCharPoly p e τ 0 ≠ 0 := by
  have hval : posCharPoly p e τ 0 = ((delta1 p e + delta5 p e + delta7 p e : ℝ) : ℂ) := by
    simp only [posCharPoly_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, Complex.ofReal_add]
    ring
  rw [hval, ne_eq, Complex.ofReal_eq_zero]
  exact hH2.2.2.1.ne'

end ZeroDelayRouthHurwitz

end

end Papers.arxiv_2509_17519

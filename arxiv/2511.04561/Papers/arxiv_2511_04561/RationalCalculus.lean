module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Diarra–Loray Normal Form and Rational Differential Calculus

Core rational algebraic machinery for rank-two meromorphic connections of Painlevé V type on
`ℙ¹_ℂ` in Lean with standard axioms:

- **Spectral data and Diarra–Loray normal form (`Section 2.2`)**: `SpectralData`,
  `SpectralData.rhoV`, `SpectralData.IsGeneric`, `benchmarkSpectralData`, `ModuliCurveM`,
  `GenericPVParams`, `hatK`, `pvOmegaZero`, `pvOmegaZeroEval`.
- **Formal rational differential calculus and gauge action (`Section 1.3`, `Section 2.2`)**:
  `ratFuncDeriv`, `ratFuncMatrixDeriv`, `gaugeTransform`, `apparentGauge`, and the explicit
  apparent-singularity removal identity `gaugeTransform_apparentGauge_pvOmegaZero`.
- **Double-pole quadratic discriminant (`Section 1.3`, `\label{formresspec}`)**:
  `connDiscriminant` $R(\Omega) = (\mathrm{tr}\,\Omega)^2 - 4 \det\Omega$ and the Laurent
  expansion identity linking its order-`4` and order-`3` coefficients to the difference of
  residual eigenvalues.

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 1.3 (`\label{resspecd}`, formula `\label{formresspec}` lines 504–511):
    `connDiscriminant`, `doublePole_laurent_discriminant_eq`.
  - Section 2.2 (`\label{secnormform}`, lines 625–636): `SpectralData`, `SpectralData.rhoV`,
    `hatK`, `pvOmegaZero`, `apparentGauge`, `gaugeTransform_apparentGauge_pvOmegaZero`.

## Formalization notes

In `main.tex` lines 507–510, the $(x - a)^{-3}$ coefficient of
$(\lambda - \mu)^2 = (\alpha_2 (x - a)^{-2} + \alpha_1 (x - a)^{-1} + O(1))^2$ is written as
$\alpha_1 \alpha_2$ (missing the factor $2$), and $\alpha_1$ is written as
$-c_3 / (2 \sqrt{c_4})$ rather than $c_3 / (2 \alpha_2)$ (depending on the sign branch
$\alpha_2 = \pm \sqrt{c_4}$). The exact identity $c_3 = 2 \alpha_1 \alpha_2$ and
$4 c_4 \alpha_1^2 = c_3^2$ is proved in `doublePole_laurent_discriminant_eq`.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2511_04561

/-- Non-equality of the indeterminate `RatFunc.X` and any scalar `RatFunc.C a` in `RatFunc ℂ`. -/
theorem ratFunc_X_ne_C (a : ℂ) : (RatFunc.X : RatFunc ℂ) ≠ RatFunc.C a := by
  intro h
  have hev := congrArg (RatFunc.eval (RingHom.id ℂ) (a + 1)) h
  simp at hev

/-- Non-vanishing of `RatFunc.X - 1` in `RatFunc ℂ`. -/
theorem ratFunc_X_sub_one_ne_zero : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by simpa using ratFunc_X_ne_C 1)

/-- Non-vanishing of `RatFunc.X - RatFunc.C a` in `RatFunc ℂ`. -/
theorem ratFunc_X_sub_C_ne_zero (a : ℂ) : (RatFunc.X : RatFunc ℂ) - RatFunc.C a ≠ 0 :=
  sub_ne_zero.mpr (ratFunc_X_ne_C a)

/-- Non-vanishing of `RatFunc.C a` when `a ≠ 0`. -/
theorem ratFunc_C_ne_zero {a : ℂ} (ha : a ≠ 0) : (RatFunc.C a : RatFunc ℂ) ≠ 0 := by
  intro h
  apply ha
  exact RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm)

/-! ### 1. PV Normal Form Parameters and Diarra–Loray Connection Matrix -/

section NormalForm

/-- Residual spectral data `(κ₀, κ₁, κInf)` at the poles `{0, 1, ∞}` of a PV connection. -/
@[ext]
structure SpectralData where
  /-- Residual spectral parameter at the simple pole `0`. -/
  κ₀ : ℂ
  /-- Residual spectral parameter at the double pole `1`. -/
  κ₁ : ℂ
  /-- Residual spectral parameter at the simple pole `∞`. -/
  κInf : ℂ

/-- Auxiliary spectral invariant `ρ^V = (κ₀ + κ₁ - 1)² / 4 - κInf² / 4` appearing in the
Diarra–Loray normal form on `O ⊕ O(2)`. -/
noncomputable def SpectralData.rhoV (κ : SpectralData) : ℂ :=
  (κ.κ₀ + κ.κ₁ - 1) ^ 2 / 4 - κ.κInf ^ 2 / 4

theorem rhoV_def (κ : SpectralData) :
    κ.rhoV = (κ.κ₀ + κ.κ₁ - 1) ^ 2 / 4 - κ.κInf ^ 2 / 4 := by rfl

/-- Genericness of residual spectral data: none of `κ₀, κ₁, κInf` is an integer, and none of the
eight signed eigenvalue sums `(±κ₀ ± κ₁ ± κInf - 1) / 2` is an integer. -/
def SpectralData.IsGeneric (κ : SpectralData) : Prop :=
  (¬ ∃ n : ℤ, κ.κ₀ = n) ∧
  (¬ ∃ n : ℤ, κ.κ₁ = n) ∧
  (¬ ∃ n : ℤ, κ.κInf = n) ∧
  ∀ ε₀ ε₁ εInf : Bool, ¬ ∃ n : ℤ,
    ((if ε₀ then κ.κ₀ else -κ.κ₀) +
     (if ε₁ then κ.κ₁ else -κ.κ₁) +
     (if εInf then κ.κInf else -κ.κInf) - 1) / 2 = n

theorem isGenericSpectralData_def (κ : SpectralData) :
    κ.IsGeneric ↔
      (¬ ∃ n : ℤ, κ.κ₀ = n) ∧
      (¬ ∃ n : ℤ, κ.κ₁ = n) ∧
      (¬ ∃ n : ℤ, κ.κInf = n) ∧
      ∀ ε₀ ε₁ εInf : Bool, ¬ ∃ n : ℤ,
        ((if ε₀ then κ.κ₀ else -κ.κ₀) +
         (if ε₁ then κ.κ₁ else -κ.κ₁) +
         (if εInf then κ.κInf else -κ.κInf) - 1) / 2 = n := by rfl

/-- Concrete non-vacuity witness `(i, 2i, 4i)` for generic residual spectral data. -/
noncomputable def benchmarkSpectralData : SpectralData :=
  ⟨Complex.I, 2 * Complex.I, 4 * Complex.I⟩

theorem benchmarkSpectralData_def :
    benchmarkSpectralData = ⟨Complex.I, 2 * Complex.I, 4 * Complex.I⟩ := by rfl

/-- Proof that `benchmarkSpectralData` satisfies `SpectralData.IsGeneric`. -/
theorem benchmarkSpectralData_isGeneric : benchmarkSpectralData.IsGeneric := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp [benchmarkSpectralData] at him
  · rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp [benchmarkSpectralData] at him
  · rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp [benchmarkSpectralData] at him
  · rintro ε₀ ε₁ εInf ⟨n, hn⟩
    have him := congrArg Complex.im hn
    rcases ε₀ with _ | _ <;> rcases ε₁ with _ | _ <;> rcases εInf with _ | _ <;>
      simp [benchmarkSpectralData] at him <;> norm_num at him

/-- The open moduli space `M ≅ ℂˣ × (ℂ \ {0, 1})` of rational irregular curves `(t, q)` with
`t ∈ T₁ℙ¹ \ {0}` and `q ∈ ℙ¹ \ {0, 1, ∞}`. -/
abbrev ModuliCurveM : Type := ℂˣ × {z : ℂ // z ≠ 0 ∧ z ≠ 1}

/-- Parameters `(t, q, pHat) ∈ ℂˣ × (ℂ \ {0, 1}) × ℂ` of a generic PV connection in Diarra–Loray
normal form. -/
@[ext]
structure GenericPVParams where
  /-- Nonzero double-pole eigenvalue parameter `t ∈ ℂˣ` at `x = 1`. -/
  t : ℂˣ
  /-- Apparent singularity position `q ∈ ℂ \ {0, 1}`. -/
  q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}
  /-- Apparent singularity eigenvector parameter `pHat ∈ ℂ`. -/
  pHat : ℂ

/-- Canonical equivalence identifying `GenericPVParams` with the product `ModuliCurveM × ℂ`. -/
def genericPVParamsEquiv : GenericPVParams ≃ ModuliCurveM × ℂ where
  toFun p := ((p.t, p.q), p.pHat)
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem genericPVParamsEquiv_apply (p : GenericPVParams) :
    genericPVParamsEquiv p = ((p.t, p.q), p.pHat) := by rfl

@[simp]
theorem genericPVParamsEquiv_symm_apply (x : ModuliCurveM × ℂ) :
    genericPVParamsEquiv.symm x = ⟨x.1.1, x.1.2, x.2⟩ := by rfl

/-- Accessory constant `K̂` ensuring that `x = q` is an apparent singularity of `pvOmegaZero`. -/
noncomputable def hatK (κ : SpectralData) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1})
    (pHat : ℂ) : ℂ :=
  pHat ^ 2 / (q.1 * (q.1 - 1) ^ 2) +
    (κ.κ₀ * (q.1 - 1) ^ 2 + (κ.κ₁ - 1) * q.1 * (q.1 - 1) - (t : ℂ) * q.1) * pHat /
      (q.1 * (q.1 - 1) ^ 2) +
    κ.rhoV * q.1 + pHat / (q.1 - 1)

theorem hatK_def (κ : SpectralData) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    hatK κ t q pHat =
      pHat ^ 2 / (q.1 * (q.1 - 1) ^ 2) +
        (κ.κ₀ * (q.1 - 1) ^ 2 + (κ.κ₁ - 1) * q.1 * (q.1 - 1) - (t : ℂ) * q.1) * pHat /
          (q.1 * (q.1 - 1) ^ 2) +
        κ.rhoV * q.1 + pHat / (q.1 - 1) := by rfl

/-- Simplified rational expression for `hatK` absorbing the `pHat / (q - 1)` term. -/
theorem hatK_eq (κ : SpectralData) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    hatK κ t q pHat =
      pHat ^ 2 / (q.1 * (q.1 - 1) ^ 2) +
        (κ.κ₀ * (q.1 - 1) ^ 2 + κ.κ₁ * q.1 * (q.1 - 1) - (t : ℂ) * q.1) * pHat /
          (q.1 * (q.1 - 1) ^ 2) +
        κ.rhoV * q.1 := by
  have hq0 : q.1 ≠ 0 := q.2.1
  have hq1 : q.1 - 1 ≠ 0 := sub_ne_zero.mpr q.2.2
  rw [hatK_def]
  field_simp
  ring

/-- The Diarra–Loray normal form connection matrix `Ω₀(x; t, q, pHat)` on `O ⊕ O(2)` over
`U₀ = ℙ¹ \ {∞}`. -/
noncomputable def pvOmegaZero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X
    | 1, 0 =>
      -RatFunc.C κ.rhoV * RatFunc.X + RatFunc.C pHat / (RatFunc.X - RatFunc.C q.1) +
        RatFunc.C (hatK κ t q pHat)
    | 1, 1 =>
      RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
        RatFunc.C κ.κ₀ / RatFunc.X - 1 / (RatFunc.X - RatFunc.C q.1)

theorem pvOmegaZero_def (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    pvOmegaZero κ t q pHat =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X
        | 1, 0 =>
          -RatFunc.C κ.rhoV * RatFunc.X + RatFunc.C pHat / (RatFunc.X - RatFunc.C q.1) +
            RatFunc.C (hatK κ t q pHat)
        | 1, 1 =>
          RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
            RatFunc.C κ.κ₀ / RatFunc.X - 1 / (RatFunc.X - RatFunc.C q.1) := by rfl

@[simp, grind =]
theorem pvOmegaZero_zero_zero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    pvOmegaZero κ t q pHat 0 0 = 0 := by rfl

@[simp, grind =]
theorem pvOmegaZero_zero_one (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    pvOmegaZero κ t q pHat 0 1 =
      1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X := by rfl

@[simp, grind =]
theorem pvOmegaZero_one_zero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    pvOmegaZero κ t q pHat 1 0 =
      -RatFunc.C κ.rhoV * RatFunc.X + RatFunc.C pHat / (RatFunc.X - RatFunc.C q.1) +
        RatFunc.C (hatK κ t q pHat) := by rfl

@[simp, grind =]
theorem pvOmegaZero_one_one (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    pvOmegaZero κ t q pHat 1 1 =
      RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
        RatFunc.C κ.κ₀ / RatFunc.X - 1 / (RatFunc.X - RatFunc.C q.1) := by rfl

/-- Compact rational identity `(X - 1)⁻² - (X - 1)⁻¹ + X⁻¹ = (X (X - 1)²)⁻¹` for the `(0, 1)`
entry of `pvOmegaZero`. -/
theorem pvOmegaZero_zero_one_eq (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    pvOmegaZero κ t q pHat 0 1 = 1 / (RatFunc.X * (RatFunc.X - 1) ^ 2) := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  rw [pvOmegaZero_zero_one]
  field_simp
  ring

/-- Pointwise complex evaluation of `pvOmegaZero` away from its poles `{0, 1, q}`. -/
noncomputable def pvOmegaZeroEval (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 / (x - 1) ^ 2 - 1 / (x - 1) + 1 / x
    | 1, 0 => -κ.rhoV * x + pHat / (x - q.1) + hatK κ t q pHat
    | 1, 1 => (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q.1)

theorem pvOmegaZeroEval_def (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) (x : ℂ) :
    pvOmegaZeroEval κ t q pHat x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1 / (x - 1) ^ 2 - 1 / (x - 1) + 1 / x
        | 1, 0 => -κ.rhoV * x + pHat / (x - q.1) + hatK κ t q pHat
        | 1, 1 => (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q.1) := by rfl

end NormalForm

/-! ### 2. Rational Derivatives, Gauge Transformations, and Discriminant Formula -/

section RationalCalculus

/-- Formal derivative of a rational function in `RatFunc ℂ`. -/
noncomputable def ratFuncDeriv (r : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ)
      (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) /
    algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2)

theorem ratFuncDeriv_def (r : RatFunc ℂ) :
    ratFuncDeriv r =
      algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) /
        algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2) := by rfl

/-- Quotient formula for `ratFuncDeriv` on any fraction `p / q` of polynomials with `q ≠ 0`. -/
theorem ratFuncDeriv_div_poly (p q : ℂ[X]) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        algebraMap ℂ[X] (RatFunc ℂ) (q ^ 2) := by
  set r := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
  have hden : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hnd : r.num * q = p * r.denom := by
    have h1 : algebraMap ℂ[X] (RatFunc ℂ) (r.num * q) =
        algebraMap ℂ[X] (RatFunc ℂ) (p * r.denom) := by
      have hr : algebraMap ℂ[X] (RatFunc ℂ) r.num / algebraMap ℂ[X] (RatFunc ℂ) r.denom =
          algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := RatFunc.num_div_denom r
      have hden' : (algebraMap ℂ[X] (RatFunc ℂ) r.denom : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hden
      have hq' : (algebraMap ℂ[X] (RatFunc ℂ) q : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq
      simp only [map_mul]
      field_simp at hr ⊢
      exact hr
    exact RatFunc.algebraMap_injective (K := ℂ) h1
  have hder := congrArg Polynomial.derivative hnd
  simp only [Polynomial.derivative_mul] at hder
  have hpoly : (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) *
      q ^ 2 =
      (Polynomial.derivative p * q - p * Polynomial.derivative q) * r.denom ^ 2 := by
    linear_combination q * r.denom * hder -
      (Polynomial.derivative r.denom * q + Polynomial.derivative q * r.denom) * hnd
  have hden2 : (algebraMap ℂ[X] (RatFunc ℂ) (r.denom ^ 2) : RatFunc ℂ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hden)
  have hq2 : (algebraMap ℂ[X] (RatFunc ℂ) (q ^ 2) : RatFunc ℂ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq)
  rw [ratFuncDeriv_def, div_eq_div_iff hden2 hq2, ← map_mul, ← map_mul, hpoly]

@[simp, grind =]
theorem ratFuncDeriv_C (c : ℂ) : ratFuncDeriv (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, ← div_one (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c)),
    ← map_one (algebraMap ℂ[X] (RatFunc ℂ)), ratFuncDeriv_div_poly _ _ one_ne_zero]
  simp

@[simp, grind =]
theorem ratFuncDeriv_zero : ratFuncDeriv 0 = 0 := by
  simpa using ratFuncDeriv_C 0

@[simp, grind =]
theorem ratFuncDeriv_one : ratFuncDeriv 1 = 0 := by
  simpa using ratFuncDeriv_C 1

@[simp, grind =]
theorem ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc ℂ) = 1 := by
  rw [← RatFunc.algebraMap_X, ← div_one (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X),
    ← map_one (algebraMap ℂ[X] (RatFunc ℂ)), ratFuncDeriv_div_poly _ _ one_ne_zero]
  simp

theorem ratFuncDeriv_add (r s : RatFunc ℂ) :
    ratFuncDeriv (r + s) = ratFuncDeriv r + ratFuncDeriv s := by
  induction r using RatFunc.induction_on' with
  | _pq p₁ q₁ hq₁ =>
    induction s using RatFunc.induction_on' with
    | _pq p₂ q₂ hq₂ =>
      have hq12 : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
      have hq1' : (algebraMap ℂ[X] (RatFunc ℂ) q₁ : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq₁
      have hq2' : (algebraMap ℂ[X] (RatFunc ℂ) q₂ : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq₂
      rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div]
      have hsum : algebraMap ℂ[X] (RatFunc ℂ) p₁ / algebraMap ℂ[X] (RatFunc ℂ) q₁ +
          algebraMap ℂ[X] (RatFunc ℂ) p₂ / algebraMap ℂ[X] (RatFunc ℂ) q₂ =
          algebraMap ℂ[X] (RatFunc ℂ) (p₁ * q₂ + p₂ * q₁) /
            algebraMap ℂ[X] (RatFunc ℂ) (q₁ * q₂) := by
        simp only [map_add, map_mul]
        field_simp
      rw [hsum, ratFuncDeriv_div_poly _ _ hq12, ratFuncDeriv_div_poly _ _ hq₁,
        ratFuncDeriv_div_poly _ _ hq₂]
      simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul, map_pow]
      field_simp
      ring

theorem ratFuncDeriv_neg (r : RatFunc ℂ) : ratFuncDeriv (-r) = -ratFuncDeriv r := by
  induction r using RatFunc.induction_on' with
  | _pq p q hq =>
    rw [RatFunc.mk_eq_div]
    have hneg : -(algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
        algebraMap ℂ[X] (RatFunc ℂ) (-p) / algebraMap ℂ[X] (RatFunc ℂ) q := by
      simp [neg_div]
    rw [hneg, ratFuncDeriv_div_poly _ _ hq, ratFuncDeriv_div_poly _ _ hq]
    simp
    ring

theorem ratFuncDeriv_sub (r s : RatFunc ℂ) :
    ratFuncDeriv (r - s) = ratFuncDeriv r - ratFuncDeriv s := by
  rw [sub_eq_add_neg, ratFuncDeriv_add, ratFuncDeriv_neg, ← sub_eq_add_neg]

theorem ratFuncDeriv_mul (r s : RatFunc ℂ) :
    ratFuncDeriv (r * s) = ratFuncDeriv r * s + r * ratFuncDeriv s := by
  induction r using RatFunc.induction_on' with
  | _pq p₁ q₁ hq₁ =>
    induction s using RatFunc.induction_on' with
    | _pq p₂ q₂ hq₂ =>
      have hq12 : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
      have hq1' : (algebraMap ℂ[X] (RatFunc ℂ) q₁ : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq₁
      have hq2' : (algebraMap ℂ[X] (RatFunc ℂ) q₂ : RatFunc ℂ) ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq₂
      rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div]
      have hmul : (algebraMap ℂ[X] (RatFunc ℂ) p₁ / algebraMap ℂ[X] (RatFunc ℂ) q₁) *
          (algebraMap ℂ[X] (RatFunc ℂ) p₂ / algebraMap ℂ[X] (RatFunc ℂ) q₂) =
          algebraMap ℂ[X] (RatFunc ℂ) (p₁ * p₂) / algebraMap ℂ[X] (RatFunc ℂ) (q₁ * q₂) := by
        simp only [map_mul]
        field_simp
      rw [hmul, ratFuncDeriv_div_poly _ _ hq12, ratFuncDeriv_div_poly _ _ hq₁,
        ratFuncDeriv_div_poly _ _ hq₂]
      simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul, map_pow]
      field_simp
      ring

theorem ratFuncDeriv_inv (r : RatFunc ℂ) :
    ratFuncDeriv r⁻¹ = -ratFuncDeriv r / r ^ 2 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hmul : ratFuncDeriv (r * r⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hr, ratFuncDeriv_one]
    rw [ratFuncDeriv_mul] at hmul
    have h1 : ratFuncDeriv r⁻¹ = (-ratFuncDeriv r * r⁻¹) / r := by
      rw [eq_div_iff hr]
      linear_combination hmul
    rw [h1]
    field_simp

theorem ratFuncDeriv_div (r s : RatFunc ℂ) :
    ratFuncDeriv (r / s) = (ratFuncDeriv r * s - r * ratFuncDeriv s) / s ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [div_eq_mul_inv, ratFuncDeriv_mul, ratFuncDeriv_inv]
    field_simp
    ring

@[simp]
theorem ratFuncDeriv_pow (r : RatFunc ℂ) (n : ℕ) :
    ratFuncDeriv (r ^ n) = (n : RatFunc ℂ) * r ^ (n - 1) * ratFuncDeriv r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ratFuncDeriv_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- Formal derivative of a Möbius transformation `(a X + b) / (c X + d)`. -/
theorem ratFuncDeriv_mobiusOf (a b c d : ℂ) :
    ratFuncDeriv ((RatFunc.C a * RatFunc.X + RatFunc.C b) /
        (RatFunc.C c * RatFunc.X + RatFunc.C d)) =
      RatFunc.C (a * d - b * c) / (RatFunc.C c * RatFunc.X + RatFunc.C d) ^ 2 := by
  rw [ratFuncDeriv_div, ratFuncDeriv_add, ratFuncDeriv_add, ratFuncDeriv_mul,
    ratFuncDeriv_mul, ratFuncDeriv_X]
  simp only [ratFuncDeriv_C, zero_mul, add_zero, mul_one, map_sub, map_mul]
  ring

/-- Chain rule for `ratFuncDeriv` under any `ℂ`-algebra automorphism of `RatFunc ℂ`. -/
theorem ratFuncDeriv_algEquiv (σ : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ) (r : RatFunc ℂ) :
    ratFuncDeriv (σ r) = σ (ratFuncDeriv r) * ratFuncDeriv (σ RatFunc.X) := by
  have hpoly : ∀ p : ℂ[X],
      ratFuncDeriv (σ (algebraMap ℂ[X] (RatFunc ℂ) p)) =
        σ (ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p)) * ratFuncDeriv (σ RatFunc.X) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, ratFuncDeriv_add, hp, hq, ratFuncDeriv_add, map_add, add_mul]
    | monomial n a =>
      have hmon : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.monomial n a) =
          RatFunc.C a * RatFunc.X ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]
      have hcomm : σ (RatFunc.C a) = RatFunc.C a := AlgEquiv.commutes σ a
      rw [hmon, map_mul, map_pow, ratFuncDeriv_mul, ratFuncDeriv_mul, hcomm,
        ratFuncDeriv_C, zero_mul, zero_add, ratFuncDeriv_pow, ratFuncDeriv_pow,
        ratFuncDeriv_X, mul_one]
      simp only [zero_mul, zero_add, map_mul, map_pow, map_natCast, hcomm]
      ring
  induction r using RatFunc.induction_on' with
  | _pq p q hq =>
    have hq0 : σ (algebraMap ℂ[X] (RatFunc ℂ) q) ≠ 0 :=
      (map_ne_zero_iff σ σ.injective).mpr (RatFunc.algebraMap_ne_zero hq)
    rw [RatFunc.mk_eq_div, map_div₀, ratFuncDeriv_div, ratFuncDeriv_div, hpoly p, hpoly q,
      map_div₀, map_sub, map_mul, map_mul, map_pow]
    field_simp

/-- Entrywise formal derivative of a matrix of rational functions. -/
noncomputable def ratFuncMatrixDeriv (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  Matrix.of fun i j ↦ ratFuncDeriv (M i j)

theorem ratFuncMatrixDeriv_def (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    ratFuncMatrixDeriv M = Matrix.of fun i j ↦ ratFuncDeriv (M i j) := by rfl

@[simp]
theorem ratFuncMatrixDeriv_apply (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) (i j : Fin 2) :
    ratFuncMatrixDeriv M i j = ratFuncDeriv (M i j) := by rfl

@[simp]
theorem ratFuncMatrixDeriv_C (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ratFuncMatrixDeriv (M.map RatFunc.C) = 0 := by
  ext i j
  simp

theorem ratFuncMatrixDeriv_add (M N : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    ratFuncMatrixDeriv (M + N) = ratFuncMatrixDeriv M + ratFuncMatrixDeriv N := by
  ext i j
  simp [ratFuncDeriv_add]

theorem ratFuncMatrixDeriv_mul (M N : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    ratFuncMatrixDeriv (M * N) = ratFuncMatrixDeriv M * N + M * ratFuncMatrixDeriv N := by
  ext i j
  simp only [ratFuncMatrixDeriv_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    ratFuncDeriv_add, ratFuncDeriv_mul]
  ring

/-- Meromorphic gauge transformation action `G · Ω = G⁻¹ Ω G + G⁻¹ dG` on connection matrices. -/
noncomputable def gaugeTransform (G : GL (Fin 2) (RatFunc ℂ))
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * Ω * (G : GL (Fin 2) (RatFunc ℂ)) +
    (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * ratFuncMatrixDeriv G

theorem gaugeTransform_def (G : GL (Fin 2) (RatFunc ℂ))
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    gaugeTransform G Ω =
      (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * Ω * (G : GL (Fin 2) (RatFunc ℂ)) +
        (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * ratFuncMatrixDeriv G := by rfl

@[simp]
theorem gaugeTransform_one (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    gaugeTransform 1 Ω = Ω := by
  have h1 : ratFuncMatrixDeriv (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp [gaugeTransform_def, h1]

theorem gaugeTransform_mul (G H : GL (Fin 2) (RatFunc ℂ))
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    gaugeTransform (G * H) Ω = gaugeTransform H (gaugeTransform G Ω) := by
  rw [gaugeTransform_def, gaugeTransform_def, gaugeTransform_def]
  have hinv : (((G * H)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      (H⁻¹ : GL (Fin 2) (RatFunc ℂ)) * (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) := by
    simp [_root_.mul_inv_rev]
  have hcoe : (((G * H : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) =
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * H := rfl
  rw [hinv, hcoe, ratFuncMatrixDeriv_mul]
  calc
    (H⁻¹ : GL (Fin 2) (RatFunc ℂ)) * (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * Ω * (G * H) +
        (H⁻¹ : GL (Fin 2) (RatFunc ℂ)) * (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) *
          (ratFuncMatrixDeriv G * H + G * ratFuncMatrixDeriv H)
      = (H⁻¹ : GL (Fin 2) (RatFunc ℂ)) *
          ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * Ω * G +
            (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * ratFuncMatrixDeriv G) * H +
          (H⁻¹ : GL (Fin 2) (RatFunc ℂ)) *
            ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * G) * ratFuncMatrixDeriv H := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
    _ = (H⁻¹ : GL (Fin 2) (RatFunc ℂ)) *
          ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * Ω * G +
            (G⁻¹ : GL (Fin 2) (RatFunc ℂ)) * ratFuncMatrixDeriv G) * H +
          (H⁻¹ : GL (Fin 2) (RatFunc ℂ)) * ratFuncMatrixDeriv H := by
        have hg' : ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            G = 1 :=
          congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
            (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) (inv_mul_cancel G)
        rw [hg', Matrix.mul_one]

/-- Explicit elementary gauge matrix `G_q(X) = [[1, 0], [pHat, X - q]]` removing the apparent
singularity at `x = q`. -/
noncomputable def apparentGaugeMatrix (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => RatFunc.C pHat
    | 1, 1 => RatFunc.X - RatFunc.C q.1

theorem apparentGaugeMatrix_def (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    apparentGaugeMatrix q pHat =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => RatFunc.C pHat
        | 1, 1 => RatFunc.X - RatFunc.C q.1 := by rfl

theorem det_apparentGaugeMatrix_ne_zero (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (apparentGaugeMatrix q pHat).det ≠ 0 := by
  rw [apparentGaugeMatrix_def, Matrix.det_fin_two]
  simpa using sub_ne_zero.mpr (ratFunc_X_ne_C q.1)

/-- Invertible meromorphic gauge transformation `G_q ∈ GL₂(ℂ(X))` removing the apparent
singularity at `x = q`. -/
noncomputable def apparentGauge (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    GL (Fin 2) (RatFunc ℂ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (apparentGaugeMatrix q pHat)
    (det_apparentGaugeMatrix_ne_zero q pHat)

theorem apparentGauge_def (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    apparentGauge q pHat =
      Matrix.GeneralLinearGroup.mkOfDetNeZero (apparentGaugeMatrix q pHat)
        (det_apparentGaugeMatrix_ne_zero q pHat) := by rfl

@[simp]
theorem coe_apparentGauge (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    ((apparentGauge q pHat : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      apparentGaugeMatrix q pHat := by rfl

theorem coe_inv_apparentGauge (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    (((apparentGauge q pHat)⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => -RatFunc.C pHat / (RatFunc.X - RatFunc.C q.1)
        | 1, 1 => 1 / (RatFunc.X - RatFunc.C q.1) := by
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  let B : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => -RatFunc.C pHat / (RatFunc.X - RatFunc.C q.1)
    | 1, 1 => 1 / (RatFunc.X - RatFunc.C q.1)
  have hmul : B * apparentGaugeMatrix q pHat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, apparentGaugeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; ring
    · field_simp
  have hdet : B.det ≠ 0 := by
    intro hB0
    have hdet1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hB0, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  let Bgl : GL (Fin 2) (RatFunc ℂ) := Matrix.GeneralLinearGroup.mkOfDetNeZero B hdet
  have hgl : Bgl * apparentGauge q pHat = 1 := by
    apply Units.ext
    exact hmul
  have hinv : (apparentGauge q pHat)⁻¹ = Bgl := inv_eq_of_mul_eq_one_left hgl
  exact congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
    (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) hinv

/-- Explicit pole-free-at-`q` connection matrix obtained after applying `apparentGauge q pHat` to
`pvOmegaZero κ t q pHat`, having poles only at `{0, 1, ∞}`. -/
theorem gaugeTransform_apparentGauge_pvOmegaZero (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    gaugeTransform (apparentGauge q pHat) (pvOmegaZero κ t q pHat) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => RatFunc.C pHat / (RatFunc.X * (RatFunc.X - 1) ^ 2)
        | 0, 1 => (RatFunc.X - RatFunc.C q.1) / (RatFunc.X * (RatFunc.X - 1) ^ 2)
        | 1, 0 =>
          -RatFunc.C κ.rhoV +
            RatFunc.C pHat *
              (-RatFunc.C (t : ℂ) * (RatFunc.X + RatFunc.C q.1 - 2) /
                 (RatFunc.C ((q.1 - 1) ^ 2) * (RatFunc.X - 1) ^ 2) +
               RatFunc.C κ.κ₁ / (RatFunc.C (q.1 - 1) * (RatFunc.X - 1)) +
               RatFunc.C κ.κ₀ / (RatFunc.C q.1 * RatFunc.X)) -
            RatFunc.C (pHat ^ 2) *
              (-(RatFunc.X + RatFunc.C q.1 - 2) /
                 (RatFunc.C ((q.1 - 1) ^ 2) * (RatFunc.X - 1) ^ 2) +
               1 / (RatFunc.C (q.1 - 1) * (RatFunc.X - 1)) -
               1 / (RatFunc.C q.1 * RatFunc.X))
        | 1, 1 =>
          RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
            RatFunc.C κ.κ₀ / RatFunc.X -
            RatFunc.C pHat / (RatFunc.X * (RatFunc.X - 1) ^ 2) := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hxq : (RatFunc.X : RatFunc ℂ) - RatFunc.C q.1 ≠ 0 := ratFunc_X_sub_C_ne_zero q.1
  have hq0 : (RatFunc.C q.1 : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero q.2.1
  have hq1 : (RatFunc.C q.1 - 1 : RatFunc ℂ) ≠ 0 := by
    simpa only [map_sub, map_one] using ratFunc_C_ne_zero (sub_ne_zero.mpr q.2.2)
  have hder : ratFuncMatrixDeriv (apparentGauge q pHat) =
      Matrix.of fun i j ↦ match i, j with | 1, 1 => (1 : RatFunc ℂ) | _, _ => 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [apparentGauge, apparentGaugeMatrix, ratFuncDeriv_sub]
  rw [gaugeTransform_def, coe_inv_apparentGauge, hder]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, apparentGauge, apparentGaugeMatrix]
    field_simp
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, apparentGauge, apparentGaugeMatrix]
    field_simp
    ring
  · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      coe_apparentGauge, apparentGaugeMatrix, pvOmegaZero_zero_zero, pvOmegaZero_zero_one,
      pvOmegaZero_one_zero, pvOmegaZero_one_one, hatK_eq, map_add, map_sub, map_mul, map_div₀,
      map_pow, map_one]
    field_simp
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, apparentGauge, apparentGaugeMatrix]
    field_simp
    ring

/-- Quadratic discriminant `R(Ω) = (tr Ω)² - 4 det Ω = (λ - μ)²` of a rank-two connection
matrix `Ω` (`Section 1.3`, `\label{formresspec}`). -/
noncomputable def connDiscriminant {R : Type*} [CommRing R] (Ω : Matrix (Fin 2) (Fin 2) R) : R :=
  (Matrix.trace Ω) ^ 2 - 4 * Ω.det

theorem connDiscriminant_def {R : Type*} [CommRing R] (Ω : Matrix (Fin 2) (Fin 2) R) :
    connDiscriminant Ω = (Matrix.trace Ω) ^ 2 - 4 * Ω.det := by rfl

/-- If `λ + μ = tr Ω` and `λ μ = det Ω`, then `(λ - μ)² = R(Ω)`. -/
theorem sub_sq_eq_connDiscriminant {R : Type*} [CommRing R] (Ω : Matrix (Fin 2) (Fin 2) R)
    {lam mu : R} (htr : lam + mu = Matrix.trace Ω) (hdet : lam * mu = Ω.det) :
    (lam - mu) ^ 2 = connDiscriminant Ω := by
  rw [connDiscriminant_def, ← htr, ← hdet]
  ring

/-- **Section 1.3 (`\label{formresspec}`, Laurent discriminant identity at a double pole).**
If `λ - μ = α₂ (x - a)⁻² + α₁ (x - a)⁻¹ + O(1)` and
`R(Ω) = c₄ (x - a)⁻⁴ + c₃ (x - a)⁻³ + c₂ (x - a)⁻² + c₁ (x - a)⁻¹ + hol`, then matching the
orders `≤ -3` gives `c₄ = α₂²`, `c₃ = 2 α₁ α₂`, hence `α₁ = c₃ / (2 α₂)` when `α₂ ≠ 0` and
`4 c₄ α₁² = c₃²`. -/
theorem doublePole_laurent_discriminant_eq {α₁ α₂ c₁ c₂ c₃ c₄ : ℂ}
    (hmatch : ∀ a x : ℂ, x ≠ a →
      (α₂ / (x - a) ^ 2 + α₁ / (x - a)) ^ 2 -
        (c₄ / (x - a) ^ 4 + c₃ / (x - a) ^ 3 + c₂ / (x - a) ^ 2 + c₁ / (x - a)) =
        (α₁ ^ 2 - c₂) / (x - a) ^ 2 - c₁ / (x - a)) :
    c₄ = α₂ ^ 2 ∧ c₃ = 2 * α₁ * α₂ ∧ 4 * c₄ * α₁ ^ 2 = c₃ ^ 2 ∧
      (α₂ ≠ 0 → α₁ = c₃ / (2 * α₂)) := by
  have hpol : ∀ x : ℂ, x ≠ 0 → (α₂ ^ 2 - c₄) + (2 * α₁ * α₂ - c₃) * x = 0 := by
    intro x hx
    have hm := hmatch 0 x hx
    simp only [sub_zero] at hm
    have hmul : ((α₂ / x ^ 2 + α₁ / x) ^ 2 -
        (c₄ / x ^ 4 + c₃ / x ^ 3 + c₂ / x ^ 2 + c₁ / x)) * x ^ 4 =
        ((α₁ ^ 2 - c₂) / x ^ 2 - c₁ / x) * x ^ 4 := congrArg (· * x ^ 4) hm
    field_simp at hmul
    linear_combination hmul
  have h1 := hpol 1 one_ne_zero
  have h2 := hpol 2 two_ne_zero
  have hc₄ : c₄ = α₂ ^ 2 := by linear_combination -2 * h1 + h2
  have hc₃ : c₃ = 2 * α₁ * α₂ := by linear_combination h1 - h2
  refine ⟨hc₄, hc₃, ?_, fun hα₂ ↦ ?_⟩
  · rw [hc₄, hc₃]; ring
  · rw [hc₃]; field_simp

/-- Counterexample witness documenting the sign / factor-of-2 discrepancy in `main.tex`
lines 507–510: for `α₂ = 1`, `α₁ = 3`, the exact `(x - a)⁻³` coefficient of
`(α₂ (x - a)⁻² + α₁ (x - a)⁻¹)²` is `c₃ = 2 α₁ α₂ = 6 ≠ α₁ α₂ = 3` and
`-c₃ / (2 √c₄) = -3 ≠ 3 = α₁`. -/
theorem formresspec_sign_and_factor_counterexample :
    let α₁ : ℂ := 3
    let α₂ : ℂ := 1
    let c₄ : ℂ := α₂ ^ 2
    let c₃ : ℂ := 2 * α₁ * α₂
    c₄ = α₂ ^ 2 ∧ 2 * α₁ * α₂ ≠ α₁ * α₂ ∧ -(c₃ / (2 * α₂)) ≠ α₁ := by
  norm_num

end RationalCalculus

end Papers.arxiv_2511_04561

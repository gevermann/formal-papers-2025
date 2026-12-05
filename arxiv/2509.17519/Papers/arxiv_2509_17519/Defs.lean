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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Parameters, Vector Fields, and Expansion Coefficients of the Sterile Insect Delay Model

Core definitions for the three-dimensional sterile insect population delay differential equation
(DDE) model with residual fertility: parameter space and positivity predicate, the retarded and
non-delayed ODE vector fields, the 32 shifted Taylor expansion coefficients around a reference
point, and the instantaneous and delayed linearization matrices.

## Main declarations

* **Model parameters**: `Papers.arxiv_2509_17519.Parameters`,
  `Papers.arxiv_2509_17519.Parameters.IsPositive`,
  `Papers.arxiv_2509_17519.Parameters.isPositive_def`,
  `Papers.arxiv_2509_17519.Parameters.isPositive_iff`, and positivity projections
  `a_pos`, `b_pos`, `c_pos`, `r_pos`, `ξ₁_pos`, `ξ₂_pos`, `ξ₃_pos`.
* **Nonlinear vector fields**: `Papers.arxiv_2509_17519.sitField`,
  `Papers.arxiv_2509_17519.sitRetardedField`, `Papers.arxiv_2509_17519.sitOdeField`, with
  `_def`, `_apply`, and coordinate `@[simp, grind =]` APIs.
* **Shifted expansion coefficients**: `Papers.arxiv_2509_17519.coeffA1` through
  `Papers.arxiv_2509_17519.coeffA12`, `Papers.arxiv_2509_17519.coeffB1` through
  `Papers.arxiv_2509_17519.coeffB8`, and `Papers.arxiv_2509_17519.coeffC1` through
  `Papers.arxiv_2509_17519.coeffC12`.
* **Linearization matrices**: `Papers.arxiv_2509_17519.sitJac0`,
  `Papers.arxiv_2509_17519.sitJac1`, with `_def` and entry `@[simp, grind =]` APIs.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1):
- Section 2, eq. `\label{2.1}`: `Parameters`, `sitField`, `sitRetardedField`.
- Section 2, eq. `\label{2.2}` and Appendix `\label{app1}`: `coeffA1`–`coeffA12`,
  `coeffB1`–`coeffB8`, `coeffC1`–`coeffC12`.
- Section 2, eq. `\label{2.4}`: `sitJac0`, `sitJac1`.
- Section 3, eq. `\label{3.1}`: `sitOdeField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17519

section Parameters

/-- Parameters of the three-population sterile insect delay model with residual fertility. -/
@[ext]
structure Parameters where
  /-- Wild offspring production rate per mating. -/
  a : ℝ
  /-- Sterile mosquito saturated release rate. -/
  b : ℝ
  /-- Residual fertility (non-sterile mosquito release rate). -/
  c : ℝ
  /-- Non-sterile offspring production rate per mating. -/
  r : ℝ
  /-- Density-dependent death rate of wild mosquitoes. -/
  ξ₁ : ℝ
  /-- Density-dependent death rate of sterile mosquitoes. -/
  ξ₂ : ℝ
  /-- Density-dependent death rate of non-sterile mosquitoes. -/
  ξ₃ : ℝ

namespace Parameters

/-- All seven biological parameters of `Parameters` are strictly positive. -/
def IsPositive (p : Parameters) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.r ∧ 0 < p.ξ₁ ∧ 0 < p.ξ₂ ∧ 0 < p.ξ₃

lemma isPositive_def (p : Parameters) :
    p.IsPositive = (0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.r ∧ 0 < p.ξ₁ ∧ 0 < p.ξ₂ ∧ 0 < p.ξ₃) := by
  rfl

@[grind =]
lemma isPositive_iff (p : Parameters) :
    p.IsPositive ↔ 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.r ∧ 0 < p.ξ₁ ∧ 0 < p.ξ₂ ∧ 0 < p.ξ₃ := by
  rfl

/-- Strict positivity of `p.a` from `p.IsPositive`. -/
lemma IsPositive.a_pos {p : Parameters} (hp : p.IsPositive) : 0 < p.a := hp.1
/-- Strict positivity of `p.b` from `p.IsPositive`. -/
lemma IsPositive.b_pos {p : Parameters} (hp : p.IsPositive) : 0 < p.b := hp.2.1
/-- Strict positivity of `p.c` from `p.IsPositive`. -/
lemma IsPositive.c_pos {p : Parameters} (hp : p.IsPositive) : 0 < p.c := hp.2.2.1
/-- Strict positivity of `p.r` from `p.IsPositive`. -/
lemma IsPositive.r_pos {p : Parameters} (hp : p.IsPositive) : 0 < p.r := hp.2.2.2.1
/-- Strict positivity of `p.ξ₁` from `p.IsPositive`. -/
lemma IsPositive.ξ₁_pos {p : Parameters} (hp : p.IsPositive) : 0 < p.ξ₁ := hp.2.2.2.2.1
/-- Strict positivity of `p.ξ₂` from `p.IsPositive`. -/
lemma IsPositive.ξ₂_pos {p : Parameters} (hp : p.IsPositive) : 0 < p.ξ₂ := hp.2.2.2.2.2.1
/-- Strict positivity of `p.ξ₃` from `p.IsPositive`. -/
lemma IsPositive.ξ₃_pos {p : Parameters} (hp : p.IsPositive) : 0 < p.ξ₃ := hp.2.2.2.2.2.2

end Parameters

end Parameters

noncomputable section

section VectorFields

/-- Two-argument nonlinear vector field `F(u, v)` of the delayed sterile insect model on
`Fin 3 → ℝ`, where `u = (w(t), g(t), s(t))` is the current state and `v = (w(t - τ), g(t - τ),
s(t - τ))` is the delayed state. -/
def sitField (p : Parameters) (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => ((p.a * u 0 + p.r * v 2) / (1 + u 0 + u 1 + v 2) - p.ξ₁ * (u 0 + u 1 + v 2)) * u 0
  | 1 => p.b * u 0 / (1 + u 0) - p.ξ₂ * (u 0 + u 1 + u 2) * u 1
  | 2 => p.c * u 0 / (1 + u 0) +
      ((p.r * u 2 + p.a * v 0) / (1 + v 0 + u 1 + u 2) - p.ξ₃ * (v 0 + u 1 + u 2)) * u 2

/-- Definitional unfolding of `sitField`. -/
lemma sitField_def (p : Parameters) (u v : Fin 3 → ℝ) :
    sitField p u v = fun i ↦ match i with
      | 0 => ((p.a * u 0 + p.r * v 2) / (1 + u 0 + u 1 + v 2) - p.ξ₁ * (u 0 + u 1 + v 2)) * u 0
      | 1 => p.b * u 0 / (1 + u 0) - p.ξ₂ * (u 0 + u 1 + u 2) * u 1
      | 2 => p.c * u 0 / (1 + u 0) +
          ((p.r * u 2 + p.a * v 0) / (1 + v 0 + u 1 + u 2) - p.ξ₃ * (v 0 + u 1 + u 2)) * u 2 := by
  ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl

@[simp, grind =] lemma sitField_zero (p : Parameters) (u v : Fin 3 → ℝ) :
    sitField p u v 0 =
      ((p.a * u 0 + p.r * v 2) / (1 + u 0 + u 1 + v 2) - p.ξ₁ * (u 0 + u 1 + v 2)) * u 0 := by
  rfl

@[simp, grind =] lemma sitField_one (p : Parameters) (u v : Fin 3 → ℝ) :
    sitField p u v 1 = p.b * u 0 / (1 + u 0) - p.ξ₂ * (u 0 + u 1 + u 2) * u 1 := by
  rfl

@[simp, grind =] lemma sitField_two (p : Parameters) (u v : Fin 3 → ℝ) :
    sitField p u v 2 = p.c * u 0 / (1 + u 0) +
      ((p.r * u 2 + p.a * v 0) / (1 + v 0 + u 1 + u 2) - p.ξ₃ * (v 0 + u 1 + u 2)) * u 2 := by
  rfl

/-- Retarded functional differential equation (RFDE) vector field `φ ↦ sitField p (φ 0) (φ (-τ))`
on history segments `ℝ → Fin 3 → ℝ` with delay `τ`. -/
def sitRetardedField (p : Parameters) (τ : ℝ) (φ : ℝ → Fin 3 → ℝ) : Fin 3 → ℝ :=
  sitField p (φ 0) (φ (-τ))

lemma sitRetardedField_def (p : Parameters) (τ : ℝ) :
    sitRetardedField p τ = fun φ ↦ sitField p (φ 0) (φ (-τ)) := by
  rfl

@[simp, grind =] lemma sitRetardedField_apply (p : Parameters) (τ : ℝ) (φ : ℝ → Fin 3 → ℝ) :
    sitRetardedField p τ φ = sitField p (φ 0) (φ (-τ)) := by
  rfl

/-- Non-delayed ODE vector field `u ↦ sitField p u u` obtained by setting the delay to zero. -/
def sitOdeField (p : Parameters) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sitField p u u

lemma sitOdeField_def (p : Parameters) :
    sitOdeField p = fun u ↦ sitField p u u := by
  rfl

lemma sitOdeField_apply (p : Parameters) (u : Fin 3 → ℝ) :
    sitOdeField p u = sitField p u u := by
  rfl

@[simp, grind =] lemma sitOdeField_zero (p : Parameters) (u : Fin 3 → ℝ) :
    sitOdeField p u 0 =
      ((p.a * u 0 + p.r * u 2) / (1 + u 0 + u 1 + u 2) - p.ξ₁ * (u 0 + u 1 + u 2)) * u 0 := by
  rfl

@[simp, grind =] lemma sitOdeField_one (p : Parameters) (u : Fin 3 → ℝ) :
    sitOdeField p u 1 = p.b * u 0 / (1 + u 0) - p.ξ₂ * (u 0 + u 1 + u 2) * u 1 := by
  rfl

@[simp, grind =] lemma sitOdeField_two (p : Parameters) (u : Fin 3 → ℝ) :
    sitOdeField p u 2 = p.c * u 0 / (1 + u 0) +
      ((p.r * u 2 + p.a * u 0) / (1 + u 0 + u 1 + u 2) - p.ξ₃ * (u 0 + u 1 + u 2)) * u 2 := by
  rfl

end VectorFields

section ExpansionCoefficients

/-- Constant term `a₁` in the shifted wild-population expansion around `e`. -/
def coeffA1 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) + e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) -
    e 0 ^ 2 * p.ξ₁ - e 1 * e 0 * p.ξ₁ - e 2 * e 0 * p.ξ₁

/-- Linear `W`-coefficient `a₂` in the shifted wild-population expansion around `e`. -/
def coeffA2 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 2) + 2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) -
    e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 + e 2 * p.r / (1 + e 0 + e 1 + e 2) -
    2 * e 0 * p.ξ₁ - e 1 * p.ξ₁ - e 2 * p.ξ₁

/-- Linear `G`-coefficient `a₃` in the shifted wild-population expansion around `e`. -/
def coeffA3 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 2) - e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 -
    e 0 * p.ξ₁

/-- Linear delayed `S(t - τ)`-coefficient `a₄` in the shifted wild-population expansion. -/
def coeffA4 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 2) + e 0 * p.r / (1 + e 0 + e 1 + e 2) -
    e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 - e 0 * p.ξ₁

/-- Quadratic `W²`-coefficient `a₅` in the shifted wild-population expansion around `e`. -/
def coeffA5 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 3 - 2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) ^ 2 +
    p.a / (1 + e 0 + e 1 + e 2) + e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 -
    e 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 - p.ξ₁

/-- Cubic `W³`-coefficient `a₆` in the shifted wild-population expansion around `e`. -/
def coeffA6 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 4) + 2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) ^ 3 -
    p.a / (1 + e 0 + e 1 + e 2) ^ 2 - e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 4 +
    e 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3

/-- Quartic `W⁴`-coefficient `a₇` in the shifted wild-population expansion around `e`. -/
def coeffA7 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 5 - 2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) ^ 4 +
    p.a / (1 + e 0 + e 1 + e 2) ^ 3 + e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 5 -
    e 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 4

/-- Quadratic `G²`-coefficient `a₈` in the shifted wild-population expansion around `e`. -/
def coeffA8 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 3 + e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3

/-- Cubic `G³`-coefficient `a₉` in the shifted wild-population expansion around `e`. -/
def coeffA9 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 4) - e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 4

/-- Quartic `G⁴`-coefficient `a₁₀` in the shifted wild-population expansion around `e`. -/
def coeffA10 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 5 + e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 5

/-- Quadratic delayed `S(t - τ)²`-coefficient `a₁₁` in the shifted wild-population expansion. -/
def coeffA11 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 3 - e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 +
    e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3

/-- Cubic delayed `S(t - τ)³`-coefficient `a₁₂` in the shifted wild-population expansion. -/
def coeffA12 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 4) + e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 -
    e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 4

/-- Quartic `W⁴`-coefficient `b₁` in the shifted sterile-population expansion around `e`. -/
def coeffB1 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  e 0 * p.b / (1 + e 0) ^ 5 - p.b / (1 + e 0) ^ 4

/-- Cubic `W³`-coefficient `b₂` in the shifted sterile-population expansion around `e`. -/
def coeffB2 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.b / (1 + e 0) ^ 3 - e 0 * p.b / (1 + e 0) ^ 4

/-- Quadratic `W²`-coefficient `b₃` in the shifted sterile-population expansion around `e`. -/
def coeffB3 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  e 0 * p.b / (1 + e 0) ^ 3 - p.b / (1 + e 0) ^ 2

/-- Linear `W`-coefficient `b₄` in the shifted sterile-population expansion around `e`. -/
def coeffB4 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.b / (1 + e 0) - e 0 * p.b / (1 + e 0) ^ 2 - e 1 * p.ξ₂

/-- Quadratic coefficient `b₅` of `G²`, `G W`, and `G S` in the sterile-population expansion. -/
def coeffB5 (p : Parameters) : (Fin 3 → ℝ) → ℝ :=
  fun _ ↦ -p.ξ₂

/-- Linear `S`-coefficient `b₆` in the shifted sterile-population expansion around `e`. -/
def coeffB6 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(e 1 * p.ξ₂)

/-- Linear `G`-coefficient `b₇` in the shifted sterile-population expansion around `e`. -/
def coeffB7 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(e 0 * p.ξ₂) - 2 * e 1 * p.ξ₂ - e 2 * p.ξ₂

/-- Constant term `b₈` in the shifted sterile-population expansion around `e`. -/
def coeffB8 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  e 0 * p.b / (1 + e 0) - e 1 ^ 2 * p.ξ₂ - e 0 * e 1 * p.ξ₂ - e 2 * e 1 * p.ξ₂

/-- Constant term `c₁` in the shifted non-sterile-population expansion around `e`. -/
def coeffC1 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) + e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) +
    e 0 * p.c / (1 + e 0) - e 2 ^ 2 * p.ξ₃ - e 0 * e 2 * p.ξ₃ - e 1 * e 2 * p.ξ₃

/-- Linear `G`-coefficient `c₂` in the shifted non-sterile-population expansion around `e`. -/
def coeffC2 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) - e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 -
    e 2 * p.ξ₃

/-- Linear `S`-coefficient `c₃` in the shifted non-sterile-population expansion around `e`. -/
def coeffC3 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) + p.a * e 0 / (1 + e 0 + e 1 + e 2) -
    e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 + 2 * e 2 * p.r / (1 + e 0 + e 1 + e 2) -
    2 * e 2 * p.ξ₃ - e 0 * p.ξ₃ - e 1 * p.ξ₃

/-- Linear delayed `W(t - τ)`-coefficient `c₄` in the non-sterile-population expansion. -/
def coeffC4 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 2 / (1 + e 0 + e 1 + e 2) - p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2 -
    e 2 * p.ξ₃ - e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2

/-- Quadratic delayed `W(t - τ)²`-coefficient `c₅` in the non-sterile-population expansion. -/
def coeffC5 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) + p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 +
    e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3

/-- Cubic delayed `W(t - τ)³`-coefficient `c₆` in the non-sterile-population expansion. -/
def coeffC6 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 - p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 4 -
    e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 4

/-- Quartic delayed `W(t - τ)⁴`-coefficient `c₇` in the non-sterile-population expansion. -/
def coeffC7 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  -(p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 4) + p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 5 +
    e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 5

/-- Linear `W`-coefficient `c₈` in the shifted non-sterile-population expansion around `e`. -/
def coeffC8 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.c / (1 + e 0) - e 0 * p.c / (1 + e 0) ^ 2

/-- Quadratic `W²`-coefficient `c₉` in the shifted non-sterile-population expansion around `e`. -/
def coeffC9 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  e 0 * p.c / (1 + e 0) ^ 3 - p.c / (1 + e 0) ^ 2

/-- Cubic `W³`-coefficient `c₁₀` in the shifted non-sterile-population expansion around `e`. -/
def coeffC10 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.c / (1 + e 0) ^ 3 - e 0 * p.c / (1 + e 0) ^ 4

/-- Quartic `W⁴`-coefficient `c₁₁` in the shifted non-sterile-population expansion around `e`. -/
def coeffC11 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  e 0 * p.c / (1 + e 0) ^ 5 - p.c / (1 + e 0) ^ 4

/-- Quadratic `G²`-coefficient `c₁₂` in the shifted non-sterile-population expansion around `e`. -/
def coeffC12 (p : Parameters) (e : Fin 3 → ℝ) : ℝ :=
  p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 + e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3

lemma coeffA1_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA1 p e = p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) +
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) -
      e 0 ^ 2 * p.ξ₁ - e 1 * e 0 * p.ξ₁ - e 2 * e 0 * p.ξ₁ := by
  rfl

lemma coeffA2_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA2 p e = -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 2) +
      2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) -
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 + e 2 * p.r / (1 + e 0 + e 1 + e 2) -
      2 * e 0 * p.ξ₁ - e 1 * p.ξ₁ - e 2 * p.ξ₁ := by
  rfl

lemma coeffA3_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA3 p e = -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 2) -
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 - e 0 * p.ξ₁ := by
  rfl

lemma coeffA4_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA4 p e = -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 2) +
      e 0 * p.r / (1 + e 0 + e 1 + e 2) -
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 - e 0 * p.ξ₁ := by
  rfl

lemma coeffA5_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA5 p e = p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 3 -
      2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) ^ 2 + p.a / (1 + e 0 + e 1 + e 2) +
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 -
      e 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 - p.ξ₁ := by
  rfl

lemma coeffA6_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA6 p e = -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 4) +
      2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) ^ 3 - p.a / (1 + e 0 + e 1 + e 2) ^ 2 -
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 4 +
      e 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 := by
  rfl

lemma coeffA7_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA7 p e = p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 5 -
      2 * p.a * e 0 / (1 + e 0 + e 1 + e 2) ^ 4 + p.a / (1 + e 0 + e 1 + e 2) ^ 3 +
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 5 -
      e 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 4 := by
  rfl

lemma coeffA8_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA8 p e = p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 3 +
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 := by
  rfl

lemma coeffA9_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA9 p e = -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 4) -
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 4 := by
  rfl

lemma coeffA10_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA10 p e = p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 5 +
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 5 := by
  rfl

lemma coeffA11_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA11 p e = p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 3 -
      e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 +
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 := by
  rfl

lemma coeffA12_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA12 p e = -(p.a * e 0 ^ 2 / (1 + e 0 + e 1 + e 2) ^ 4) +
      e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 -
      e 2 * e 0 * p.r / (1 + e 0 + e 1 + e 2) ^ 4 := by
  rfl

lemma coeffB1_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB1 p e = e 0 * p.b / (1 + e 0) ^ 5 - p.b / (1 + e 0) ^ 4 := by rfl
lemma coeffB2_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB2 p e = p.b / (1 + e 0) ^ 3 - e 0 * p.b / (1 + e 0) ^ 4 := by rfl
lemma coeffB3_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB3 p e = e 0 * p.b / (1 + e 0) ^ 3 - p.b / (1 + e 0) ^ 2 := by rfl
lemma coeffB4_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB4 p e = p.b / (1 + e 0) - e 0 * p.b / (1 + e 0) ^ 2 - e 1 * p.ξ₂ := by rfl
@[simp, grind =] lemma coeffB5_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB5 p e = -p.ξ₂ := by rfl
lemma coeffB6_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB6 p e = -(e 1 * p.ξ₂) := by rfl
lemma coeffB7_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB7 p e = -(e 0 * p.ξ₂) - 2 * e 1 * p.ξ₂ - e 2 * p.ξ₂ := by rfl
lemma coeffB8_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB8 p e = e 0 * p.b / (1 + e 0) - e 1 ^ 2 * p.ξ₂ - e 0 * e 1 * p.ξ₂ - e 2 * e 1 * p.ξ₂ := by
  rfl

lemma coeffC1_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC1 p e = p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) +
      e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) + e 0 * p.c / (1 + e 0) -
      e 2 ^ 2 * p.ξ₃ - e 0 * e 2 * p.ξ₃ - e 1 * e 2 * p.ξ₃ := by
  rfl

lemma coeffC2_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC2 p e = -(p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) -
      e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 - e 2 * p.ξ₃ := by
  rfl

lemma coeffC3_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC3 p e = -(p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) +
      p.a * e 0 / (1 + e 0 + e 1 + e 2) - e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 +
      2 * e 2 * p.r / (1 + e 0 + e 1 + e 2) - 2 * e 2 * p.ξ₃ - e 0 * p.ξ₃ - e 1 * p.ξ₃ := by
  rfl

lemma coeffC4_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC4 p e = p.a * e 2 / (1 + e 0 + e 1 + e 2) -
      p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2 - e 2 * p.ξ₃ -
      e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2 := by
  rfl

lemma coeffC5_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC5 p e = -(p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) +
      p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 +
      e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 := by
  rfl

lemma coeffC6_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC6 p e = p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 -
      p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 4 -
      e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 4 := by
  rfl

lemma coeffC7_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC7 p e = -(p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 4) +
      p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 5 +
      e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 5 := by
  rfl

lemma coeffC8_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC8 p e = p.c / (1 + e 0) - e 0 * p.c / (1 + e 0) ^ 2 := by rfl
lemma coeffC9_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC9 p e = e 0 * p.c / (1 + e 0) ^ 3 - p.c / (1 + e 0) ^ 2 := by rfl
lemma coeffC10_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC10 p e = p.c / (1 + e 0) ^ 3 - e 0 * p.c / (1 + e 0) ^ 4 := by rfl
lemma coeffC11_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC11 p e = e 0 * p.c / (1 + e 0) ^ 5 - p.c / (1 + e 0) ^ 4 := by rfl
lemma coeffC12_def (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC12 p e = p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 +
      e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3 := by
  rfl

end ExpansionCoefficients

section Linearization

open scoped Matrix

/-- Instantaneous Jacobian matrix `J₀` of `sitField p` with respect to the current state `u`
at `(e, e)`. -/
def sitJac0 (p : Parameters) (e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => coeffA2 p e
    | 0, 1 => coeffA3 p e
    | 0, 2 => 0
    | 1, 0 => coeffB4 p e
    | 1, 1 => coeffB7 p e
    | 1, 2 => coeffB6 p e
    | 2, 0 => coeffC8 p e
    | 2, 1 => coeffC2 p e
    | 2, 2 => coeffC3 p e

/-- Delayed Jacobian matrix `J₁` of `sitField p` with respect to the delayed state `v`
at `(e, e)`. -/
def sitJac1 (p : Parameters) (e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => coeffA4 p e
    | 2, 0 => coeffC4 p e
    | _, _ => 0

lemma sitJac0_def (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => coeffA2 p e
      | 0, 1 => coeffA3 p e
      | 0, 2 => 0
      | 1, 0 => coeffB4 p e
      | 1, 1 => coeffB7 p e
      | 1, 2 => coeffB6 p e
      | 2, 0 => coeffC8 p e
      | 2, 1 => coeffC2 p e
      | 2, 2 => coeffC3 p e := by
  rfl

lemma sitJac1_def (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e = Matrix.of fun i j ↦ match i, j with
      | 0, 2 => coeffA4 p e
      | 2, 0 => coeffC4 p e
      | _, _ => 0 := by
  rfl

@[simp, grind =] lemma sitJac0_zero_zero (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 0 0 = coeffA2 p e := by rfl
@[simp, grind =] lemma sitJac0_zero_one (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 0 1 = coeffA3 p e := by rfl
@[simp, grind =] lemma sitJac0_zero_two (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 0 2 = 0 := by rfl
@[simp, grind =] lemma sitJac0_one_zero (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 1 0 = coeffB4 p e := by rfl
@[simp, grind =] lemma sitJac0_one_one (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 1 1 = coeffB7 p e := by rfl
@[simp, grind =] lemma sitJac0_one_two (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 1 2 = coeffB6 p e := by rfl
@[simp, grind =] lemma sitJac0_two_zero (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 2 0 = coeffC8 p e := by rfl
@[simp, grind =] lemma sitJac0_two_one (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 2 1 = coeffC2 p e := by rfl
@[simp, grind =] lemma sitJac0_two_two (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac0 p e 2 2 = coeffC3 p e := by rfl

@[simp, grind =] lemma sitJac1_zero_zero (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 0 0 = 0 := by rfl
@[simp, grind =] lemma sitJac1_zero_one (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 0 1 = 0 := by rfl
@[simp, grind =] lemma sitJac1_zero_two (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 0 2 = coeffA4 p e := by rfl
@[simp, grind =] lemma sitJac1_one_zero (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 1 0 = 0 := by rfl
@[simp, grind =] lemma sitJac1_one_one (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 1 1 = 0 := by rfl
@[simp, grind =] lemma sitJac1_one_two (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 1 2 = 0 := by rfl
@[simp, grind =] lemma sitJac1_two_zero (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 2 0 = coeffC4 p e := by rfl
@[simp, grind =] lemma sitJac1_two_one (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 2 1 = 0 := by rfl
@[simp, grind =] lemma sitJac1_two_two (p : Parameters) (e : Fin 3 → ℝ) :
    sitJac1 p e 2 2 = 0 := by rfl

end Linearization

end

end Papers.arxiv_2509_17519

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
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2509_17519.Defs

/-!
# Truncated Boundary Linearization, Characteristic Cubic, and Paper Regimes

Formalization of the fourth-order Taylor truncation around `(0, 0, 0)`, the Section 4 truncated
boundary Jacobian matrices `J₀` and `J₁`, the truncated boundary characteristic cubic eq. (4.4)
and its three roots `λ₁`, `λ₂`, `λ₃`, the parameter regime predicates `(4.5)` and `(4.6)`, and the
discrepancy showing that the truncated system does not vanish at the boundary equilibrium `E⁰` and
that `(4.5)` forces `r < ξ₃`.

## Main declarations

* **Lower-triangular delay characteristic factorization**:
  `Papers.arxiv_2509_17519.discreteDelayCharFun_of_lower`.
* **Fourth-order truncated system & non-vanishing at `E⁰`**:
  `Papers.arxiv_2509_17519.paperTruncatedField`,
  `Papers.arxiv_2509_17519.paperTruncatedField_def`,
  `Papers.arxiv_2509_17519.paperTruncatedField_one`,
  `Papers.arxiv_2509_17519.paperTruncatedField_two_at_zero_zero`,
  `Papers.arxiv_2509_17519.paperTruncated_not_eq_zero_at_boundary`.
* **Truncated boundary eigenvalues, cubic & Jacobians**:
  `Papers.arxiv_2509_17519.paperBoundaryEig1`,
  `Papers.arxiv_2509_17519.paperBoundaryEig2`,
  `Papers.arxiv_2509_17519.paperBoundaryEig3`,
  `Papers.arxiv_2509_17519.paperBoundaryDelta1`,
  `Papers.arxiv_2509_17519.paperBoundaryDelta2`,
  `Papers.arxiv_2509_17519.paperBoundaryDelta3`,
  `Papers.arxiv_2509_17519.paperBoundaryJac0`,
  `Papers.arxiv_2509_17519.paperBoundaryJac1`,
  `Papers.arxiv_2509_17519.paperBoundaryCharPoly_eq`,
  `Papers.arxiv_2509_17519.discreteDelayCharFun_paperBoundary`.
* **Paper regimes `(4.5)` and `(4.6)`**:
  `Papers.arxiv_2509_17519.PaperCond45`, `Papers.arxiv_2509_17519.PaperCond46`,
  `Papers.arxiv_2509_17519.paperCond45_implies_r_lt_ξ₃`,
  `Papers.arxiv_2509_17519.paperBoundaryEig_pos_of_paperCond45`,
  `Papers.arxiv_2509_17519.paperBoundaryEig_neg_of_paperCond46`,
  `Papers.arxiv_2509_17519.exists_isPositive_paperCond45`.

## Source correspondence

References to R. Hussein, S. Kryzhevich, and K. Tajbakhsh, *Residual fertility and delay in
sterile insect population dynamics* (arXiv:2509.17519v1), Section 4:
- eq. `\label{4.1}` (lines 202–222): `paperTruncatedField`,
  `paperTruncated_not_eq_zero_at_boundary`.
- Boundary matrices (lines 244–256) & eq. `\label{4.4}` (lines 258–278):
  `paperBoundaryJac0`, `paperBoundaryJac1`, `paperBoundaryDelta1`–`3`, `paperBoundaryEig1`–`3`,
  `paperBoundaryCharPoly_eq`, `discreteDelayCharFun_paperBoundary`.
- eq. `\label{4.5}`–`\label{4.6}` (lines 280–289): `PaperCond45`, `PaperCond46`,
  `paperCond45_implies_r_lt_ξ₃`, `paperBoundaryEig_pos_of_paperCond45`,
  `paperBoundaryEig_neg_of_paperCond46`, `exists_isPositive_paperCond45`.

## Formalization Notes

Statement discrepancies verified in this module (cross-compared against exact `E⁰` in
`BoundaryStability.lean`):
1. The fourth-order Taylor truncation `\label{4.1}` around `(0, 0, 0)` does not vanish at
   `E⁰ = (0, 0, (r - ξ₃) / ξ₃)` for `r > ξ₃`: its third component evaluates to
   `s⁰ ^ 3 * (r - ξ₃) ^ 2 / ξ₃ > 0` (`paperTruncated_not_eq_zero_at_boundary`). (Line 215 also
   omits a `+` sign between `-10 g^3 r s^4` and `c w`, restored here.)
2. Condition `\label{4.5}` forces `r < ξ₃` (`paperCond45_implies_r_lt_ξ₃`), placing the boundary
   coordinate `(r - ξ₃) / ξ₃` in `(-∞, 0)` rather than a positive boundary equilibrium.
-/

public section

namespace Papers.arxiv_2509_17519

noncomputable section

private lemma det_fin_three_of_lower {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (h01 : A 0 1 = 0) (h02 : A 0 2 = 0) (h12 : A 1 2 = 0) :
    A.det = A 0 0 * A 1 1 * A 2 2 := by
  rw [Matrix.det_fin_three, h01, h02, h12]; ring

/-- Factorization of `ODE.discreteDelayCharFun J₀ J₁ τ z` when both `J₀` and `J₁` are
lower-triangular with vanishing diagonal entries on `J₁`. -/
lemma discreteDelayCharFun_of_lower (J₀ J₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (h01 : J₀ 0 1 = 0) (h02 : J₀ 0 2 = 0) (h12 : J₀ 1 2 = 0)
    (k01 : J₁ 0 1 = 0) (k02 : J₁ 0 2 = 0) (k12 : J₁ 1 2 = 0)
    (k00 : J₁ 0 0 = 0) (k11 : J₁ 1 1 = 0) (k22 : J₁ 2 2 = 0) (τ : ℝ) (z : ℂ) :
    ODE.discreteDelayCharFun J₀ J₁ τ z =
      (z - (J₀ 0 0 : ℂ)) * (z - (J₀ 1 1 : ℂ)) * (z - (J₀ 2 2 : ℂ)) := by
  rw [ODE.discreteDelayCharFun_def]
  dsimp only
  rw [det_fin_three_of_lower _ (by simp [h01, k01]) (by simp [h02, k02]) (by simp [h12, k12])]
  simp [k00, k11, k22]

section PaperTruncatedModel

/-- Fourth-order Taylor-truncated vector field of the sterile insect system around `(0, 0, 0)`
from Section 4 of the source paper (with the dropped `+` sign before `c w` restored in the third
component). -/
def paperTruncatedField (p : Parameters) (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 =>
      let w := u 0; let g := u 1; let st := v 2; let a := p.a; let r := p.r
      a * w ^ 2 - a * g * w ^ 2 + a * g ^ 2 * w ^ 2 - a * g ^ 3 * w ^ 2 + a * g ^ 4 * w ^ 2 -
        a * w ^ 3 + 2 * a * g * w ^ 3 - 3 * a * g ^ 2 * w ^ 3 + 4 * a * g ^ 3 * w ^ 3 -
        5 * a * g ^ 4 * w ^ 3 + a * w ^ 4 - 3 * a * g * w ^ 4 + 6 * a * g ^ 2 * w ^ 4 -
        10 * a * g ^ 3 * w ^ 4 + 15 * a * g ^ 4 * w ^ 4 + r * w * st - g * r * w * st +
        g ^ 2 * r * w * st - g ^ 3 * r * w * st + g ^ 4 * r * w * st - a * w ^ 2 * st +
        2 * a * g * w ^ 2 * st - 3 * a * g ^ 2 * w ^ 2 * st + 4 * a * g ^ 3 * w ^ 2 * st -
        5 * a * g ^ 4 * w ^ 2 * st - r * w ^ 2 * st + 2 * g * r * w ^ 2 * st -
        3 * g ^ 2 * r * w ^ 2 * st + 4 * g ^ 3 * r * w ^ 2 * st - 5 * g ^ 4 * r * w ^ 2 * st +
        2 * a * w ^ 3 * st - 6 * a * g * w ^ 3 * st + 12 * a * g ^ 2 * w ^ 3 * st
  | 1 =>
      p.b * u 0 - p.b * u 0 ^ 2 + p.b * u 0 ^ 3 - p.b * u 0 ^ 4 - u 1 ^ 2 * p.ξ₂ -
        u 1 * u 2 * p.ξ₂ - u 1 * u 0 * p.ξ₂
  | 2 =>
      let w := u 0; let g := u 1; let s := u 2; let wt := v 0
      let a := p.a; let c := p.c; let r := p.r; let ξ₃ := p.ξ₃
      r * s ^ 2 - g * r * s ^ 2 + g ^ 2 * r * s ^ 2 - g ^ 3 * r * s ^ 2 + g ^ 4 * r * s ^ 2 -
        r * s ^ 3 + 2 * g * r * s ^ 3 - 3 * g ^ 2 * r * s ^ 3 + 4 * g ^ 3 * r * s ^ 3 -
        5 * g ^ 4 * r * s ^ 3 + r * s ^ 4 - 3 * g * r * s ^ 4 + 6 * g ^ 2 * r * s ^ 4 -
        10 * g ^ 3 * r * s ^ 4 + c * w + 15 * g ^ 4 * r * s ^ 4 - c * w ^ 2 + c * w ^ 3 -
        c * w ^ 4 - g * ξ₃ * s - s ^ 2 * ξ₃ + a * s * wt - a * g * s * wt + a * g ^ 2 * s * wt -
        a * g ^ 3 * s * wt + a * g ^ 4 * s * wt - a * s ^ 2 * wt + 2 * a * g * s ^ 2 * wt -
        3 * a * g ^ 2 * s ^ 2 * wt - r * s ^ 2 * wt + 4 * a * g ^ 3 * s ^ 2 * wt -
        5 * a * g ^ 4 * s ^ 2 * wt + 2 * g * r * s ^ 2 * wt - 3 * g ^ 2 * r * s ^ 2 * wt +
        4 * g ^ 3 * r * s ^ 2 * wt - 5 * g ^ 4 * r * s ^ 2 * wt + a * s ^ 3 * wt -
        3 * a * g * s ^ 3 * wt

lemma paperTruncatedField_def (p : Parameters) (u v : Fin 3 → ℝ) :
    paperTruncatedField p u v = fun i ↦ match i with
      | 0 => paperTruncatedField p u v 0
      | 1 => paperTruncatedField p u v 1
      | 2 => paperTruncatedField p u v 2 := by
  ext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

@[simp, grind =] lemma paperTruncatedField_one (p : Parameters) (u v : Fin 3 → ℝ) :
    paperTruncatedField p u v 1 =
      p.b * u 0 - p.b * u 0 ^ 2 + p.b * u 0 ^ 3 - p.b * u 0 ^ 4 - u 1 ^ 2 * p.ξ₂ -
        u 1 * u 2 * p.ξ₂ - u 1 * u 0 * p.ξ₂ := by
  rfl

/-- On the axis `(0, 0, s)`, the third component of `paperTruncatedField` reduces to
`p.r * s ^ 2 - p.r * s ^ 3 + p.r * s ^ 4 - s ^ 2 * p.ξ₃`. -/
lemma paperTruncatedField_two_at_zero_zero (p : Parameters) (s : ℝ) :
    paperTruncatedField p (Function.update (0 : Fin 3 → ℝ) 2 s)
        (Function.update (0 : Fin 3 → ℝ) 2 s) 2 =
      p.r * s ^ 2 - p.r * s ^ 3 + p.r * s ^ 4 - s ^ 2 * p.ξ₃ := by
  dsimp only [paperTruncatedField]
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Pi.zero_apply]
  ring

/-- First truncated boundary eigenvalue `ξ₂ (ξ₃ - r) / ξ₃` from Section 4 of the source paper. -/
def paperBoundaryEig1 (p : Parameters) : ℝ := p.ξ₂ * (p.ξ₃ - p.r) / p.ξ₃

lemma paperBoundaryEig1_def (p : Parameters) :
    paperBoundaryEig1 p = p.ξ₂ * (p.ξ₃ - p.r) / p.ξ₃ := by rfl

/-- Second truncated boundary eigenvalue `(r - ξ₃)^2 (2 ξ₃^2 + 4 r^2 - 7 ξ₃ r) / ξ₃^3`. -/
def paperBoundaryEig2 (p : Parameters) : ℝ :=
  (p.r - p.ξ₃) ^ 2 * (2 * p.ξ₃ ^ 2 + 4 * p.r ^ 2 - 7 * p.ξ₃ * p.r) / p.ξ₃ ^ 3

lemma paperBoundaryEig2_def (p : Parameters) :
    paperBoundaryEig2 p =
      (p.r - p.ξ₃) ^ 2 * (2 * p.ξ₃ ^ 2 + 4 * p.r ^ 2 - 7 * p.ξ₃ * p.r) / p.ξ₃ ^ 3 := by
  rfl

/-- Third truncated boundary eigenvalue
`-(r - ξ₃)(ξ₁ ξ₃^3 + r^4 - 4 ξ₃ r^3 + 6 ξ₃^2 r^2 - 4 ξ₃^3 r) / ξ₃^4`. -/
def paperBoundaryEig3 (p : Parameters) : ℝ :=
  -((p.r - p.ξ₃) * (p.ξ₁ * p.ξ₃ ^ 3 + p.r ^ 4 - 4 * p.ξ₃ * p.r ^ 3 +
      6 * p.ξ₃ ^ 2 * p.r ^ 2 - 4 * p.ξ₃ ^ 3 * p.r)) / p.ξ₃ ^ 4

lemma paperBoundaryEig3_def (p : Parameters) :
    paperBoundaryEig3 p =
      -((p.r - p.ξ₃) * (p.ξ₁ * p.ξ₃ ^ 3 + p.r ^ 4 - 4 * p.ξ₃ * p.r ^ 3 +
          6 * p.ξ₃ ^ 2 * p.r ^ 2 - 4 * p.ξ₃ ^ 3 * p.r)) / p.ξ₃ ^ 4 := by
  rfl

/-- Constant coefficient `δ₁` of the paper's truncated boundary characteristic cubic. -/
def paperBoundaryDelta1 (p : Parameters) : ℝ :=
  -2 * p.ξ₁ * p.ξ₂ * p.ξ₃ - 4 * p.ξ₂ * p.r ^ 10 / p.ξ₃ ^ 8 + 39 * p.ξ₂ * p.r ^ 9 / p.ξ₃ ^ 7 -
    170 * p.ξ₂ * p.r ^ 8 / p.ξ₃ ^ 6 + 436 * p.ξ₂ * p.r ^ 7 / p.ξ₃ ^ 5 -
    724 * p.ξ₂ * p.r ^ 6 / p.ξ₃ ^ 4 - 4 * p.ξ₁ * p.ξ₂ * p.r ^ 6 / p.ξ₃ ^ 5 +
    803 * p.ξ₂ * p.r ^ 5 / p.ξ₃ ^ 3 + 23 * p.ξ₁ * p.ξ₂ * p.r ^ 5 / p.ξ₃ ^ 4 -
    590 * p.ξ₂ * p.r ^ 4 / p.ξ₃ ^ 2 - 54 * p.ξ₁ * p.ξ₂ * p.r ^ 4 / p.ξ₃ ^ 3 +
    274 * p.ξ₂ * p.r ^ 3 / p.ξ₃ + 66 * p.ξ₁ * p.ξ₂ * p.r ^ 3 / p.ξ₃ ^ 2 -
    72 * p.ξ₂ * p.r ^ 2 - 44 * p.ξ₁ * p.ξ₂ * p.r ^ 2 / p.ξ₃ +
    15 * p.ξ₁ * p.ξ₂ * p.r + 8 * p.ξ₂ * p.ξ₃ * p.r

lemma paperBoundaryDelta1_def (p : Parameters) :
    paperBoundaryDelta1 p =
      -2 * p.ξ₁ * p.ξ₂ * p.ξ₃ - 4 * p.ξ₂ * p.r ^ 10 / p.ξ₃ ^ 8 + 39 * p.ξ₂ * p.r ^ 9 / p.ξ₃ ^ 7 -
        170 * p.ξ₂ * p.r ^ 8 / p.ξ₃ ^ 6 + 436 * p.ξ₂ * p.r ^ 7 / p.ξ₃ ^ 5 -
        724 * p.ξ₂ * p.r ^ 6 / p.ξ₃ ^ 4 - 4 * p.ξ₁ * p.ξ₂ * p.r ^ 6 / p.ξ₃ ^ 5 +
        803 * p.ξ₂ * p.r ^ 5 / p.ξ₃ ^ 3 + 23 * p.ξ₁ * p.ξ₂ * p.r ^ 5 / p.ξ₃ ^ 4 -
        590 * p.ξ₂ * p.r ^ 4 / p.ξ₃ ^ 2 - 54 * p.ξ₁ * p.ξ₂ * p.r ^ 4 / p.ξ₃ ^ 3 +
        274 * p.ξ₂ * p.r ^ 3 / p.ξ₃ + 66 * p.ξ₁ * p.ξ₂ * p.r ^ 3 / p.ξ₃ ^ 2 -
        72 * p.ξ₂ * p.r ^ 2 - 44 * p.ξ₁ * p.ξ₂ * p.r ^ 2 / p.ξ₃ +
        15 * p.ξ₁ * p.ξ₂ * p.r + 8 * p.ξ₂ * p.ξ₃ * p.r := by
  rfl

/-- Linear coefficient `δ₂` of the paper's truncated boundary characteristic cubic. -/
def paperBoundaryDelta2 (p : Parameters) : ℝ :=
  p.ξ₁ * p.ξ₂ + 2 * p.ξ₁ * p.ξ₃ + 2 * p.ξ₂ * p.ξ₃ - 4 * p.r ^ 9 / p.ξ₃ ^ 7 +
    35 * p.r ^ 8 / p.ξ₃ ^ 6 - 135 * p.r ^ 7 / p.ξ₃ ^ 5 + 301 * p.r ^ 6 / p.ξ₃ ^ 4 +
    p.ξ₂ * p.r ^ 6 / p.ξ₃ ^ 5 - 423 * p.r ^ 5 / p.ξ₃ ^ 3 - 4 * p.ξ₁ * p.r ^ 5 / p.ξ₃ ^ 4 -
    10 * p.ξ₂ * p.r ^ 5 / p.ξ₃ ^ 4 + 380 * p.r ^ 4 / p.ξ₃ ^ 2 + 19 * p.ξ₁ * p.r ^ 4 / p.ξ₃ ^ 3 +
    34 * p.ξ₂ * p.r ^ 4 / p.ξ₃ ^ 3 - 210 * p.r ^ 3 / p.ξ₃ - 35 * p.ξ₁ * p.r ^ 3 / p.ξ₃ ^ 2 -
    55 * p.ξ₂ * p.r ^ 3 / p.ξ₃ ^ 2 + 31 * p.ξ₁ * p.r ^ 2 / p.ξ₃ + 45 * p.ξ₂ * p.r ^ 2 / p.ξ₃ +
    p.ξ₁ * p.ξ₂ * p.r ^ 2 / p.ξ₃ ^ 2 + 64 * p.r ^ 2 - 13 * p.ξ₁ * p.r - 17 * p.ξ₂ * p.r -
    8 * p.ξ₃ * p.r - 2 * p.ξ₁ * p.ξ₂ * p.r / p.ξ₃

lemma paperBoundaryDelta2_def (p : Parameters) :
    paperBoundaryDelta2 p =
      p.ξ₁ * p.ξ₂ + 2 * p.ξ₁ * p.ξ₃ + 2 * p.ξ₂ * p.ξ₃ - 4 * p.r ^ 9 / p.ξ₃ ^ 7 +
        35 * p.r ^ 8 / p.ξ₃ ^ 6 - 135 * p.r ^ 7 / p.ξ₃ ^ 5 + 301 * p.r ^ 6 / p.ξ₃ ^ 4 +
        p.ξ₂ * p.r ^ 6 / p.ξ₃ ^ 5 - 423 * p.r ^ 5 / p.ξ₃ ^ 3 - 4 * p.ξ₁ * p.r ^ 5 / p.ξ₃ ^ 4 -
        10 * p.ξ₂ * p.r ^ 5 / p.ξ₃ ^ 4 + 380 * p.r ^ 4 / p.ξ₃ ^ 2 +
        19 * p.ξ₁ * p.r ^ 4 / p.ξ₃ ^ 3 + 34 * p.ξ₂ * p.r ^ 4 / p.ξ₃ ^ 3 -
        210 * p.r ^ 3 / p.ξ₃ - 35 * p.ξ₁ * p.r ^ 3 / p.ξ₃ ^ 2 -
        55 * p.ξ₂ * p.r ^ 3 / p.ξ₃ ^ 2 + 31 * p.ξ₁ * p.r ^ 2 / p.ξ₃ +
        45 * p.ξ₂ * p.r ^ 2 / p.ξ₃ + p.ξ₁ * p.ξ₂ * p.r ^ 2 / p.ξ₃ ^ 2 + 64 * p.r ^ 2 -
        13 * p.ξ₁ * p.r - 17 * p.ξ₂ * p.r - 8 * p.ξ₃ * p.r -
        2 * p.ξ₁ * p.ξ₂ * p.r / p.ξ₃ := by
  rfl

/-- Quadratic coefficient `δ₃` of the paper's truncated boundary characteristic cubic. -/
def paperBoundaryDelta3 (p : Parameters) : ℝ :=
  -p.ξ₁ - p.ξ₂ - 2 * p.ξ₃ + p.r ^ 5 / p.ξ₃ ^ 4 - 9 * p.r ^ 4 / p.ξ₃ ^ 3 +
    25 * p.r ^ 3 / p.ξ₃ ^ 2 - 30 * p.r ^ 2 / p.ξ₃ + p.ξ₁ * p.r / p.ξ₃ +
    p.ξ₂ * p.r / p.ξ₃ + 15 * p.r

lemma paperBoundaryDelta3_def (p : Parameters) :
    paperBoundaryDelta3 p =
      -p.ξ₁ - p.ξ₂ - 2 * p.ξ₃ + p.r ^ 5 / p.ξ₃ ^ 4 - 9 * p.r ^ 4 / p.ξ₃ ^ 3 +
        25 * p.r ^ 3 / p.ξ₃ ^ 2 - 30 * p.r ^ 2 / p.ξ₃ + p.ξ₁ * p.r / p.ξ₃ +
        p.ξ₂ * p.r / p.ξ₃ + 15 * p.r := by
  rfl

/-- Instantaneous Jacobian matrix `J₀` from Section 4 for the truncated boundary linearization. -/
def paperBoundaryJac0 (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -((p.r - p.ξ₃) * (p.r ^ 4 - 4 * p.ξ₃ * p.r ^ 3 + 6 * p.ξ₃ ^ 2 * p.r ^ 2 +
        p.ξ₃ ^ 3 * (p.ξ₁ - 4 * p.r))) / p.ξ₃ ^ 4
    | 1, 0 => p.b
    | 1, 1 => p.ξ₂ * (1 - p.r / p.ξ₃)
    | 2, 0 => p.c
    | 2, 1 => (p.ξ₃ ^ 5 - 3 * p.r ^ 5 + 14 * p.ξ₃ * p.r ^ 4 - 25 * p.ξ₃ ^ 2 * p.r ^ 3 +
        20 * p.ξ₃ ^ 3 * p.r ^ 2) / p.ξ₃ ^ 4 - 7 * p.r
    | 2, 2 => (p.r - p.ξ₃) ^ 2 * (2 * p.ξ₃ ^ 2 + 4 * p.r ^ 2 - 7 * p.ξ₃ * p.r) / p.ξ₃ ^ 3
    | _, _ => 0

lemma paperBoundaryJac0_def (p : Parameters) :
    paperBoundaryJac0 p = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -((p.r - p.ξ₃) * (p.r ^ 4 - 4 * p.ξ₃ * p.r ^ 3 + 6 * p.ξ₃ ^ 2 * p.r ^ 2 +
          p.ξ₃ ^ 3 * (p.ξ₁ - 4 * p.r))) / p.ξ₃ ^ 4
      | 1, 0 => p.b
      | 1, 1 => p.ξ₂ * (1 - p.r / p.ξ₃)
      | 2, 0 => p.c
      | 2, 1 => (p.ξ₃ ^ 5 - 3 * p.r ^ 5 + 14 * p.ξ₃ * p.r ^ 4 - 25 * p.ξ₃ ^ 2 * p.r ^ 3 +
          20 * p.ξ₃ ^ 3 * p.r ^ 2) / p.ξ₃ ^ 4 - 7 * p.r
      | 2, 2 => (p.r - p.ξ₃) ^ 2 * (2 * p.ξ₃ ^ 2 + 4 * p.r ^ 2 - 7 * p.ξ₃ * p.r) / p.ξ₃ ^ 3
      | _, _ => 0 := by
  rfl

/-- Delayed Jacobian matrix `J₁` from Section 4 for the truncated boundary linearization. -/
def paperBoundaryJac1 (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 2, 0 => -((p.r - p.ξ₃) * (p.r ^ 3 * (p.a + 3 * p.r) +
        p.ξ₃ * (p.ξ₃ * (p.ξ₃ * (-4 * p.a + p.ξ₃ - 6 * p.r) + 2 * p.r * (3 * p.a + 7 * p.r)) -
          p.r ^ 2 * (4 * p.a + 11 * p.r)))) / p.ξ₃ ^ 4
    | _, _ => 0

lemma paperBoundaryJac1_def (p : Parameters) :
    paperBoundaryJac1 p = Matrix.of fun i j ↦ match i, j with
      | 2, 0 => -((p.r - p.ξ₃) * (p.r ^ 3 * (p.a + 3 * p.r) +
          p.ξ₃ * (p.ξ₃ * (p.ξ₃ * (-4 * p.a + p.ξ₃ - 6 * p.r) + 2 * p.r * (3 * p.a + 7 * p.r)) -
            p.r ^ 2 * (4 * p.a + 11 * p.r)))) / p.ξ₃ ^ 4
      | _, _ => 0 := by
  rfl

@[simp, grind =] lemma paperBoundaryJac0_zero_one (p : Parameters) :
    paperBoundaryJac0 p 0 1 = 0 := by rw [paperBoundaryJac0_def]; rfl
@[simp, grind =] lemma paperBoundaryJac0_zero_two (p : Parameters) :
    paperBoundaryJac0 p 0 2 = 0 := by rw [paperBoundaryJac0_def]; rfl
@[simp, grind =] lemma paperBoundaryJac0_one_two (p : Parameters) :
    paperBoundaryJac0 p 1 2 = 0 := by rw [paperBoundaryJac0_def]; rfl

@[simp, grind =] lemma paperBoundaryJac1_zero_zero (p : Parameters) :
    paperBoundaryJac1 p 0 0 = 0 := by rw [paperBoundaryJac1_def]; rfl
@[simp, grind =] lemma paperBoundaryJac1_zero_one (p : Parameters) :
    paperBoundaryJac1 p 0 1 = 0 := by rw [paperBoundaryJac1_def]; rfl
@[simp, grind =] lemma paperBoundaryJac1_zero_two (p : Parameters) :
    paperBoundaryJac1 p 0 2 = 0 := by rw [paperBoundaryJac1_def]; rfl
@[simp, grind =] lemma paperBoundaryJac1_one_zero (p : Parameters) :
    paperBoundaryJac1 p 1 0 = 0 := by rw [paperBoundaryJac1_def]; rfl
@[simp, grind =] lemma paperBoundaryJac1_one_one (p : Parameters) :
    paperBoundaryJac1 p 1 1 = 0 := by rw [paperBoundaryJac1_def]; rfl
@[simp, grind =] lemma paperBoundaryJac1_one_two (p : Parameters) :
    paperBoundaryJac1 p 1 2 = 0 := by rw [paperBoundaryJac1_def]; rfl
@[simp, grind =] lemma paperBoundaryJac1_two_one (p : Parameters) :
    paperBoundaryJac1 p 2 1 = 0 := by rw [paperBoundaryJac1_def]; rfl
@[simp, grind =] lemma paperBoundaryJac1_two_two (p : Parameters) :
    paperBoundaryJac1 p 2 2 = 0 := by rw [paperBoundaryJac1_def]; rfl

/-- Exact algebraic verification of the paper's truncated boundary characteristic cubic:
`z ^ 3 + δ₃ z ^ 2 + δ₂ z + δ₁ = (z - λ₁)(z - λ₂)(z - λ₃)` whenever `p.ξ₃ ≠ 0`. -/
theorem paperBoundaryCharPoly_eq (p : Parameters) (hξ₃ : p.ξ₃ ≠ 0) (z : ℂ) :
    z ^ 3 + (paperBoundaryDelta3 p : ℂ) * z ^ 2 + (paperBoundaryDelta2 p : ℂ) * z +
        (paperBoundaryDelta1 p : ℂ) =
      (z - (paperBoundaryEig1 p : ℂ)) * (z - (paperBoundaryEig2 p : ℂ)) *
        (z - (paperBoundaryEig3 p : ℂ)) := by
  have hd3 : paperBoundaryDelta3 p =
      -(paperBoundaryEig1 p + paperBoundaryEig2 p + paperBoundaryEig3 p) := by
    rw [paperBoundaryDelta3_def, paperBoundaryEig1_def, paperBoundaryEig2_def,
      paperBoundaryEig3_def]; field_simp [hξ₃]; ring
  have hd2 : paperBoundaryDelta2 p =
      paperBoundaryEig1 p * paperBoundaryEig2 p + paperBoundaryEig1 p * paperBoundaryEig3 p +
        paperBoundaryEig2 p * paperBoundaryEig3 p := by
    rw [paperBoundaryDelta2_def, paperBoundaryEig1_def, paperBoundaryEig2_def,
      paperBoundaryEig3_def]; field_simp [hξ₃]; ring
  have hd1 : paperBoundaryDelta1 p =
      -(paperBoundaryEig1 p * paperBoundaryEig2 p * paperBoundaryEig3 p) := by
    rw [paperBoundaryDelta1_def, paperBoundaryEig1_def, paperBoundaryEig2_def,
      paperBoundaryEig3_def]; field_simp [hξ₃]; ring
  rw [hd3, hd2, hd1]; push_cast; ring

/-- The discrete-delay characteristic function of `(paperBoundaryJac0 p, paperBoundaryJac1 p)`
factors independently of `τ` over `paperBoundaryEig1`, `paperBoundaryEig2`, `paperBoundaryEig3`.
-/
theorem discreteDelayCharFun_paperBoundary (p : Parameters) (hξ₃ : p.ξ₃ ≠ 0) (τ : ℝ) (z : ℂ) :
    ODE.discreteDelayCharFun (paperBoundaryJac0 p) (paperBoundaryJac1 p) τ z =
      (z - (paperBoundaryEig1 p : ℂ)) * (z - (paperBoundaryEig2 p : ℂ)) *
        (z - (paperBoundaryEig3 p : ℂ)) := by
  rw [discreteDelayCharFun_of_lower _ _
    (paperBoundaryJac0_zero_one p) (paperBoundaryJac0_zero_two p) (paperBoundaryJac0_one_two p)
    (paperBoundaryJac1_zero_one p) (paperBoundaryJac1_zero_two p) (paperBoundaryJac1_one_two p)
    (paperBoundaryJac1_zero_zero p) (paperBoundaryJac1_one_one p) (paperBoundaryJac1_two_two p)
    τ z]
  have h00 : paperBoundaryJac0 p 0 0 = paperBoundaryEig3 p := by
    rw [paperBoundaryJac0_def, paperBoundaryEig3_def]; simp only [Matrix.of_apply]; ring
  have h11 : paperBoundaryJac0 p 1 1 = paperBoundaryEig1 p := by
    rw [paperBoundaryJac0_def, paperBoundaryEig1_def]; simp only [Matrix.of_apply]; field_simp [hξ₃]
  have h22 : paperBoundaryJac0 p 2 2 = paperBoundaryEig2 p := by
    rw [paperBoundaryJac0_def, paperBoundaryEig2_def]; rfl
  rw [h00, h11, h22]; ring

/-- First parameter regime condition in Section 4 of the source paper for positivity of all three
truncated boundary eigenvalues. -/
def PaperCond45 (p : Parameters) : Prop :=
  0 < p.r ∧ p.r < 7 * p.ξ₃ / 8 - (1 / 8) * Real.sqrt 17 * Real.sqrt (p.ξ₃ ^ 2) ∧
    (4 * p.ξ₃ * p.r ^ 3 - 6 * p.ξ₃ ^ 2 * p.r ^ 2 - p.r ^ 4 + 4 * p.ξ₃ ^ 3 * p.r) / p.ξ₃ ^ 3 < p.ξ₁

lemma paperCond45_def (p : Parameters) :
    PaperCond45 p =
      (0 < p.r ∧ p.r < 7 * p.ξ₃ / 8 - (1 / 8) * Real.sqrt 17 * Real.sqrt (p.ξ₃ ^ 2) ∧
        (4 * p.ξ₃ * p.r ^ 3 - 6 * p.ξ₃ ^ 2 * p.r ^ 2 - p.r ^ 4 + 4 * p.ξ₃ ^ 3 * p.r) /
          p.ξ₃ ^ 3 < p.ξ₁) := by
  rfl

@[simp, grind =] lemma paperCond45_iff (p : Parameters) :
    PaperCond45 p ↔
      0 < p.r ∧ p.r < 7 * p.ξ₃ / 8 - (1 / 8) * Real.sqrt 17 * Real.sqrt (p.ξ₃ ^ 2) ∧
        (4 * p.ξ₃ * p.r ^ 3 - 6 * p.ξ₃ ^ 2 * p.r ^ 2 - p.r ^ 4 + 4 * p.ξ₃ ^ 3 * p.r) /
          p.ξ₃ ^ 3 < p.ξ₁ := by
  rfl

/-- Second parameter regime condition in Section 4 of the source paper for negativity of all three
truncated boundary eigenvalues. -/
def PaperCond46 (p : Parameters) : Prop :=
  p.ξ₃ < p.r ∧ p.r < (1 / 8) * Real.sqrt 17 * Real.sqrt (p.ξ₃ ^ 2) + 7 * p.ξ₃ / 8 ∧
    (4 * p.ξ₃ * p.r ^ 3 - 6 * p.ξ₃ ^ 2 * p.r ^ 2 - p.r ^ 4 + 4 * p.ξ₃ ^ 3 * p.r) / p.ξ₃ ^ 3 < p.ξ₁

lemma paperCond46_def (p : Parameters) :
    PaperCond46 p =
      (p.ξ₃ < p.r ∧ p.r < (1 / 8) * Real.sqrt 17 * Real.sqrt (p.ξ₃ ^ 2) + 7 * p.ξ₃ / 8 ∧
        (4 * p.ξ₃ * p.r ^ 3 - 6 * p.ξ₃ ^ 2 * p.r ^ 2 - p.r ^ 4 + 4 * p.ξ₃ ^ 3 * p.r) /
          p.ξ₃ ^ 3 < p.ξ₁) := by
  rfl

@[simp, grind =] lemma paperCond46_iff (p : Parameters) :
    PaperCond46 p ↔
      p.ξ₃ < p.r ∧ p.r < (1 / 8) * Real.sqrt 17 * Real.sqrt (p.ξ₃ ^ 2) + 7 * p.ξ₃ / 8 ∧
        (4 * p.ξ₃ * p.r ^ 3 - 6 * p.ξ₃ ^ 2 * p.r ^ 2 - p.r ^ 4 + 4 * p.ξ₃ ^ 3 * p.r) /
          p.ξ₃ ^ 3 < p.ξ₁ := by
  rfl

private lemma paperQuad_identity (r ξ₃ : ℝ) :
    (8 * r - 7 * ξ₃) ^ 2 - (Real.sqrt 17 * ξ₃) ^ 2 =
      16 * (2 * ξ₃ ^ 2 + 4 * r ^ 2 - 7 * ξ₃ * r) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Under `p.IsPositive` and `PaperCond45 p`, `p.r < p.ξ₃`, so the boundary equilibrium coordinate
`(p.r - p.ξ₃) / p.ξ₃` is strictly negative (violating positivity `p.ξ₃ < p.r`). -/
theorem paperCond45_implies_r_lt_ξ₃ {p : Parameters} (hp : p.IsPositive) (h45 : PaperCond45 p) :
    p.r < p.ξ₃ ∧ (p.r - p.ξ₃) / p.ξ₃ < 0 := by
  rw [paperCond45_iff] at h45
  have h1 := h45.2.1
  rw [Real.sqrt_sq hp.ξ₃_pos.le] at h1
  have hlt : p.r < p.ξ₃ := by nlinarith [hp.ξ₃_pos, Real.sqrt_nonneg 17]
  exact ⟨hlt, div_neg_of_neg_of_pos (sub_neg.mpr hlt) hp.ξ₃_pos⟩

/-- Sign verification for the paper's truncated eigenvalues under `PaperCond45`: all three
truncated eigenvalues are strictly positive. -/
theorem paperBoundaryEig_pos_of_paperCond45 {p : Parameters} (hp : p.IsPositive)
    (h45 : PaperCond45 p) :
    0 < paperBoundaryEig1 p ∧ 0 < paperBoundaryEig2 p ∧ 0 < paperBoundaryEig3 p := by
  have hξ₃ := hp.ξ₃_pos
  have hlt : p.r < p.ξ₃ := (paperCond45_implies_r_lt_ξ₃ hp h45).1
  rw [paperCond45_iff] at h45
  have hupper := h45.2.1; rw [Real.sqrt_sq hξ₃.le] at hupper
  have hquad : 0 < 2 * p.ξ₃ ^ 2 + 4 * p.r ^ 2 - 7 * p.ξ₃ * p.r := by
    have hpos : 0 < Real.sqrt 17 * p.ξ₃ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hξ₃
    linarith [paperQuad_identity p.r p.ξ₃,
      show (Real.sqrt 17 * p.ξ₃) ^ 2 < (8 * p.r - 7 * p.ξ₃) ^ 2 by nlinarith]
  have hfactor : 0 < p.ξ₁ * p.ξ₃ ^ 3 + p.r ^ 4 - 4 * p.ξ₃ * p.r ^ 3 +
      6 * p.ξ₃ ^ 2 * p.r ^ 2 - 4 * p.ξ₃ ^ 3 * p.r := by
    linarith [(div_lt_iff₀ (pow_pos hξ₃ 3)).mp h45.2.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [paperBoundaryEig1_def]; exact div_pos (mul_pos hp.ξ₂_pos (sub_pos.mpr hlt)) hξ₃
  · rw [paperBoundaryEig2_def]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)) hquad) (pow_pos hξ₃ 3)
  · rw [paperBoundaryEig3_def]
    exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hfactor)) (pow_pos hξ₃ 4)

/-- Sign verification for the paper's truncated eigenvalues under `PaperCond46`: all three
truncated eigenvalues are strictly negative. -/
theorem paperBoundaryEig_neg_of_paperCond46 {p : Parameters} (hp : p.IsPositive)
    (h46 : PaperCond46 p) :
    paperBoundaryEig1 p < 0 ∧ paperBoundaryEig2 p < 0 ∧ paperBoundaryEig3 p < 0 := by
  rw [paperCond46_iff] at h46
  have hξ₃ := hp.ξ₃_pos
  have hgt : p.ξ₃ < p.r := h46.1
  have hupper := h46.2.1; rw [Real.sqrt_sq hξ₃.le] at hupper
  have hquad : 2 * p.ξ₃ ^ 2 + 4 * p.r ^ 2 - 7 * p.ξ₃ * p.r < 0 := by
    linarith [paperQuad_identity p.r p.ξ₃,
      show (8 * p.r - 7 * p.ξ₃) ^ 2 < (Real.sqrt 17 * p.ξ₃) ^ 2 by nlinarith]
  have hfactor : 0 < p.ξ₁ * p.ξ₃ ^ 3 + p.r ^ 4 - 4 * p.ξ₃ * p.r ^ 3 +
      6 * p.ξ₃ ^ 2 * p.r ^ 2 - 4 * p.ξ₃ ^ 3 * p.r := by
    linarith [(div_lt_iff₀ (pow_pos hξ₃ 3)).mp h46.2.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [paperBoundaryEig1_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp.ξ₂_pos (sub_neg.mpr hgt)) hξ₃
  · rw [paperBoundaryEig2_def]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hgt)) hquad) (pow_pos hξ₃ 3)
  · rw [paperBoundaryEig3_def]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (sub_pos.mpr hgt) hfactor)) (pow_pos hξ₃ 4)

/-- Non-vacuity witness showing `PaperCond45` is inhabited on positive parameters. -/
theorem exists_isPositive_paperCond45 :
    ∃ p : Parameters, p.IsPositive ∧ PaperCond45 p := by
  refine ⟨⟨1, 1, 1, 1 / 4, 2, 1, 1⟩, ?_, ?_⟩
  · rw [Parameters.isPositive_iff]; norm_num
  · rw [paperCond45_iff]
    refine ⟨by norm_num, ?_, by norm_num⟩
    have h17 : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num; linarith

/-- At any positive boundary equilibrium (`p.IsPositive` and `p.ξ₃ < p.r`), the third component of
the fourth-order truncated system around `(0, 0, 0)` evaluates to
`s⁰ ^ 3 * (p.r - p.ξ₃) ^ 2 / p.ξ₃ > 0`, so `E⁰` is not an equilibrium of the truncated system. -/
theorem paperTruncated_not_eq_zero_at_boundary {p : Parameters} (hp : p.IsPositive)
    (hξ₃r : p.ξ₃ < p.r) :
    let s0 : ℝ := (p.r - p.ξ₃) / p.ξ₃
    let e : Fin 3 → ℝ := Function.update (0 : Fin 3 → ℝ) 2 s0
    paperTruncatedField p e e 2 = s0 ^ 3 * (p.r - p.ξ₃) ^ 2 / p.ξ₃ ∧
      0 < paperTruncatedField p e e 2 ∧ paperTruncatedField p e e ≠ 0 := by
  dsimp only
  set s0 : ℝ := (p.r - p.ξ₃) / p.ξ₃
  set e : Fin 3 → ℝ := Function.update (0 : Fin 3 → ℝ) 2 s0
  have heq : paperTruncatedField p e e 2 = s0 ^ 3 * (p.r - p.ξ₃) ^ 2 / p.ξ₃ := by
    rw [paperTruncatedField_two_at_zero_zero]; dsimp only [s0]; field_simp [hp.ξ₃_pos.ne']; ring
  have hs0 : 0 < s0 := div_pos (sub_pos.mpr hξ₃r) hp.ξ₃_pos
  have hpos : 0 < paperTruncatedField p e e 2 := by
    rw [heq]; exact div_pos (mul_pos (pow_pos hs0 3) (sq_pos_of_pos (sub_pos.mpr hξ₃r))) hp.ξ₃_pos
  refine ⟨heq, hpos, fun h0 ↦ ?_⟩
  have h20 : paperTruncatedField p e e 2 = 0 := congrFun h0 2
  linarith

end PaperTruncatedModel

end

end Papers.arxiv_2509_17519

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2505_16718.CubicHankelEx16
public import Papers.arxiv_2505_16718.CubicHankelEx17G
public import Papers.arxiv_2505_16718.FussCatalanMatrices

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Further Directions: Parameterized Fuss-Catalan Matrices and Right-Binomial Downshifts

This module formalizes the general propositions, corollaries, concrete production-matrix examples,
Motzkin-bordered production matrices, trigonometric cubic resolvents, and source discrepancy
witnesses
in Section 9 (*Further directions*) of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan
matrices and lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Parameterized Fuss-Catalan matrix and `r = 2` Riordan rectification**:
  `Papers.arxiv_2505_16718.paramFussCatalanMatrix`,
  `Papers.arxiv_2505_16718.paramCatalanRiordan`,
  `Papers.arxiv_2505_16718.rectify_paramCatalanRiordan`,
  `Papers.arxiv_2505_16718.paramCatalanRiordan_posSqrt`,
  `Papers.arxiv_2505_16718.paramFussCatalanMatrix_two_table`,
  `Papers.arxiv_2505_16718.paramFussCatalanMatrix_two_three_zero_ne_sq`.
- **General right-binomial-downshift propositions and Fuss-Catalan corollary**:
  `Papers.arxiv_2505_16718.rightBinomDownshift`,
  `Papers.arxiv_2505_16718.downshift_mulPascalTranspose_toMatrix`,
  `Papers.arxiv_2505_16718.rightBinomDownshift_inv_eq_mul`,
  `Papers.arxiv_2505_16718.downshift_mulPascalTranspose_inv_toMatrix`,
  `Papers.arxiv_2505_16718.fussCatalanRiordan_eq_inv_mul_unitShift_via_downshift`.
- **Bell-inverse family and Examples 19, 20, 21, and general `(a, b, c)` `3`-banded case**:
  `Papers.arxiv_2505_16718.bellInvRiordan`,
  `Papers.arxiv_2505_16718.ex16BaseRiordan`, `Papers.arxiv_2505_16718.ex16RightBinom_eq_mul`,
  `Papers.arxiv_2505_16718.erratum_line_1236_int`,
  `Papers.arxiv_2505_16718.ex16RightBinom_inv_components`,
  `Papers.arxiv_2505_16718.ex17BaseRiordan`, `Papers.arxiv_2505_16718.ex17RightBinom_eq_mul`,
  `Papers.arxiv_2505_16718.ex17RightBinom_inv_components`,
  `Papers.arxiv_2505_16718.ex17_typo_first_component_not_isUnit`,
  `Papers.arxiv_2505_16718.ex18BaseRiordan`, `Papers.arxiv_2505_16718.ex18NewRiordan`,
  `Papers.arxiv_2505_16718.ex18NewRiordan_production_series`,
  `Papers.arxiv_2505_16718.ex18NewRiordan_production_table`,
  `Papers.arxiv_2505_16718.ex18NewRiordan_inv_posSqrt`,
  `Papers.arxiv_2505_16718.ex18NewRiordan_cubic_equations`,
  `Papers.arxiv_2505_16718.ex18RealG`, `Papers.arxiv_2505_16718.ex18RealF`,
  `Papers.arxiv_2505_16718.ex18Real_satisfies_cubic_equations`,
  `Papers.arxiv_2505_16718.cubicBandedInvRiordan`,
  `Papers.arxiv_2505_16718.cubicBandedInvRiordan_production_table`,
  `Papers.arxiv_2505_16718.cubicBandedInvRiordan_rightBinom_eq_mul`.

## Source correspondence

- Section 9, lines 1197–1209: `paramFussCatalanMatrix`, `paramCatalanRiordan`,
  `rectify_paramCatalanRiordan`, `paramCatalanRiordan_posSqrt`,
  `paramFussCatalanMatrix_two_table`, `paramFussCatalanMatrix_two_three_zero_ne_sq`.
- Section 9, Proposition 18 (lines 1214–1222): `rightBinomDownshift`,
  `mulPascalTranspose_toMatrix_eq_rectify`, `downshift_mulPascalTranspose_toMatrix`.
- Section 9, Example 19 (lines 1223–1240): `ex16BaseRiordan`, `ex16BaseRiordan_eq_ternary`,
  `ex16BaseRiordan_production_table`, `ex16RightBinom_eq_mul`, `erratum_line_1236_int`,
  `ex16RightBinom_inv_components`.
- Section 9, Example 20 (lines 1245–1260): `ex17BaseRiordan`, `ex17BaseRiordan_production_table`,
  `ex17RightBinom_eq_mul`, `ex17RightBinom_inv_components`,
  `ex17_typo_first_component_not_isUnit`.
- Section 9, Example 21 (lines 1269–1297): `ex18BaseRiordan`, `ex18BaseRiordan_production_table`,
  `ex18NewRiordan`, `ex18NewRiordan_eq_mul`, `ex18NewRiordan_production_series`,
  `ex18NewRiordan_production_table`, `ex18NewRiordan_inv_posSqrt`,
  `ex18NewRiordan_cubic_equations`, `ex18RealG`, `ex18RealF`,
  `ex18Real_satisfies_cubic_equations` (analytic `tsum` identities in `CubicResolventEx18.lean`).
- Section 9, general `3`-banded case, Proposition 22, and Corollary 23 (lines 1298–1327):
  `cubicBandedInvRiordan`, `cubicBandedInvRiordan_production_table`,
  `cubicBandedInvRiordan_rightBinom_eq_mul`, `rightBinomDownshift_inv_eq_mul`,
  `downshift_mulPascalTranspose_inv_toMatrix`,
  `fussCatalanRiordan_eq_inv_mul_unitShift_via_downshift`.

## Formalization Notes

- In Section 9, line 1205, the `(3, 0)` entry of the displayed `4 × 4` parameterized matrix for
  `r = 2` writes `5s^2` instead of `5s^3` (whereas columns `1..3` of row `3` write `5s^3 + 9s^2`,
  `5s^3 + 18s^2 + 5s`, `5s^3 + 27s^2 + 15s + 1`). The exact `4 × 4` table with `5s^3` at `(3, 0)`
  is proved in `paramFussCatalanMatrix_two_table`, and the discrepancy at `s = 2` (`40 ≠ 20`) is
  witnessed in `paramFussCatalanMatrix_two_three_zero_ne_sq`.
- In Section 9, Example 19, line 1236 writes `(t(x^3), x(1 + t(x^3)))` instead of
  `(t(x^3), x(1 + x t(x^3)))` (`[X^1]` discrepancy `1 ≠ 2` witnessed in `erratum_line_1236_int`).
- In Section 9, Example 20, line 1259 writes
  `(\frac{x}{1+x+x^2+x^3}, \frac{x}{1+x+x^2+x^3})^{-1} \cdot (1, \frac{x}{1+x^2})`, where the
  first component inside the inverse has numerator `x` (constant coefficient `0`, hence not a
  Riordan array; witnessed in `ex17_typo_first_component_not_isUnit`). Replacing that numerator by
  `1` gives `(\frac{1}{1+x+x^2+x^3}, \frac{x}{1+x+x^2+x^3})^{-1}`, proved in
  `ex17RightBinom_eq_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. General Right-Binomial-Downshift Propositions and Fuss-Catalan Corollary -/

/-- Riordan array `(g(X), X(1 + f(X)))` obtained by multiplying `D = (g(X), f(X))` on the right by
`Bᵀ` and downshifting columns. -/
noncomputable def rightBinomDownshift {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) : Combinatorics.RiordanArray R where
  g := D.g
  f := PowerSeries.X * (1 + D.f)
  isUnit_constantCoeff_g := D.isUnit_constantCoeff_g
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_add, map_one, D.constantCoeff_f, add_zero]
    exact isUnit_one

/-- Unfolding formula for `(rightBinomDownshift D).g`. -/
@[simp, grind =]
theorem rightBinomDownshift_g {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    (rightBinomDownshift D).g = D.g :=
  rfl

/-- Unfolding formula for `(rightBinomDownshift D).f`. -/
@[simp, grind =]
theorem rightBinomDownshift_f {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    (rightBinomDownshift D).f = PowerSeries.X * (1 + D.f) :=
  rfl

/-- `rightBinomDownshift` preserves normalization (`g(0) = 1`). -/
theorem isNormalized_rightBinomDownshift {R : Type*} [CommRing R]
    {D : Combinatorics.RiordanArray R} (hD : D.IsNormalized) :
    (rightBinomDownshift D).IsNormalized := by
  simpa [Combinatorics.RiordanArray.isNormalized_iff] using hD

/-- Multiplying `D.toMatrix` on the right by `Bᵀ` equals the rectification of
`rightBinomDownshift D = (g(X), X(1 + f(X)))`. -/
theorem mulPascalTranspose_toMatrix_eq_rectify {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    mulPascalTranspose D.toMatrix = rectify (rightBinomDownshift D) := by
  ext n k
  rw [mulPascalTranspose_toMatrix_apply, rectify_apply, rightBinomDownshift_g,
    rightBinomDownshift_f, PowerSeries.shift_X_mul]

/-- **Right-binomial-downshift proposition**:
the downshift of the product of the Riordan array `D = (g(X), f(X))` with the transpose `Bᵀ` of
the binomial matrix is the Riordan array `(g(X), X(1 + f(X)))`. -/
theorem downshift_mulPascalTranspose_toMatrix {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    downshift (mulPascalTranspose D.toMatrix) = (rightBinomDownshift D).toMatrix := by
  rw [mulPascalTranspose_toMatrix_eq_rectify, downshift_rectify]

/-- Appell-type Riordan factor `(1, (1 + X) * D.f)` appearing in the right-binomial-downshift of
`D⁻¹`. -/
noncomputable def oneAddXMulFRiordan {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) : Combinatorics.RiordanArray R where
  g := 1
  f := (1 + PowerSeries.X) * D.f
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp [D.constantCoeff_f]
  isUnit_coeff_one_f := by
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul 0,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, D.constantCoeff_f, add_zero]
    exact D.isUnit_coeff_one_f

/-- Unfolding formula for `(oneAddXMulFRiordan D).g`. -/
@[simp, grind =]
theorem oneAddXMulFRiordan_g {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    (oneAddXMulFRiordan D).g = 1 :=
  rfl

/-- Unfolding formula for `(oneAddXMulFRiordan D).f`. -/
@[simp, grind =]
theorem oneAddXMulFRiordan_f {R : Type*} [CommRing R] (D : Combinatorics.RiordanArray R) :
    (oneAddXMulFRiordan D).f = (1 + PowerSeries.X) * D.f :=
  rfl

/-- **Inverse right-binomial-downshift proposition (Riordan-group form)**:
for any Riordan array `D = (g(X), f(X))`, `(1 / g(f̄), X(1 + f̄)) = D⁻¹ * (1, (1 + X) * f(X))`. -/
theorem rightBinomDownshift_inv_eq_mul {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    rightBinomDownshift D⁻¹ = D⁻¹ * oneAddXMulFRiordan D := by
  have hs : PowerSeries.HasSubst (D⁻¹).f := (D⁻¹).hasSubst_f
  have hfinv : D.f.subst (D⁻¹).f = PowerSeries.X := by
    rw [← Combinatorics.RiordanArray.mul_f D⁻¹ D, inv_mul_cancel,
      Combinatorics.RiordanArray.one_f]
  ext
  · simp
  · rw [rightBinomDownshift_f, Combinatorics.RiordanArray.mul_f, oneAddXMulFRiordan_f,
      PowerSeries.subst_mul hs, PowerSeries.subst_add hs, PowerSeries.subst_one,
      PowerSeries.subst_X hs, hfinv, mul_comm]

/-- **Inverse right-binomial-downshift proposition (matrix form)**:
multiplying `(D⁻¹).toMatrix` on the right by `Bᵀ` and downshifting yields the matrix of
`D⁻¹ * (1, (1 + X) * f(X))`. -/
theorem downshift_mulPascalTranspose_inv_toMatrix {R : Type*} [CommRing R]
    (D : Combinatorics.RiordanArray R) :
    downshift (mulPascalTranspose (D⁻¹).toMatrix) =
      (D⁻¹ * oneAddXMulFRiordan D).toMatrix := by
  rw [downshift_mulPascalTranspose_toMatrix, rightBinomDownshift_inv_eq_mul]

private theorem riordan_ext {R : Type*} [CommRing R] {D₁ D₂ : Combinatorics.RiordanArray R}
    (hg : D₁.g = D₂.g) (hf : D₁.f = D₂.f) : D₁ = D₂ := by
  ext n <;> simp [hg, hf]

@[simp]
private theorem constantCoeff_rescale_eq {R : Type*} [CommRing R] (s : R) (φ : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale s φ) = PowerSeries.constantCoeff φ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- **Fuss-Catalan factorization corollary via right-binomial-downshift**:
applying the inverse right-binomial-downshift proposition to `invPreFussCatalanRiordan R r` yields
`(g_r(X), X g_r(X)) = (1 / (1 + X), X / (1 + X)ʳ)⁻¹ * (1, X / (1 + X)^{r - 1})`. -/
theorem fussCatalanRiordan_eq_inv_mul_unitShift_via_downshift (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanRiordan R r =
      (invPreFussCatalanRiordan R r)⁻¹ * unitShiftFussCatalanRiordan R r := by
  have hrb : rightBinomDownshift (invPreFussCatalanRiordan R r)⁻¹ = fussCatalanRiordan R r := by
    rw [inv_invPreFussCatalanRiordan]
    apply riordan_ext
    · rw [rightBinomDownshift_g, preFussCatalanRiordan_g, fussCatalanRiordan_g]
    · rw [rightBinomDownshift_f, preFussCatalanRiordan_f, ← fussCatalanSeries_eq R r,
        fussCatalanRiordan_f]
  have hfac : oneAddXMulFRiordan (invPreFussCatalanRiordan R r) =
      unitShiftFussCatalanRiordan R r := by
    apply riordan_ext
    · simp [unitShiftFussCatalanRiordan_g]
    · rw [oneAddXMulFRiordan_f, invPreFussCatalanRiordan_f, unitShiftFussCatalanRiordan_f]
      have hu : (1 + PowerSeries.X : R⟦X⟧) *
          ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧) =
          ((oneAddXUnit R ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧) := by
        rw [← val_oneAddXUnit R, ← Units.val_mul, ← zpow_one_add]
        congr 2
        omega
      calc
        (1 + PowerSeries.X) * (PowerSeries.X * ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧))
            = PowerSeries.X * ((1 + PowerSeries.X) *
                ((oneAddXUnit R ^ (-r) : R⟦X⟧ˣ) : R⟦X⟧)) := by ring
        _ = PowerSeries.X * ((oneAddXUnit R ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧) := by rw [hu]
  rw [← hrb, rightBinomDownshift_inv_eq_mul, hfac]

/-! ### 2. `s`-Parameterized Fuss-Catalan Matrix and `r = 2` Rectification -/

/-- `s`-parameterized Fuss-Catalan matrix with `(n, k)`-entry
`∑_{j=0}^n ((r j + 1) / ((r - 1) n + j + 1)) * choose (r n) (n - j) * s^{n - j} * choose k j`. -/
def paramFussCatalanMatrix (R : Type*) [CommRing R] (r : ℕ) (s : R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    ∑ j ∈ Finset.range (n + 1),
      ((((r * j + 1) * (r * n).choose (n - j)) / ((r - 1) * n + j + 1) : ℕ) : R) *
        s ^ (n - j) * (k.choose j : R)

/-- Unfolding formula for `paramFussCatalanMatrix`. -/
theorem paramFussCatalanMatrix_def (R : Type*) [CommRing R] (r : ℕ) (s : R) :
    paramFussCatalanMatrix R r s =
      Matrix.of fun n k ↦
        ∑ j ∈ Finset.range (n + 1),
          ((((r * j + 1) * (r * n).choose (n - j)) / ((r - 1) * n + j + 1) : ℕ) : R) *
            s ^ (n - j) * (k.choose j : R) :=
  rfl

/-- Entry evaluation for `paramFussCatalanMatrix`. -/
@[simp, grind =]
theorem paramFussCatalanMatrix_apply (R : Type*) [CommRing R] (r : ℕ) (s : R) (n k : ℕ) :
    paramFussCatalanMatrix R r s n k =
      ∑ j ∈ Finset.range (n + 1),
        ((((r * j + 1) * (r * n).choose (n - j)) / ((r - 1) * n + j + 1) : ℕ) : R) *
          s ^ (n - j) * (k.choose j : R) :=
  rfl

/-- Specializing `paramFussCatalanMatrix R r 1` (`r ≥ 1`) recovers `fussCatalanMatrix R r`. -/
@[simp]
theorem paramFussCatalanMatrix_one (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    paramFussCatalanMatrix R r 1 = fussCatalanMatrix R (r : ℤ) := by
  ext n k
  rw [paramFussCatalanMatrix_apply, fussCatalanMatrix_natCast_eq_sum_choose R hr n k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Rescaled Catalan Riordan factor `(g_2(sX), X g_2(sX))` over any commutative ring `R`. -/
noncomputable def rescaledCatalanRiordan (R : Type*) [CommRing R] (s : R) :
    Combinatorics.RiordanArray R where
  g := PowerSeries.rescale s (fussCatalanSeries R 2)
  f := PowerSeries.X * PowerSeries.rescale s (fussCatalanSeries R 2)
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp

/-- Appell deformation factor `(1, X(1 + (1 - s)X))` over any commutative ring `R`. -/
noncomputable def oneSubSShiftRiordan (R : Type*) [CommRing R] (s : R) :
    Combinatorics.RiordanArray R where
  g := 1
  f := PowerSeries.X * (1 + PowerSeries.C (1 - s) * PowerSeries.X)
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp

/-- `s`-parameterized Catalan Riordan array `(g_2(sX), X g_2(sX)) * (1, X(1 + (1 - s)X))` whose
rectification is `paramFussCatalanMatrix R 2 s`. -/
noncomputable def paramCatalanRiordan (R : Type*) [CommRing R] (s : R) :
    Combinatorics.RiordanArray R :=
  rescaledCatalanRiordan R s * oneSubSShiftRiordan R s

/-- Unfolding formula for `paramCatalanRiordan`. -/
theorem paramCatalanRiordan_def (R : Type*) [CommRing R] (s : R) :
    paramCatalanRiordan R s = rescaledCatalanRiordan R s * oneSubSShiftRiordan R s :=
  rfl

private theorem rescale_catalan_eq (R : Type*) [CommRing R] (s : R) :
    PowerSeries.rescale s (fussCatalanSeries R 2) =
      1 + PowerSeries.C s * PowerSeries.X *
        PowerSeries.rescale s (fussCatalanSeries R 2) ^ 2 := by
  have hu : ((fussCatalanUnit R 2 ^ (2 : ℤ) : R⟦X⟧ˣ) : R⟦X⟧) = fussCatalanSeries R 2 ^ 2 := by
    change ((fussCatalanUnit R 2 ^ ((2 : ℕ) : ℤ) : R⟦X⟧ˣ) : R⟦X⟧) = _
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_fussCatalanUnit]
  have hf := fussCatalanSeries_eq R 2
  rw [hu] at hf
  have heq := congrArg (PowerSeries.rescale s) hf
  simpa only [map_add, map_one, map_mul, map_pow, PowerSeries.rescale_X, mul_assoc] using heq

/-- Component formulas for `paramCatalanRiordan R s`:
`g = g_2(sX)` and `f = X * (1 + X * g_2(sX) ^ 2)`. -/
theorem paramCatalanRiordan_components (R : Type*) [CommRing R] (s : R) :
    (paramCatalanRiordan R s).g = PowerSeries.rescale s (fussCatalanSeries R 2) ∧
    (paramCatalanRiordan R s).f =
      PowerSeries.X * (1 + PowerSeries.X * PowerSeries.rescale s (fussCatalanSeries R 2) ^ 2) := by
  let c : R⟦X⟧ := PowerSeries.rescale s (fussCatalanSeries R 2)
  have hc : c = 1 + PowerSeries.C s * PowerSeries.X * c ^ 2 := rescale_catalan_eq R s
  have hs : PowerSeries.HasSubst (PowerSeries.X * c) := .of_constantCoeff_zero' (by simp)
  constructor
  · simp [paramCatalanRiordan, rescaledCatalanRiordan, oneSubSShiftRiordan]
  · dsimp [paramCatalanRiordan, rescaledCatalanRiordan, oneSubSShiftRiordan]
    change (PowerSeries.X * (1 + PowerSeries.C (1 - s) * PowerSeries.X)).subst (PowerSeries.X * c) =
      PowerSeries.X * (1 + PowerSeries.X * c ^ 2)
    rw [← PowerSeries.coe_substAlgHom hs, map_mul, PowerSeries.substAlgHom_X hs, map_add, map_one,
      map_mul, PowerSeries.substAlgHom_X hs]
    have hcomm : (PowerSeries.substAlgHom hs) (PowerSeries.C (1 - s)) = PowerSeries.C (1 - s) :=
      (PowerSeries.substAlgHom hs).commutes (1 - s)
    rw [hcomm, map_sub, map_one]
    linear_combination PowerSeries.X * hc

/-- Radical (`posSqrt`) characterization of `paramCatalanRiordan R s`:
`2 s X g = 1 - posSqrt (1 - 4 s X)` and
`2 s² f = 1 - 2 s (1 - s) X - posSqrt (1 - 4 s X)`. -/
theorem paramCatalanRiordan_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] (s : R) :
    2 * PowerSeries.C s * PowerSeries.X * (paramCatalanRiordan R s).g =
      1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.C s * PowerSeries.X) ∧
    2 * PowerSeries.C (s ^ 2) * (paramCatalanRiordan R s).f =
      1 - 2 * PowerSeries.C (s * (1 - s)) * PowerSeries.X -
        PowerSeries.posSqrt (1 - 4 * PowerSeries.C s * PowerSeries.X) := by
  obtain ⟨hg, hf⟩ := paramCatalanRiordan_components R s
  let c : R⟦X⟧ := PowerSeries.rescale s (fussCatalanSeries R 2)
  have hc : c = 1 + PowerSeries.C s * PowerSeries.X * c ^ 2 := rescale_catalan_eq R s
  have hsqrt : 1 - 2 * PowerSeries.C s * PowerSeries.X * c =
      PowerSeries.posSqrt (1 - 4 * PowerSeries.C s * PowerSeries.X) := by
    refine PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_
    · simp
    · linear_combination -4 * PowerSeries.C s * PowerSeries.X * hc
  refine ⟨?_, ?_⟩
  · rw [hg]
    change 2 * PowerSeries.C s * PowerSeries.X * c = _
    linear_combination -hsqrt
  · rw [hf]
    change 2 * PowerSeries.C (s ^ 2) * (PowerSeries.X * (1 + PowerSeries.X * c ^ 2)) = _
    simp only [map_pow, map_mul, map_sub, map_one]
    linear_combination -hsqrt - 2 * PowerSeries.C s * PowerSeries.X * hc

/-- **Rectification theorem for `paramCatalanRiordan`**:
over any commutative ring `R` and any parameter `s : R`, the rectification of
`(g_2(sX), X g_2(sX)) * (1, X(1 + (1 - s)X))` equals `paramFussCatalanMatrix R 2 s`. -/
theorem rectify_paramCatalanRiordan (R : Type*) [CommRing R] (s : R) :
    rectify (paramCatalanRiordan R s) = paramFussCatalanMatrix R 2 s := by
  let E : Combinatorics.RiordanArray R :=
    { g := PowerSeries.rescale s (fussCatalanSeries R 2)
      f := PowerSeries.X * PowerSeries.rescale s (fussCatalanSeries R 2) ^ 2
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp }
  have hRB : rightBinomDownshift E = paramCatalanRiordan R s := by
    obtain ⟨hg, hf⟩ := paramCatalanRiordan_components R s
    exact riordan_ext hg.symm hf.symm
  rw [← hRB, ← mulPascalTranspose_toMatrix_eq_rectify]
  ext n k
  rw [mulPascalTranspose_apply, paramFussCatalanMatrix_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hEj : E.toMatrix n j =
      ((((2 * j + 1) * (2 * n).choose (n - j)) / ((2 - 1) * n + j + 1) : ℕ) : R) * s ^ (n - j) := by
    rw [Combinatorics.RiordanArray.toMatrix_apply, Combinatorics.RiordanArray.entry_def]
    dsimp [E]
    have hpow :
        PowerSeries.rescale s (fussCatalanSeries R 2) *
          (PowerSeries.X * PowerSeries.rescale s (fussCatalanSeries R 2) ^ 2) ^ j =
          PowerSeries.X ^ j *
            PowerSeries.rescale s (fussCatalanSeries R 2 ^ (2 * j + 1)) := by
      rw [mul_pow, ← pow_mul, map_pow, pow_add, pow_one]
      ring
    rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_left hjle, PowerSeries.coeff_rescale]
    have hp := preFussCatalanRiordan_entry_natCast R (r := 2) (by omega) n j
    rw [ite_eq_left hjle] at hp
    simp only [Nat.cast_ofNat] at hp
    rw [← hp, Combinatorics.RiordanArray.entry_def, preFussCatalanRiordan_g,
      preFussCatalanRiordan_f]
    have h2 : ((fussCatalanUnit R 2 ^ (2 : ℤ) : R⟦X⟧ˣ) : R⟦X⟧) = fussCatalanSeries R 2 ^ 2 := by
      change ((fussCatalanUnit R 2 ^ ((2 : ℕ) : ℤ) : R⟦X⟧ˣ) : R⟦X⟧) = _
      rw [zpow_natCast, Units.val_pow_eq_pow_val, val_fussCatalanUnit]
    rw [h2]
    have hpow2 :
        fussCatalanSeries R 2 * (PowerSeries.X * fussCatalanSeries R 2 ^ 2) ^ j =
          PowerSeries.X ^ j * (fussCatalanSeries R 2 ^ (2 * j + 1)) := by
      rw [mul_pow, ← pow_mul, pow_add, pow_one]
      ring
    rw [hpow2, PowerSeries.coeff_X_pow_mul', ite_eq_left hjle, mul_comm]
  rw [hEj]

/-- Exact `4 × 4` leading submatrix of `paramFussCatalanMatrix R 2 s` (`5 * s ^ 3` at `(3, 0)`). -/
theorem paramFussCatalanMatrix_two_table (R : Type*) [CommRing R] (s : R) :
    (paramFussCatalanMatrix R 2 s).leadPrincipal 3 =
      !![1, 1, 1, 1;
         s, s + 1, s + 2, s + 3;
         2 * s ^ 2, 2 * s ^ 2 + 3 * s, 2 * s ^ 2 + 6 * s + 1, 2 * s ^ 2 + 9 * s + 3;
         5 * s ^ 3, 5 * s ^ 3 + 9 * s ^ 2, 5 * s ^ 3 + 18 * s ^ 2 + 5 * s,
           5 * s ^ 3 + 27 * s ^ 2 + 15 * s + 1] := by
  have hc : (Nat.choose 2 1 = 2) ∧ (Nat.choose 4 2 = 6) ∧ (Nat.choose 4 1 = 4) ∧
      (Nat.choose 6 3 = 20) ∧ (Nat.choose 6 2 = 15) ∧ (Nat.choose 6 1 = 6) ∧
      (Nat.choose 3 1 = 3) ∧ (Nat.choose 3 2 = 3) ∧
      (Nat.choose 1 2 = 0) ∧ (Nat.choose 1 3 = 0) ∧ (Nat.choose 2 3 = 0) := by decide
  obtain ⟨h21, h42, h41, h63, h62, h61, h31, h32, h12, h13, h23⟩ := hc
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [Matrix.leadPrincipal_apply, paramFussCatalanMatrix_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, h21, h42, h41, h63, h62, h61, h31, h32, h12, h13, h23]
    first | (norm_num; done) | (norm_num; ring)

/-- Counterexample witnessing the `(3, 0)` exponent typo: at `s = 2`,
`paramFussCatalanMatrix ℤ 2 2 3 0 = 40 ≠ 5 * 2 ^ 2`. -/
theorem paramFussCatalanMatrix_two_three_zero_ne_sq :
    paramFussCatalanMatrix ℤ 2 2 3 0 ≠ 5 * (2 : ℤ) ^ 2 ∧
      paramFussCatalanMatrix ℤ 2 2 3 0 = 5 * (2 : ℤ) ^ 3 := by
  simp only [paramFussCatalanMatrix_apply, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

/-! ### 3. General Bell-Inverse Family and Examples 19 and 20 -/

/-- Inverse `(1 / (1 + X q(X)), X / (1 + X q(X)))⁻¹` of a normalized reciprocal Bell Riordan pair,
whose production matrix has column `0` equal to `q(X)` and `A`-series `1 + X q(X)`. -/
noncomputable def bellInvRiordan (R : Type*) [CommRing R] (q : R⟦X⟧) :
    Combinatorics.RiordanArray R :=
  ({ g := PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1
     f := PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1
     isUnit_constantCoeff_g := by simp
     constantCoeff_f := by simp
     isUnit_coeff_one_f := by
       rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
       simp } : Combinatorics.RiordanArray R)⁻¹

/-- `bellInvRiordan R q` is normalized (`g(0) = 1`). -/
theorem isNormalized_bellInvRiordan (R : Type*) [CommRing R] (q : R⟦X⟧) :
    (bellInvRiordan R q).IsNormalized := by
  have h1 : ({ g := PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1
               f := PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1
               isUnit_constantCoeff_g := by simp
               constantCoeff_f := by simp
               isUnit_coeff_one_f := by
                 rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
                 simp } : Combinatorics.RiordanArray R).IsNormalized := by
    simp [Combinatorics.RiordanArray.isNormalized_iff]
  exact h1.inv

@[simp]
private theorem bellInvRiordan_inv_g (R : Type*) [CommRing R] (q : R⟦X⟧) :
    ((bellInvRiordan R q)⁻¹).g = PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 := by
  rw [bellInvRiordan, inv_inv]

private theorem bellInvRiordan_inv_f (R : Type*) [CommRing R] (q : R⟦X⟧) :
    ((bellInvRiordan R q)⁻¹).f =
      PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 := by
  rw [bellInvRiordan, inv_inv]

/-- `bellInvRiordan R q` is a Bell Riordan array: `X * g(X) = f(X)`, i.e. `g(X) = f(X) / X`. -/
theorem bellInvRiordan_X_mul_g_eq_f (R : Type*) [CommRing R] (q : R⟦X⟧) :
    PowerSeries.X * (bellInvRiordan R q).g = (bellInvRiordan R q).f := by
  let E := (bellInvRiordan R q)⁻¹
  have hEf : E.f = PowerSeries.X * E.g := by
    change ((bellInvRiordan R q)⁻¹).f = PowerSeries.X * ((bellInvRiordan R q)⁻¹).g
    rw [bellInvRiordan_inv_f, bellInvRiordan_inv_g]
  have hmul : E * bellInvRiordan R q = 1 := inv_mul_cancel _
  have hgf : E.g * (bellInvRiordan R q).g.subst E.f = 1 :=
    congrArg Combinatorics.RiordanArray.g hmul
  have hff : (bellInvRiordan R q).f.subst E.f = PowerSeries.X :=
    congrArg Combinatorics.RiordanArray.f hmul
  have hs : PowerSeries.HasSubst E.f := E.hasSubst_f
  have hsub : (PowerSeries.X * (bellInvRiordan R q).g).subst E.f =
      ((bellInvRiordan R q).f).subst E.f := by
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs, hff]
    calc
      E.f * ((bellInvRiordan R q).g).subst E.f
          = PowerSeries.X * (E.g * ((bellInvRiordan R q).g).subst E.f) := by rw [hEf]; ring
      _ = PowerSeries.X := by rw [hgf, mul_one]
  have hcomp := congrArg (PowerSeries.subst (bellInvRiordan R q).f) hsub
  have hfinv : E.f.subst (bellInvRiordan R q).f = PowerSeries.X :=
    congrArg Combinatorics.RiordanArray.f (mul_inv_cancel (bellInvRiordan R q))
  rw [PowerSeries.subst_comp_subst_apply hs (bellInvRiordan R q).hasSubst_f,
    PowerSeries.subst_comp_subst_apply hs (bellInvRiordan R q).hasSubst_f, hfinv,
    PowerSeries.X_subst, PowerSeries.X_subst] at hcomp
  exact hcomp

/-- Exact `(A, Z)`-series of `bellInvRiordan R q`: `A(X) = 1 + X q(X)` and `Z(X) = q(X)`. -/
theorem bellInvRiordan_aSeries_zSeries (R : Type*) [CommRing R] (q : R⟦X⟧) :
    (bellInvRiordan R q).aSeries = 1 + PowerSeries.X * q ∧
    (bellInvRiordan R q).zSeries (isNormalized_bellInvRiordan R q) = q := by
  let D := bellInvRiordan R q
  have hinv_g : (D⁻¹).g = PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 :=
    bellInvRiordan_inv_g R q
  have hinv_f : (D⁻¹).f = PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 :=
    bellInvRiordan_inv_f R q
  have hp : (1 + PowerSeries.X * q) * PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hA : D.aSeries = 1 + PowerSeries.X * q := by
    have h1 := D.inv_f_mul_aSeries_eq_X
    have h2 : (D⁻¹).f * (1 + PowerSeries.X * q) = PowerSeries.X := by
      rw [hinv_f]
      calc
        (PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1) * (1 + PowerSeries.X * q)
            = PowerSeries.X *
                ((1 + PowerSeries.X * q) * PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1) := by
              ring
        _ = PowerSeries.X := by rw [hp, mul_one]
    have h3 : PowerSeries.X * (PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 * D.aSeries) =
        PowerSeries.X * (PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 *
          (1 + PowerSeries.X * q)) := by
      rw [hinv_f] at h1 h2; linear_combination h1 - h2
    have h4 := congrArg PowerSeries.shift h3
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_X_mul] at h4
    have hu : IsUnit (PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    exact hu.mul_left_cancel h4
  refine ⟨hA, ?_⟩
  have hZ := inv_g_mul_aSeries D (isNormalized_bellInvRiordan R q)
  rw [hinv_g, hA] at hZ
  have hZ' : PowerSeries.X * D.zSeries (isNormalized_bellInvRiordan R q) = PowerSeries.X * q := by
    have hcomm : PowerSeries.invOfUnit (1 + PowerSeries.X * q) 1 * (1 + PowerSeries.X * q) = 1 := by
      rwa [mul_comm]
    linear_combination hZ - hcomm
  simpa only [PowerSeries.shift_X_mul] using congrArg PowerSeries.shift hZ'

/-- Base Riordan array `(1 / (1 + X³), X / (1 + X³))⁻¹ = (t(X³), X t(X³))`. -/
noncomputable def ex16BaseRiordan (R : Type*) [CommRing R] : Combinatorics.RiordanArray R :=
  bellInvRiordan R (PowerSeries.X ^ 2)

/-- `ex16BaseRiordan R` equals `(t(X³), X t(X³))` where `t = fussCatalanSeries R 3`. -/
theorem ex16BaseRiordan_eq_ternary (R : Type*) [CommRing R] :
    (ex16BaseRiordan R).g = (fussCatalanSeries R 3).subst (PowerSeries.X ^ 3) ∧
    (ex16BaseRiordan R).f =
      PowerSeries.X * (fussCatalanSeries R 3).subst (PowerSeries.X ^ 3) := by
  have hs3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : R⟦X⟧) := .of_constantCoeff_zero' (by simp)
  let t3 : R⟦X⟧ := (fussCatalanSeries R 3).subst (PowerSeries.X ^ 3)
  have ht3_0 : PowerSeries.constantCoeff t3 = 1 := by
    dsimp [t3]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range _ (by simp) 0, Finset.sum_range_one]
    simp
  let T : Combinatorics.RiordanArray R :=
    { g := t3
      f := PowerSeries.X * t3
      isUnit_constantCoeff_g := by simp [ht3_0]
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, ht3_0]
        exact isUnit_one }
  suffices h : T * (ex16BaseRiordan R)⁻¹ = 1 by
    have hT : ex16BaseRiordan R = T := (mul_inv_eq_one.mp h).symm
    rw [hT]; exact ⟨rfl, rfl⟩
  have hu3 : ((fussCatalanUnit R 3 ^ (3 : ℤ) : R⟦X⟧ˣ) : R⟦X⟧) = fussCatalanSeries R 3 ^ 3 := by
    change ((fussCatalanUnit R 3 ^ ((3 : ℕ) : ℤ) : R⟦X⟧ˣ) : R⟦X⟧) = _
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_fussCatalanUnit]
  have hf3 := fussCatalanSeries_eq R 3
  rw [hu3] at hf3
  have ht := congrArg (PowerSeries.subst (PowerSeries.X ^ 3 : R⟦X⟧)) hf3
  rw [PowerSeries.subst_add hs3, PowerSeries.subst_one, PowerSeries.subst_mul hs3,
    PowerSeries.subst_pow hs3, PowerSeries.subst_X hs3] at ht
  have ht3_eq : 1 + PowerSeries.X ^ 3 * t3 ^ 3 = t3 := ht.symm
  have hsXt : PowerSeries.HasSubst (PowerSeries.X * t3) := .of_constantCoeff_zero' (by simp)
  have hp_sub : ((1 + PowerSeries.X * PowerSeries.X ^ 2 : R⟦X⟧) *
      PowerSeries.invOfUnit (1 + PowerSeries.X * PowerSeries.X ^ 2) 1).subst (PowerSeries.X * t3) =
      1 := by
    rw [PowerSeries.mul_invOfUnit _ 1 (by simp), PowerSeries.subst_one]
  rw [PowerSeries.subst_mul hsXt, PowerSeries.subst_add hsXt, PowerSeries.subst_one,
    PowerSeries.subst_mul hsXt, PowerSeries.subst_pow hsXt, PowerSeries.subst_X hsXt] at hp_sub
  have hprod : t3 *
      (PowerSeries.invOfUnit (1 + PowerSeries.X * PowerSeries.X ^ 2 : R⟦X⟧) 1).subst
        (PowerSeries.X * t3) = 1 := by
    rwa [show 1 + PowerSeries.X * t3 * (PowerSeries.X * t3) ^ 2 =
        1 + PowerSeries.X ^ 3 * t3 ^ 3 by ring, ht3_eq] at hp_sub
  apply riordan_ext
  · change t3 * ((ex16BaseRiordan R)⁻¹).g.subst (PowerSeries.X * t3) = 1
    rw [ex16BaseRiordan, bellInvRiordan_inv_g]; exact hprod
  · change ((ex16BaseRiordan R)⁻¹).f.subst (PowerSeries.X * t3) = PowerSeries.X
    rw [ex16BaseRiordan, bellInvRiordan_inv_f, PowerSeries.subst_mul hsXt,
      PowerSeries.subst_X hsXt, mul_assoc, hprod, mul_one]

/-- Exact `7 × 7` production-matrix table of `ex16BaseRiordan ℤ`. -/
theorem ex16BaseRiordan_production_table :
    (productionMatrix (ex16BaseRiordan ℤ).toMatrix
      (ex16BaseRiordan ℤ).isLowerTriangular_toMatrix
      (ex16BaseRiordan ℤ).isUnit_entry_diag).leadPrincipal 6 =
      !![0, 1, 0, 0, 0, 0, 0;
         0, 0, 1, 0, 0, 0, 0;
         1, 0, 0, 1, 0, 0, 0;
         0, 1, 0, 0, 1, 0, 0;
         0, 0, 1, 0, 0, 1, 0;
         0, 0, 0, 1, 0, 0, 1;
         0, 0, 0, 0, 1, 0, 0] := by
  obtain ⟨hA, hZ⟩ := bellInvRiordan_aSeries_zSeries ℤ (PowerSeries.X ^ 2)
  ext i j
  fin_cases j
  · fin_cases i <;>
      simp [ex16BaseRiordan, productionMatrix_riordanArray_zero _ (isNormalized_bellInvRiordan _ _),
        Combinatorics.RiordanArray.zSeq_def, hZ, PowerSeries.coeff_X_pow]
  all_goals
    fin_cases i <;>
      simp [ex16BaseRiordan, productionMatrix_riordanArray_succ,
        Combinatorics.RiordanArray.aSeq_def, hA, ← pow_succ', PowerSeries.coeff_X_pow]

/-- Factorization
`(t(X³), X(1 + X t(X³))) = (1 / (1 + X³), X / (1 + X³))⁻¹ * (1, X / (1 - X + X²))`. -/
theorem ex16RightBinom_eq_mul (R : Type*) [CommRing R] :
    rightBinomDownshift (ex16BaseRiordan R) =
      ex16BaseRiordan R *
        { g := 1
          f := PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X + PowerSeries.X ^ 2) 1
          isUnit_constantCoeff_g := by simp
          constantCoeff_f := by simp
          isUnit_coeff_one_f := by
            rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
            simp } := by
  dsimp [ex16BaseRiordan, bellInvRiordan]
  rw [rightBinomDownshift_inv_eq_mul]
  congr 1
  apply riordan_ext
  · rfl
  · rw [oneAddXMulFRiordan_f]
    dsimp
    let p : R⟦X⟧ := 1 + PowerSeries.X * PowerSeries.X ^ 2
    let q : R⟦X⟧ := 1 - PowerSeries.X + PowerSeries.X ^ 2
    have hq1 : p * PowerSeries.invOfUnit p 1 = 1 := PowerSeries.mul_invOfUnit p 1 (by simp [p])
    have hq2 : q * PowerSeries.invOfUnit q 1 = 1 := PowerSeries.mul_invOfUnit q 1 (by simp [q])
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [p, q] : IsUnit (PowerSeries.constantCoeff (p * q)))).mul_left_cancel ?_
    calc
      (p * q) * ((1 + PowerSeries.X) * (PowerSeries.X * PowerSeries.invOfUnit p 1))
          = (p * PowerSeries.invOfUnit p 1) * (q * (1 + PowerSeries.X) * PowerSeries.X) := by ring
      _ = p * PowerSeries.X * 1 := by rw [hq1]; dsimp [p, q]; ring
      _ = p * PowerSeries.X * (q * PowerSeries.invOfUnit q 1) := by rw [hq2]
      _ = (p * q) * (PowerSeries.X * PowerSeries.invOfUnit q 1) := by ring

/-- Counterexample witness for `X(1 + t(X³))` vs `X(1 + X t(X³))` in `rightBinomDownshift` of
`ex16BaseRiordan ℤ`: `[X¹] (rightBinomDownshift (ex16BaseRiordan ℤ)).f = 1` whereas
`[X¹] (X * (1 + t(X³))) = 2`. -/
theorem erratum_line_1236_int :
    PowerSeries.coeff 1 (rightBinomDownshift (ex16BaseRiordan ℤ)).f = 1 ∧
      PowerSeries.coeff 1
        (PowerSeries.X *
          (1 + (fussCatalanSeries ℤ 3).subst (PowerSeries.X ^ 3 : ℤ⟦X⟧))) = 2 ∧
      (rightBinomDownshift (ex16BaseRiordan ℤ)).f ≠
        PowerSeries.X *
          (1 + (fussCatalanSeries ℤ 3).subst (PowerSeries.X ^ 3 : ℤ⟦X⟧)) := by
  have h1 : PowerSeries.coeff 1 (rightBinomDownshift (ex16BaseRiordan ℤ)).f = 1 := by
    dsimp [rightBinomDownshift]
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add,
      map_one, (ex16BaseRiordan ℤ).constantCoeff_f, add_zero]
  have h2 : PowerSeries.coeff 1
      (PowerSeries.X *
        (1 + (fussCatalanSeries ℤ 3).subst (PowerSeries.X ^ 3 : ℤ⟦X⟧))) = 2 := by
    rw [PowerSeries.coeff_succ_X_mul 0, map_add, PowerSeries.coeff_one, ite_eq_left rfl,
      PowerSeries.coeff_subst_eq_sum_range _ (by simp) 0, Finset.sum_range_one]
    simp
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hc := congrArg (PowerSeries.coeff 1) heq
  rw [h1, h2] at hc
  norm_num at hc

/-- Exact connection between `(rightBinomDownshift (ex16BaseRiordan ℚ))⁻¹` and
`(ex16InvGSeries ℚ, ex16InvFSeries ℚ)`. -/
theorem ex16RightBinom_inv_components :
    ((rightBinomDownshift (ex16BaseRiordan ℚ))⁻¹).g = ex16InvGSeries ℚ ∧
    ((rightBinomDownshift (ex16BaseRiordan ℚ))⁻¹).f = ex16InvFSeries ℚ := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let q : ℚ⟦X⟧ := 1 - PowerSeries.X + PowerSeries.X ^ 2
  let u : ℚ⟦X⟧ := PowerSeries.X * PowerSeries.invOfUnit q 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu0
  let A : Combinatorics.RiordanArray ℚ :=
    { g := 1
      f := u
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := hu0
      isUnit_coeff_one_f := by
        dsimp [u]
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [q] }
  let E : Combinatorics.RiordanArray ℚ :=
    { g := ex16InvGSeries ℚ
      f := ex16InvFSeries ℚ
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by simp }
  suffices hAE : A * E = (ex16BaseRiordan ℚ)⁻¹ by
    have hmul : rightBinomDownshift (ex16BaseRiordan ℚ) * E = 1 := by
      rw [ex16RightBinom_eq_mul, mul_assoc]
      change ex16BaseRiordan ℚ * (A * E) = 1
      rw [hAE, mul_inv_cancel]
    have hinv : (rightBinomDownshift (ex16BaseRiordan ℚ))⁻¹ = E :=
      inv_eq_of_mul_eq_one_right hmul
    rw [hinv]; exact ⟨rfl, rfl⟩
  have hqu : q * u = PowerSeries.X := by
    dsimp [u]
    rw [← mul_assoc, mul_comm q PowerSeries.X, mul_assoc,
      PowerSeries.mul_invOfUnit q 1 (by simp [q]), mul_one]
  have hgu : (1 + PowerSeries.X ^ 3) * (ex16InvGSeries ℚ).subst u = 1 := ex16InvGSeries_subst_rat
  have hp3 : (1 + PowerSeries.X * PowerSeries.X ^ 2 : ℚ⟦X⟧) = 1 + PowerSeries.X ^ 3 := by ring
  apply riordan_ext
  · change 1 * (ex16InvGSeries ℚ).subst u = ((ex16BaseRiordan ℚ)⁻¹).g
    rw [ex16BaseRiordan, bellInvRiordan_inv_g, one_mul, hp3]
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp : IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.X ^ 3 : ℚ⟦X⟧)))).mul_left_cancel
      ?_
    rw [hgu, PowerSeries.mul_invOfUnit _ 1 (by simp)]
  · change (ex16InvFSeries ℚ).subst u = ((ex16BaseRiordan ℚ)⁻¹).f
    rw [ex16BaseRiordan, bellInvRiordan_inv_f, hp3]
    have hgf0 :
        (1 + ((2 : ℕ) : ℚ⟦X⟧) * PowerSeries.X) * ex16InvFSeries ℚ =
          PowerSeries.X * (ex16InvGSeries ℚ + PowerSeries.X) := by
      have h1 := ex16InvGSeries_eq_posSqrt ℚ
      have h2 := ex16InvFSeries_eq_posSqrt ℚ
      simp only [Nat.cast_ofNat]
      refine (PowerSeries.isUnit_iff_constantCoeff.mpr
        (by norm_num [map_mul, map_ofNat] :
          IsUnit (PowerSeries.constantCoeff (2 * (1 + 3 * PowerSeries.X : ℚ⟦X⟧))))).mul_left_cancel
        ?_
      linear_combination (1 + 2 * PowerSeries.X) * h2 - PowerSeries.X * h1
    have hgf := congrArg (PowerSeries.subst u) hgf0
    rw [← PowerSeries.coe_substAlgHom hu, map_mul, map_add,
      map_one, map_mul, map_natCast, PowerSeries.substAlgHom_X hu, map_mul,
      PowerSeries.substAlgHom_X hu, map_add, PowerSeries.substAlgHom_X hu] at hgf
    simp only [Nat.cast_ofNat, PowerSeries.coe_substAlgHom] at hgf
    have hq_gf := congrArg ((q ^ 2 * (1 + PowerSeries.X ^ 3)) * ·) hgf
    have h1 : (q ^ 2 * (1 + PowerSeries.X ^ 3)) * ((1 + 2 * u) * (ex16InvFSeries ℚ).subst u) =
        q * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
          ((1 + PowerSeries.X ^ 3) * (ex16InvFSeries ℚ).subst u) := by
      calc
        (q ^ 2 * (1 + PowerSeries.X ^ 3)) * ((1 + 2 * u) * (ex16InvFSeries ℚ).subst u)
            = q * (q + 2 * (q * u)) * ((1 + PowerSeries.X ^ 3) * (ex16InvFSeries ℚ).subst u) := by
              ring
        _ = q * (q + 2 * PowerSeries.X) *
              ((1 + PowerSeries.X ^ 3) * (ex16InvFSeries ℚ).subst u) := by rw [hqu]
        _ = q * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
              ((1 + PowerSeries.X ^ 3) * (ex16InvFSeries ℚ).subst u) := by dsimp [q]; ring
    have h2 : (q ^ 2 * (1 + PowerSeries.X ^ 3)) * (u * ((ex16InvGSeries ℚ).subst u + u)) =
        q * (1 + PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.X := by
      calc
        (q ^ 2 * (1 + PowerSeries.X ^ 3)) * (u * ((ex16InvGSeries ℚ).subst u + u))
            = (q * u) * (q * ((1 + PowerSeries.X ^ 3) * (ex16InvGSeries ℚ).subst u) +
                (1 + PowerSeries.X ^ 3) * (q * u)) := by ring
        _ = PowerSeries.X * (q * 1 + (1 + PowerSeries.X ^ 3) * PowerSeries.X) := by rw [hqu, hgu]
        _ = q * (1 + PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.X := by dsimp [q]; ring
    rw [h1, h2] at hq_gf
    have hfu : (1 + PowerSeries.X ^ 3) * (ex16InvFSeries ℚ).subst u = PowerSeries.X :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr
        (by simp [q] : IsUnit (PowerSeries.constantCoeff
          (q * (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧))))).mul_left_cancel hq_gf
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp : IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.X ^ 3 : ℚ⟦X⟧)))).mul_left_cancel
      ?_
    rw [hfu, ← mul_assoc, mul_comm (1 + PowerSeries.X ^ 3) PowerSeries.X, mul_assoc,
      PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]

/-- Base Bell Riordan array `(1 / (1 + X + X² + X³), X / (1 + X + X² + X³))⁻¹`. -/
noncomputable def ex17BaseRiordan (R : Type*) [CommRing R] : Combinatorics.RiordanArray R :=
  bellInvRiordan R (1 + PowerSeries.X + PowerSeries.X ^ 2)

/-- Exact `7 × 7` production-matrix table of `ex17BaseRiordan ℤ`. -/
theorem ex17BaseRiordan_production_table :
    (productionMatrix (ex17BaseRiordan ℤ).toMatrix
      (ex17BaseRiordan ℤ).isLowerTriangular_toMatrix
      (ex17BaseRiordan ℤ).isUnit_entry_diag).leadPrincipal 6 =
      !![1, 1, 0, 0, 0, 0, 0;
         1, 1, 1, 0, 0, 0, 0;
         1, 1, 1, 1, 0, 0, 0;
         0, 1, 1, 1, 1, 0, 0;
         0, 0, 1, 1, 1, 1, 0;
         0, 0, 0, 1, 1, 1, 1;
         0, 0, 0, 0, 1, 1, 1] := by
  obtain ⟨hA, hZ⟩ :=
    bellInvRiordan_aSeries_zSeries ℤ (1 + PowerSeries.X + PowerSeries.X ^ 2)
  have hA' : (ex17BaseRiordan ℤ).aSeries =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    dsimp [ex17BaseRiordan]; rw [hA]; ring
  ext i j
  fin_cases j
  · fin_cases i <;>
      simp [ex17BaseRiordan, productionMatrix_riordanArray_zero _ (isNormalized_bellInvRiordan _ _),
        Combinatorics.RiordanArray.zSeq_def, hZ, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  all_goals
    fin_cases i <;>
      simp [productionMatrix_riordanArray_succ,
        Combinatorics.RiordanArray.aSeq_def, hA', PowerSeries.coeff_X_pow, PowerSeries.coeff_X]

/-- Erratum witness: the printed first component `X / (1 + X + X² + X³)` has constant coefficient
`0`, so its constant coefficient is not a unit over `ℤ`. -/
theorem ex17_typo_first_component_not_isUnit :
    ¬ IsUnit (PowerSeries.constantCoeff
      (PowerSeries.X * PowerSeries.invOfUnit
        (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 : ℤ⟦X⟧) 1)) := by
  simp

/-- Repaired factorization
`rightBinomDownshift (ex17BaseRiordan R) = ex17BaseRiordan R * (1, X / (1 + X²))`. -/
theorem ex17RightBinom_eq_mul (R : Type*) [CommRing R] :
    rightBinomDownshift (ex17BaseRiordan R) =
      ex17BaseRiordan R *
        { g := 1
          f := PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1
          isUnit_constantCoeff_g := by simp
          constantCoeff_f := by simp
          isUnit_coeff_one_f := by
            rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
            simp } := by
  dsimp [ex17BaseRiordan, bellInvRiordan]
  rw [rightBinomDownshift_inv_eq_mul]
  congr 1
  apply riordan_ext
  · rfl
  · rw [oneAddXMulFRiordan_f]
    dsimp
    let p : R⟦X⟧ := 1 + PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2)
    have hq1 : p * PowerSeries.invOfUnit p 1 = 1 := PowerSeries.mul_invOfUnit p 1 (by simp [p])
    have hq2 : (1 + PowerSeries.X ^ 2 : R⟦X⟧) *
        PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [p] : IsUnit (PowerSeries.constantCoeff
        (p * (1 + PowerSeries.X ^ 2 : R⟦X⟧))))).mul_left_cancel ?_
    calc
      (p * (1 + PowerSeries.X ^ 2)) *
          ((1 + PowerSeries.X) * (PowerSeries.X * PowerSeries.invOfUnit p 1))
          = (p * PowerSeries.invOfUnit p 1) *
              ((1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X) * PowerSeries.X) := by ring
      _ = p * PowerSeries.X * 1 := by rw [hq1]; dsimp [p]; ring
      _ = p * PowerSeries.X *
            ((1 + PowerSeries.X ^ 2) * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1) := by
            rw [hq2]
      _ = (p * (1 + PowerSeries.X ^ 2)) *
            (PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1) := by ring

/-- Exact connection between `(rightBinomDownshift (ex17BaseRiordan ℚ))⁻¹` and
`(ex17InvGSeries ℚ, ex17InvFSeries ℚ)`. -/
theorem ex17RightBinom_inv_components :
    ((rightBinomDownshift (ex17BaseRiordan ℚ))⁻¹).g = ex17InvGSeries ℚ ∧
    ((rightBinomDownshift (ex17BaseRiordan ℚ))⁻¹).f = ex17InvFSeries ℚ := by
  let A : Combinatorics.RiordanArray ℚ :=
    { g := 1, f := ex17RiordanBase.f, isUnit_constantCoeff_g := by simp,
      constantCoeff_f := ex17RiordanBase.constantCoeff_f,
      isUnit_coeff_one_f := ex17RiordanBase.isUnit_coeff_one_f }
  let E : Combinatorics.RiordanArray ℚ :=
    { g := ex17InvGSeries ℚ, f := ex17InvFSeries ℚ,
      isUnit_constantCoeff_g := by simp, constantCoeff_f := by simp, isUnit_coeff_one_f := by simp }
  suffices hAE : A * E = (ex17BaseRiordan ℚ)⁻¹ by
    have hmul : rightBinomDownshift (ex17BaseRiordan ℚ) * E = 1 := by
      rw [ex17RightBinom_eq_mul, mul_assoc]
      change ex17BaseRiordan ℚ * (A * E) = 1
      rw [hAE, mul_inv_cancel]
    rw [inv_eq_of_mul_eq_one_right hmul]; exact ⟨rfl, rfl⟩
  have hs : PowerSeries.HasSubst ex17RiordanBase.f := ex17RiordanBase.hasSubst_f
  have h1 : (1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f = 1 :=
    ex17ASeries_subst_fE
  have hq : (1 + PowerSeries.X ^ 2) * ex17RiordanBase.f = PowerSeries.X := ex17RiordanBase_qf
  let p : ℚ⟦X⟧ := 1 + PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2)
  have hp_fac : p = (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) := by dsimp [p]; ring
  have hp_inv : p * PowerSeries.invOfUnit p 1 = 1 := PowerSeries.mul_invOfUnit p 1 (by simp [p])
  apply riordan_ext
  · change 1 * (ex17InvGSeries ℚ).subst ex17RiordanBase.f = ((ex17BaseRiordan ℚ)⁻¹).g
    rw [ex17BaseRiordan, bellInvRiordan_inv_g, one_mul, ex17InvGSeries_def,
      PowerSeries.subst_sub hs, PowerSeries.subst_mul hs, PowerSeries.subst_add hs,
      PowerSeries.subst_one, PowerSeries.subst_X hs]
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [p] : IsUnit (PowerSeries.constantCoeff p))).mul_left_cancel ?_
    change p * ((1 + ex17RiordanBase.f) * (ex17ASeries ℚ).subst ex17RiordanBase.f -
        ex17RiordanBase.f) = p * PowerSeries.invOfUnit p 1
    rw [hp_inv, hp_fac]
    calc
      ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) *
          ((1 + ex17RiordanBase.f) * (ex17ASeries ℚ).subst ex17RiordanBase.f -
            ex17RiordanBase.f)
          = (1 + PowerSeries.X ^ 2 + (1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) *
              ((1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f) -
              (1 + PowerSeries.X) * ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) := by ring
      _ = (1 + PowerSeries.X ^ 2 + PowerSeries.X) * 1 - (1 + PowerSeries.X) * PowerSeries.X := by
            rw [hq, h1]
      _ = 1 := by ring
  · change (ex17InvFSeries ℚ).subst ex17RiordanBase.f = ((ex17BaseRiordan ℚ)⁻¹).f
    rw [ex17BaseRiordan, bellInvRiordan_inv_f, ex17InvFSeries_def, PowerSeries.subst_mul hs,
      PowerSeries.subst_X hs]
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [p] : IsUnit (PowerSeries.constantCoeff p))).mul_left_cancel ?_
    change p * (ex17RiordanBase.f * (ex17ASeries ℚ).subst ex17RiordanBase.f) =
      p * (PowerSeries.X * PowerSeries.invOfUnit p 1)
    calc
      p * (ex17RiordanBase.f * (ex17ASeries ℚ).subst ex17RiordanBase.f)
          = ((1 + PowerSeries.X ^ 2) * ex17RiordanBase.f) *
              ((1 + PowerSeries.X) * (ex17ASeries ℚ).subst ex17RiordanBase.f) := by
            rw [hp_fac]; ring
      _ = PowerSeries.X * 1 := by rw [hq, h1]
      _ = PowerSeries.X * (p * PowerSeries.invOfUnit p 1) := by rw [hp_inv]
      _ = p * (PowerSeries.X * PowerSeries.invOfUnit p 1) := by ring

/-! ### 4. Example 21: Motzkin-Bordered Production Matrix and Trigonometric Cubic Solutions -/

/-- Base `3`-banded Bell Riordan array `(1 / (1 + 2X + 2X² + X³), X / (1 + 2X + 2X² + X³))⁻¹`. -/
noncomputable def ex18BaseRiordan (R : Type*) [CommRing R] : Combinatorics.RiordanArray R :=
  bellInvRiordan R (2 + 2 * PowerSeries.X + PowerSeries.X ^ 2)

/-- Exact `7 × 7` production-matrix table of `ex18BaseRiordan ℤ`. -/
theorem ex18BaseRiordan_production_table :
    (productionMatrix (ex18BaseRiordan ℤ).toMatrix
      (ex18BaseRiordan ℤ).isLowerTriangular_toMatrix
      (ex18BaseRiordan ℤ).isUnit_entry_diag).leadPrincipal 6 =
      !![2, 1, 0, 0, 0, 0, 0;
         2, 2, 1, 0, 0, 0, 0;
         1, 2, 2, 1, 0, 0, 0;
         0, 1, 2, 2, 1, 0, 0;
         0, 0, 1, 2, 2, 1, 0;
         0, 0, 0, 1, 2, 2, 1;
         0, 0, 0, 0, 1, 2, 2] := by
  obtain ⟨hA, hZ⟩ :=
    bellInvRiordan_aSeries_zSeries ℤ (2 + 2 * PowerSeries.X + PowerSeries.X ^ 2)
  have hZ' : (ex18BaseRiordan ℤ).zSeries (isNormalized_bellInvRiordan _ _) =
      1 + 1 + PowerSeries.X + PowerSeries.X + PowerSeries.X ^ 2 := by
    dsimp [ex18BaseRiordan]; rw [hZ]; ring
  have hz : ∀ k, productionMatrix (ex18BaseRiordan ℤ).toMatrix
      (ex18BaseRiordan ℤ).isLowerTriangular_toMatrix
      (ex18BaseRiordan ℤ).isUnit_entry_diag k 0 =
      if k = 0 then 2 else if k = 1 then 2 else if k = 2 then 1 else 0 := by
    intro k
    rw [productionMatrix_riordanArray_zero (ex18BaseRiordan ℤ) (isNormalized_bellInvRiordan _ _)]
    change PowerSeries.coeff k ((ex18BaseRiordan ℤ).zSeries _) = _
    rw [hZ']
    rcases k with _ | _ | _ | k
    · simp
    · simp [PowerSeries.coeff_X_pow]
    · simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    · simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hA' : (ex18BaseRiordan ℤ).aSeries =
      1 + PowerSeries.X + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 2 +
        PowerSeries.X ^ 3 := by
    dsimp [ex18BaseRiordan]; rw [hA]; ring
  have hA_coeff : ∀ k, (ex18BaseRiordan ℤ).aSeq k =
      if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 2 else if k = 3 then 1 else 0 := by
    intro k
    rw [Combinatorics.RiordanArray.aSeq_def, hA']
    rcases k with _ | _ | _ | _ | k
    · simp
    · simp [PowerSeries.coeff_X_pow]
    · simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    · simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    · simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  ext i j
  fin_cases j
  · fin_cases i <;> simp [hz]
  all_goals
    fin_cases i <;> simp [productionMatrix_riordanArray_succ, hA_coeff]

/-- Right-binomial-downshifted Riordan array `rightBinomDownshift (ex18BaseRiordan R)`. -/
noncomputable def ex18NewRiordan (R : Type*) [CommRing R] : Combinatorics.RiordanArray R :=
  rightBinomDownshift (ex18BaseRiordan R)

/-- Factorization `ex18NewRiordan R = ex18BaseRiordan R * (1, X / (1 + X + X²))`. -/
theorem ex18NewRiordan_eq_mul (R : Type*) [CommRing R] :
    ex18NewRiordan R =
      ex18BaseRiordan R *
        { g := 1
          f := PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1
          isUnit_constantCoeff_g := by simp
          constantCoeff_f := by simp
          isUnit_coeff_one_f := by
            rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
            simp } := by
  dsimp [ex18NewRiordan, ex18BaseRiordan, bellInvRiordan]
  rw [rightBinomDownshift_inv_eq_mul]
  congr 1
  apply riordan_ext
  · rfl
  · rw [oneAddXMulFRiordan_f]
    dsimp
    let p : R⟦X⟧ := 1 + PowerSeries.X * (2 + 2 * PowerSeries.X + PowerSeries.X ^ 2)
    let q : R⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
    have hp_eq : p = (1 + PowerSeries.X) * q := by dsimp [p, q]; ring
    have hq1 : p * PowerSeries.invOfUnit p 1 = 1 := PowerSeries.mul_invOfUnit p 1 (by simp [p])
    have hq2 : q * PowerSeries.invOfUnit q 1 = 1 := PowerSeries.mul_invOfUnit q 1 (by simp [q])
    refine (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [p, q] : IsUnit (PowerSeries.constantCoeff (p * q)))).mul_left_cancel ?_
    calc
      (p * q) * ((1 + PowerSeries.X) * (PowerSeries.X * PowerSeries.invOfUnit p 1))
          = (p * PowerSeries.invOfUnit p 1) * (q * (1 + PowerSeries.X) * PowerSeries.X) := by ring
      _ = p * PowerSeries.X := by rw [hq1, hp_eq]; ring
      _ = p * PowerSeries.X * (q * PowerSeries.invOfUnit q 1) := by rw [hq2, mul_one]
      _ = (p * q) * (PowerSeries.X * PowerSeries.invOfUnit q 1) := by ring

private theorem ex18NewRiordan_inv_motzkin (R : Type*) [CommRing R] :
    (1 + PowerSeries.X * PowerSeries.motzkinSeries R) * ((ex18NewRiordan R)⁻¹).g =
      1 - PowerSeries.X - PowerSeries.X ^ 2 * PowerSeries.motzkinSeries R ∧
    (1 + PowerSeries.X * PowerSeries.motzkinSeries R) * ((ex18NewRiordan R)⁻¹).f =
      PowerSeries.X := by
  let M : R⟦X⟧ := PowerSeries.motzkinSeries R
  have hM : PowerSeries.X ^ 2 * M ^ 2 + PowerSeries.X * M + 1 = M :=
    PowerSeries.motzkinSeries_eq R
  have hM_inv : M * (1 - PowerSeries.X - PowerSeries.X ^ 2 * M) = 1 := by
    linear_combination -hM
  let q : R⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
  let A : Combinatorics.RiordanArray R :=
    { g := 1
      f := PowerSeries.X * PowerSeries.invOfUnit q 1
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [q] }
  let Ainv : Combinatorics.RiordanArray R :=
    { g := 1
      f := PowerSeries.X * M
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [M] }
  have hsXM : PowerSeries.HasSubst (PowerSeries.X * M) := .of_constantCoeff_zero' (by simp)
  have hq_sub : q.subst (PowerSeries.X * M) = M := by
    dsimp [q]
    rw [PowerSeries.subst_add hsXM, PowerSeries.subst_add hsXM, PowerSeries.subst_one,
      PowerSeries.subst_X hsXM, PowerSeries.subst_pow hsXM, PowerSeries.subst_X hsXM]
    linear_combination hM
  have hqinv_sub : M * (PowerSeries.invOfUnit q 1).subst (PowerSeries.X * M) = 1 := by
    have h1 := congrArg (PowerSeries.subst (PowerSeries.X * M))
      (PowerSeries.mul_invOfUnit q 1 (by simp [q]))
    rwa [PowerSeries.subst_mul hsXM, hq_sub, PowerSeries.subst_one] at h1
  have hAinv_eq : A⁻¹ = Ainv := by
    refine inv_eq_of_mul_eq_one_left ?_
    ext
    · simp [A, Ainv]
    · dsimp [A, Ainv]
      rw [PowerSeries.subst_mul hsXM, PowerSeries.subst_X hsXM, mul_assoc, hqinv_sub, mul_one]
  have hinv : (ex18NewRiordan R)⁻¹ = Ainv * (ex18BaseRiordan R)⁻¹ := by
    rw [ex18NewRiordan_eq_mul, mul_inv_rev, ← hAinv_eq]
  let p : R⟦X⟧ := 1 + PowerSeries.X * (2 + 2 * PowerSeries.X + PowerSeries.X ^ 2)
  have hp_sub : p.subst (PowerSeries.X * M) = (1 + PowerSeries.X * M) * M := by
    have hp_fac : p = (1 + PowerSeries.X) * q := by dsimp [p, q]; ring
    rw [hp_fac, PowerSeries.subst_mul hsXM, PowerSeries.subst_add hsXM, PowerSeries.subst_one,
      PowerSeries.subst_X hsXM, hq_sub]
  have hpinv_sub : ((1 + PowerSeries.X * M) * M) *
      (PowerSeries.invOfUnit p 1).subst (PowerSeries.X * M) = 1 := by
    have h1 := congrArg (PowerSeries.subst (PowerSeries.X * M))
      (PowerSeries.mul_invOfUnit p 1 (by simp [p]))
    rwa [PowerSeries.subst_mul hsXM, hp_sub, PowerSeries.subst_one] at h1
  have huM : IsUnit M := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [M]
  constructor
  · rw [hinv]
    change (1 + PowerSeries.X * M) *
      (1 * ((ex18BaseRiordan R)⁻¹).g.subst (PowerSeries.X * M)) = _
    rw [ex18BaseRiordan, bellInvRiordan_inv_g, one_mul]
    refine huM.mul_left_cancel ?_
    calc
      M * ((1 + PowerSeries.X * M) * (PowerSeries.invOfUnit p 1).subst (PowerSeries.X * M))
          = ((1 + PowerSeries.X * M) * M) *
              (PowerSeries.invOfUnit p 1).subst (PowerSeries.X * M) := by ring
      _ = 1 := hpinv_sub
      _ = M * (1 - PowerSeries.X - PowerSeries.X ^ 2 * M) := hM_inv.symm
  · rw [hinv]
    change (1 + PowerSeries.X * M) * ((ex18BaseRiordan R)⁻¹).f.subst (PowerSeries.X * M) = _
    rw [ex18BaseRiordan, bellInvRiordan_inv_f, PowerSeries.subst_mul hsXM, PowerSeries.subst_X hsXM]
    calc
      (1 + PowerSeries.X * M) *
          (PowerSeries.X * M * (PowerSeries.invOfUnit p 1).subst (PowerSeries.X * M))
          = PowerSeries.X * (((1 + PowerSeries.X * M) * M) *
              (PowerSeries.invOfUnit p 1).subst (PowerSeries.X * M)) := by ring
      _ = PowerSeries.X * 1 := by rw [hpinv_sub]
      _ = PowerSeries.X := mul_one _

/-- **Motzkin `(A, Z)`-series characterization of `ex18NewRiordan`**:
`ex18NewRiordan R` has `A(X) = 1 + X M(X)` (Motzkin numbers prepended by `1`) and
`Z(X) = 1 + (1 + X) M(X)` (sums of consecutive Motzkin numbers from row `1` onward, with `2` in
row `0`). -/
theorem ex18NewRiordan_production_series (R : Type*) [CommRing R] :
    (ex18NewRiordan R).aSeries = 1 + PowerSeries.X * PowerSeries.motzkinSeries R ∧
    (ex18NewRiordan R).zSeries
        (isNormalized_rightBinomDownshift (isNormalized_bellInvRiordan R _)) =
      1 + (1 + PowerSeries.X) * PowerSeries.motzkinSeries R := by
  obtain ⟨hg_inv, hf_inv⟩ := ex18NewRiordan_inv_motzkin R
  let D := ex18NewRiordan R
  have hD : D.IsNormalized := isNormalized_rightBinomDownshift (isNormalized_bellInvRiordan R _)
  let A₀ : R⟦X⟧ := 1 + PowerSeries.X * PowerSeries.motzkinSeries R
  have hA : D.aSeries = A₀ := by
    have h1 := D.inv_f_mul_aSeries_eq_X
    have h2 : (D⁻¹).f * A₀ = PowerSeries.X := by rw [mul_comm]; exact hf_inv
    have hX := PowerSeries.X_mul_shift_of_constantCoeff_zero (D⁻¹).constantCoeff_f
    have hu : IsUnit (PowerSeries.shift (D⁻¹).f) := by
      have hc := congrArg (PowerSeries.coeff 1) hX
      rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
      rw [PowerSeries.isUnit_iff_constantCoeff, hc]; exact (D⁻¹).isUnit_coeff_one_f
    have h3 : PowerSeries.X * (PowerSeries.shift (D⁻¹).f * D.aSeries) =
        PowerSeries.X * (PowerSeries.shift (D⁻¹).f * A₀) := by
      calc PowerSeries.X * (PowerSeries.shift (D⁻¹).f * D.aSeries)
          = (D⁻¹).f * D.aSeries := by rw [← mul_assoc, hX]
        _ = (D⁻¹).f * A₀ := h1.trans h2.symm
        _ = PowerSeries.X * (PowerSeries.shift (D⁻¹).f * A₀) := by rw [← mul_assoc, hX]
    have h4 := congrArg PowerSeries.shift h3
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_X_mul] at h4
    exact hu.mul_left_cancel h4
  refine ⟨hA, ?_⟩
  have hZ := inv_g_mul_aSeries D hD
  rw [hA, mul_comm (D⁻¹).g A₀, hg_inv] at hZ
  have hZ' : PowerSeries.X * D.zSeries hD =
      PowerSeries.X * (1 + (1 + PowerSeries.X) * PowerSeries.motzkinSeries R) := by
    dsimp [A₀] at hZ; linear_combination hZ
  simpa only [PowerSeries.shift_X_mul] using congrArg PowerSeries.shift hZ'

/-- Exact `7 × 7` production-matrix table of `ex18NewRiordan ℤ`. -/
theorem ex18NewRiordan_production_table :
    (productionMatrix (ex18NewRiordan ℤ).toMatrix
      (ex18NewRiordan ℤ).isLowerTriangular_toMatrix
      (ex18NewRiordan ℤ).isUnit_entry_diag).leadPrincipal 6 =
      !![2, 1, 0, 0, 0, 0, 0;
         2, 1, 1, 0, 0, 0, 0;
         3, 1, 1, 1, 0, 0, 0;
         6, 2, 1, 1, 1, 0, 0;
         13, 4, 2, 1, 1, 1, 0;
         30, 9, 4, 2, 1, 1, 1;
         72, 21, 9, 4, 2, 1, 1] := by
  obtain ⟨hA, hZ⟩ := ex18NewRiordan_production_series ℤ
  have hz : ∀ k, productionMatrix (ex18NewRiordan ℤ).toMatrix
      (ex18NewRiordan ℤ).isLowerTriangular_toMatrix
      (ex18NewRiordan ℤ).isUnit_entry_diag k 0 =
      PowerSeries.coeff k (1 + (1 + PowerSeries.X) * PowerSeries.motzkinSeries ℤ) :=
    fun k ↦ by
      rw [productionMatrix_riordanArray_zero (ex18NewRiordan ℤ)
        (isNormalized_rightBinomDownshift (isNormalized_bellInvRiordan ℤ _))]
      change PowerSeries.coeff k ((ex18NewRiordan ℤ).zSeries _) = _
      rw [hZ]
  ext i j
  fin_cases j
  · fin_cases i <;>
      simp [hz, add_mul, PowerSeries.coeff_succ_X_mul,
        Nat.motzkin_zero, Nat.motzkin_one, Nat.motzkin_two, Nat.motzkin_three,
        Nat.motzkin_four, Nat.motzkin_five, Nat.motzkin_six]
  all_goals
    fin_cases i <;>
      simp [productionMatrix_riordanArray_succ, Combinatorics.RiordanArray.aSeq_def, hA,
        PowerSeries.coeff_succ_X_mul, Nat.motzkin_zero, Nat.motzkin_one, Nat.motzkin_two,
        Nat.motzkin_three, Nat.motzkin_four, Nat.motzkin_five]

/-- **Exact `posSqrt` formulas for `(ex18NewRiordan R)⁻¹`**:
`2 * (1 + X) * ((ex18NewRiordan R)⁻¹).g = 1 - X - 2 * X² + posSqrt (1 - 2 * X - 3 * X²)` and
`2 * (1 + X) * ((ex18NewRiordan R)⁻¹).f = X * (1 + X + posSqrt (1 - 2 * X - 3 * X²))`. -/
theorem ex18NewRiordan_inv_posSqrt (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * (1 + PowerSeries.X) * ((ex18NewRiordan R)⁻¹).g =
      1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 +
        PowerSeries.posSqrt (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2) ∧
    2 * (1 + PowerSeries.X) * ((ex18NewRiordan R)⁻¹).f =
      PowerSeries.X *
        (1 + PowerSeries.X +
          PowerSeries.posSqrt (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2)) := by
  obtain ⟨hg_inv, hf_inv⟩ := ex18NewRiordan_inv_motzkin R
  let M : R⟦X⟧ := PowerSeries.motzkinSeries R
  let S : R⟦X⟧ := PowerSeries.posSqrt (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2)
  have hS_sq : S ^ 2 = 1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2 :=
    PowerSeries.posSqrt_sq (by simp)
  have h2XM : 2 * PowerSeries.X ^ 2 * M = 1 - PowerSeries.X - S := by
    simpa [M, S, PowerSeries.motzkinDiscriminant_def] using
      PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt R
  have hden : 2 * PowerSeries.X * (1 + PowerSeries.X * M) = 1 + PowerSeries.X - S := by
    linear_combination h2XM
  have hconj : (1 + PowerSeries.X + S) * (1 + PowerSeries.X - S) =
      4 * PowerSeries.X * (1 + PowerSeries.X) := by
    calc
      (1 + PowerSeries.X + S) * (1 + PowerSeries.X - S) = (1 + PowerSeries.X) ^ 2 - S ^ 2 := by
        ring
      _ = 4 * PowerSeries.X * (1 + PowerSeries.X) := by rw [hS_sq]; ring
  have hu2 : IsUnit (2 : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]; exact isUnit_of_invertible (2 : R)
  constructor
  · have hX : PowerSeries.X * (2 * (2 * (1 + PowerSeries.X) * ((ex18NewRiordan R)⁻¹).g)) =
        PowerSeries.X * (2 * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + S)) := by
      have hlhs : PowerSeries.X * (2 * (2 * (1 + PowerSeries.X) * ((ex18NewRiordan R)⁻¹).g)) =
          (1 + PowerSeries.X + S) * ((1 + PowerSeries.X * M) * ((ex18NewRiordan R)⁻¹).g) *
            (2 * PowerSeries.X) := by
        calc
          PowerSeries.X * (2 * (2 * (1 + PowerSeries.X) * ((ex18NewRiordan R)⁻¹).g))
              = (4 * PowerSeries.X * (1 + PowerSeries.X)) * ((ex18NewRiordan R)⁻¹).g := by ring
          _ = (1 + PowerSeries.X + S) * (2 * PowerSeries.X * (1 + PowerSeries.X * M)) *
                ((ex18NewRiordan R)⁻¹).g := by rw [← hconj, ← hden]
          _ = (1 + PowerSeries.X + S) * ((1 + PowerSeries.X * M) * ((ex18NewRiordan R)⁻¹).g) *
                (2 * PowerSeries.X) := by ring
      rw [hlhs, hg_inv]
      change (1 + PowerSeries.X + S) * (1 - PowerSeries.X - PowerSeries.X ^ 2 * M) *
          (2 * PowerSeries.X) = _
      calc
        (1 + PowerSeries.X + S) * (1 - PowerSeries.X - PowerSeries.X ^ 2 * M) * (2 * PowerSeries.X)
            = PowerSeries.X * ((1 + PowerSeries.X + S) *
                (2 - 2 * PowerSeries.X - (2 * PowerSeries.X ^ 2 * M))) := by ring
        _ = PowerSeries.X * ((1 + S) ^ 2 - PowerSeries.X ^ 2) := by rw [h2XM]; ring
        _ = PowerSeries.X * (1 + 2 * S + S ^ 2 - PowerSeries.X ^ 2) := by ring
        _ = PowerSeries.X * (2 * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + S)) := by
              rw [hS_sq]; ring
    have hshift := congrArg PowerSeries.shift hX
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_X_mul] at hshift
    exact hu2.mul_left_cancel hshift
  · have hX : PowerSeries.X * (2 * (2 * (1 + PowerSeries.X) * ((ex18NewRiordan R)⁻¹).f)) =
        PowerSeries.X * (2 * (PowerSeries.X * (1 + PowerSeries.X + S))) := by
      calc
        PowerSeries.X * (2 * (2 * (1 + PowerSeries.X) * ((ex18NewRiordan R)⁻¹).f))
            = (4 * PowerSeries.X * (1 + PowerSeries.X)) * ((ex18NewRiordan R)⁻¹).f := by ring
        _ = (1 + PowerSeries.X + S) * (2 * PowerSeries.X * (1 + PowerSeries.X * M)) *
              ((ex18NewRiordan R)⁻¹).f := by rw [← hconj, ← hden]
        _ = (2 * PowerSeries.X) * (1 + PowerSeries.X + S) *
              ((1 + PowerSeries.X * M) * ((ex18NewRiordan R)⁻¹).f) := by ring
        _ = PowerSeries.X * (2 * (PowerSeries.X * (1 + PowerSeries.X + S))) := by
              rw [hf_inv]; ring
    have hshift := congrArg PowerSeries.shift hX
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_X_mul] at hshift
    exact hu2.mul_left_cancel hshift

/-- **Exact cubic algebraic equations satisfied by `(g(X), f(X)) = ex18NewRiordan R`**:
`f = X * (1 + X * g)`, `(1 + X * g) * (1 + X * g + X² * g²) = g`, and
`f³ - X * f² + X * (X - 1) * f + X² = 0`. -/
theorem ex18NewRiordan_cubic_equations (R : Type*) [CommRing R] :
    (ex18NewRiordan R).f = PowerSeries.X * (1 + PowerSeries.X * (ex18NewRiordan R).g) ∧
    (1 + PowerSeries.X * (ex18NewRiordan R).g) *
        (1 + PowerSeries.X * (ex18NewRiordan R).g +
          PowerSeries.X ^ 2 * (ex18NewRiordan R).g ^ 2) =
      (ex18NewRiordan R).g ∧
    (ex18NewRiordan R).f ^ 3 - PowerSeries.X * (ex18NewRiordan R).f ^ 2 +
        PowerSeries.X * (PowerSeries.X - 1) * (ex18NewRiordan R).f + PowerSeries.X ^ 2 = 0 := by
  let D₀ := ex18BaseRiordan R
  have hXg : PowerSeries.X * D₀.g = D₀.f := bellInvRiordan_X_mul_g_eq_f R _
  obtain ⟨hA₀, _⟩ := bellInvRiordan_aSeries_zSeries R (2 + 2 * PowerSeries.X + PowerSeries.X ^ 2)
  have hf₀_eq : D₀.f = PowerSeries.X * (1 + D₀.f) * (1 + D₀.f + D₀.f ^ 2) := by
    have h1 := D₀.f_eq_X_mul_subst_aSeries
    have hs : PowerSeries.HasSubst D₀.f := D₀.hasSubst_f
    change D₀.f = PowerSeries.X * (ex18BaseRiordan R).aSeries.subst D₀.f at h1
    dsimp [ex18BaseRiordan] at h1
    rw [hA₀, ← PowerSeries.coe_substAlgHom hs, map_add, map_one, map_mul,
      PowerSeries.substAlgHom_X hs, map_add, map_add, map_ofNat, map_mul, map_ofNat,
      PowerSeries.substAlgHom_X hs, map_pow, PowerSeries.substAlgHom_X hs] at h1
    linear_combination h1
  have hfg : (ex18NewRiordan R).f =
      PowerSeries.X * (1 + PowerSeries.X * (ex18NewRiordan R).g) := by
    dsimp [ex18NewRiordan]; rw [← hXg]
  have hgcub :
      (1 + PowerSeries.X * (ex18NewRiordan R).g) *
          (1 + PowerSeries.X * (ex18NewRiordan R).g +
            PowerSeries.X ^ 2 * (ex18NewRiordan R).g ^ 2) =
        (ex18NewRiordan R).g := by
    have hX : PowerSeries.X *
        ((1 + PowerSeries.X * D₀.g) * (1 + PowerSeries.X * D₀.g + PowerSeries.X ^ 2 * D₀.g ^ 2)) =
        PowerSeries.X * D₀.g := by
      calc
        PowerSeries.X *
            ((1 + PowerSeries.X * D₀.g) *
              (1 + PowerSeries.X * D₀.g + PowerSeries.X ^ 2 * D₀.g ^ 2))
            = PowerSeries.X * (1 + (PowerSeries.X * D₀.g)) *
                (1 + (PowerSeries.X * D₀.g) + (PowerSeries.X * D₀.g) ^ 2) := by ring
        _ = PowerSeries.X * (1 + D₀.f) * (1 + D₀.f + D₀.f ^ 2) := by rw [hXg]
        _ = PowerSeries.X * D₀.g := hf₀_eq.symm.trans hXg.symm
    simpa only [PowerSeries.shift_X_mul, ex18NewRiordan, rightBinomDownshift_g] using
      congrArg PowerSeries.shift hX
  refine ⟨hfg, hgcub, ?_⟩
  let g := (ex18NewRiordan R).g
  rw [hfg]
  change (PowerSeries.X * (1 + PowerSeries.X * g)) ^ 3 -
      PowerSeries.X * (PowerSeries.X * (1 + PowerSeries.X * g)) ^ 2 +
      PowerSeries.X * (PowerSeries.X - 1) * (PowerSeries.X * (1 + PowerSeries.X * g)) +
      PowerSeries.X ^ 2 = 0
  linear_combination PowerSeries.X ^ 3 * hgcub

/-- Closed-form real trigonometric function realizing `(ex18NewRiordan ℝ).g` on `(0, 1 / 8)`. -/
noncomputable def ex18RealG (x : ℝ) : ℝ :=
  (1 / x) * ((2 / 3) * Real.sqrt ((3 - 2 * x) / x) *
    Real.sin ((1 / 3) * Real.arcsin
      (x * (7 * x + 18) * Real.sqrt ((3 - 2 * x) / x) / (2 * (2 * x - 3) ^ 2))) - 2 / 3)

/-- Unfolding formula for `ex18RealG`. -/
theorem ex18RealG_def (x : ℝ) :
    ex18RealG x =
      (1 / x) * ((2 / 3) * Real.sqrt ((3 - 2 * x) / x) *
        Real.sin ((1 / 3) * Real.arcsin
          (x * (7 * x + 18) * Real.sqrt ((3 - 2 * x) / x) / (2 * (2 * x - 3) ^ 2))) - 2 / 3) :=
  rfl

/-- Closed-form real trigonometric function realizing `(ex18NewRiordan ℝ).f` on `(0, 1 / 8)`. -/
noncomputable def ex18RealF (x : ℝ) : ℝ :=
  (2 / 3) * Real.sqrt (x * (3 - 2 * x)) *
    Real.sin ((1 / 3) * Real.arcsin
      ((7 * x + 18) * Real.sqrt (x * (3 - 2 * x)) / (2 * (2 * x - 3) ^ 2))) + x / 3

/-- Unfolding formula for `ex18RealF`. -/
theorem ex18RealF_def (x : ℝ) :
    ex18RealF x =
      (2 / 3) * Real.sqrt (x * (3 - 2 * x)) *
        Real.sin ((1 / 3) * Real.arcsin
          ((7 * x + 18) * Real.sqrt (x * (3 - 2 * x)) / (2 * (2 * x - 3) ^ 2))) + x / 3 :=
  rfl

/-- **Exact real trigonometric resolvent verification for `ex18NewRiordan`**:
for every `x ∈ (0, 1 / 8)`, the closed-form trigonometric functions `ex18RealG x` and `ex18RealF x`
satisfy `ex18RealF x = x * (1 + x * ex18RealG x)` and solve the exact cubic equations of
`ex18NewRiordan`. -/
theorem ex18Real_satisfies_cubic_equations {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    ex18RealF x = x * (1 + x * ex18RealG x) ∧
    (1 + x * ex18RealG x) * (1 + x * ex18RealG x + x ^ 2 * ex18RealG x ^ 2) = ex18RealG x ∧
    ex18RealF x ^ 3 - x * ex18RealF x ^ 2 + x * (x - 1) * ex18RealF x + x ^ 2 = 0 := by
  obtain ⟨hx0, hx8⟩ := hx
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have h3x : 0 < 3 - 2 * x := by linarith
  have h2x3 : 2 * x - 3 ≠ 0 := by linarith
  have hmul_sqrt : x * Real.sqrt ((3 - 2 * x) / x) = Real.sqrt (x * (3 - 2 * x)) := by
    rw [← Real.sqrt_sq hx0.le, ← Real.sqrt_mul (sq_nonneg x)]
    congr 1
    rw [Real.sqrt_sq hx0.le]
    field_simp
  have harg :
      x * (7 * x + 18) * Real.sqrt ((3 - 2 * x) / x) / (2 * (2 * x - 3) ^ 2) =
        (7 * x + 18) * Real.sqrt (x * (3 - 2 * x)) / (2 * (2 * x - 3) ^ 2) := by
    calc
      x * (7 * x + 18) * Real.sqrt ((3 - 2 * x) / x) / (2 * (2 * x - 3) ^ 2)
          = (7 * x + 18) * (x * Real.sqrt ((3 - 2 * x) / x)) / (2 * (2 * x - 3) ^ 2) := by ring
      _ = (7 * x + 18) * Real.sqrt (x * (3 - 2 * x)) / (2 * (2 * x - 3) ^ 2) := by rw [hmul_sqrt]
  have hfg : ex18RealF x = x * (1 + x * ex18RealG x) := by
    rw [ex18RealF_def, ex18RealG_def, harg]
    have h1 : x * ((1 / x) * ((2 / 3) * Real.sqrt ((3 - 2 * x) / x) *
        Real.sin ((1 / 3) * Real.arcsin
          ((7 * x + 18) * Real.sqrt (x * (3 - 2 * x)) / (2 * (2 * x - 3) ^ 2))) - 2 / 3)) =
        (2 / 3) * Real.sqrt ((3 - 2 * x) / x) *
          Real.sin ((1 / 3) * Real.arcsin
            ((7 * x + 18) * Real.sqrt (x * (3 - 2 * x)) / (2 * (2 * x - 3) ^ 2))) - 2 / 3 := by
      field_simp
    rw [h1, ← hmul_sqrt]; ring
  let s : ℝ := Real.sqrt (x * (3 - 2 * x))
  have hs2 : s ^ 2 = x * (3 - 2 * x) := Real.sq_sqrt (by positivity)
  let u : ℝ := (7 * x + 18) * s / (2 * (2 * x - 3) ^ 2)
  have hu_nonneg : 0 ≤ u := by dsimp [u, s]; positivity
  have hu_le_one : u ≤ 1 := by
    have hden_pos : 0 < 2 * (2 * x - 3) ^ 2 := by positivity
    rw [div_le_one hden_pos]
    have hsq_le : ((7 * x + 18) * s) ^ 2 ≤ (2 * (2 * x - 3) ^ 2) ^ 2 := by
      rw [mul_pow, hs2]
      have hb1 : (7 * x + 18) ^ 2 ≤ 19 ^ 2 := by nlinarith
      have hb2 : x * (3 - 2 * x) ≤ (1 / 8) * 3 := by nlinarith
      have hb3 : (11 / 4 : ℝ) ^ 2 ≤ (2 * x - 3) ^ 2 := by nlinarith
      have hb4 : (11 / 4 : ℝ) ^ 4 ≤ ((2 * x - 3) ^ 2) ^ 2 := by
        have : (11 / 4 : ℝ) ^ 4 = ((11 / 4 : ℝ) ^ 2) ^ 2 := by ring
        rw [this]; nlinarith
      nlinarith
    nlinarith [sq_nonneg ((7 * x + 18) * s - 2 * (2 * x - 3) ^ 2),
      show 0 ≤ (7 * x + 18) * s + 2 * (2 * x - 3) ^ 2 by positivity]
  let θ : ℝ := (1 / 3) * Real.arcsin u
  have hsin3 : Real.sin (3 * θ) = u := by
    rw [show 3 * θ = Real.arcsin u by dsimp [θ]; ring]
    exact Real.sin_arcsin (by linarith) hu_le_one
  have htri : 3 * Real.sin θ - 4 * Real.sin θ ^ 3 = u := by rw [← Real.sin_three_mul, hsin3]
  have hfcub : ex18RealF x ^ 3 - x * ex18RealF x ^ 2 + x * (x - 1) * ex18RealF x + x ^ 2 = 0 := by
    have hf_eq : ex18RealF x = (2 / 3) * s * Real.sin θ + x / 3 := rfl
    rw [hf_eq]
    let y : ℝ := (2 / 3) * s * Real.sin θ
    change (y + x / 3) ^ 3 - x * (y + x / 3) ^ 2 + x * (x - 1) * (y + x / 3) + x ^ 2 = 0
    have hy : y ^ 3 - (x * (3 - 2 * x) / 3) * y + x ^ 2 * (7 * x + 18) / 27 = 0 := by
      have h1 : y ^ 3 - (x * (3 - 2 * x) / 3) * y =
          -(2 / 27) * s ^ 3 * (3 * Real.sin θ - 4 * Real.sin θ ^ 3) := by
        dsimp [y]; rw [← hs2]; ring
      rw [h1, htri]; dsimp [u]
      have hs4 : s ^ 4 = x ^ 2 * (2 * x - 3) ^ 2 := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = x ^ 2 * (2 * x - 3) ^ 2 := by rw [hs2]; ring
      field_simp
      linear_combination -(7 * x + 18) * hs4
    linear_combination hy
  have hgcub :
      (1 + x * ex18RealG x) * (1 + x * ex18RealG x + x ^ 2 * ex18RealG x ^ 2) = ex18RealG x := by
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx_ne
    apply mul_left_cancel₀ hx3
    have hid : x ^ 3 * ((1 + x * ex18RealG x) *
          (1 + x * ex18RealG x + x ^ 2 * ex18RealG x ^ 2) - ex18RealG x) =
        (x * (1 + x * ex18RealG x)) ^ 3 - x * (x * (1 + x * ex18RealG x)) ^ 2 +
          x * (x - 1) * (x * (1 + x * ex18RealG x)) + x ^ 2 := by ring
    have hzero : x ^ 3 * ((1 + x * ex18RealG x) *
        (1 + x * ex18RealG x + x ^ 2 * ex18RealG x ^ 2) - ex18RealG x) = 0 := by
      rw [hid, ← hfg, hfcub]
    linear_combination hzero
  exact ⟨hfg, hgcub, hfcub⟩

/-! ### 5. General `(a, b, c)` `3`-Banded Bell-Inverse Family -/

/-- General `3`-banded Bell-inverse Riordan array
`(1 / (1 + aX + bX² + cX³), X / (1 + aX + bX² + cX³))⁻¹`. -/
noncomputable def cubicBandedInvRiordan (R : Type*) [CommRing R] (a b c : R) :
    Combinatorics.RiordanArray R :=
  bellInvRiordan R
    (PowerSeries.C a + PowerSeries.C b * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2)

/-- Exact `7 × 7` Toeplitz-Hessenberg production-matrix table of `cubicBandedInvRiordan R a b c`. -/
theorem cubicBandedInvRiordan_production_table (R : Type*) [CommRing R] (a b c : R) :
    (productionMatrix (cubicBandedInvRiordan R a b c).toMatrix
      (cubicBandedInvRiordan R a b c).isLowerTriangular_toMatrix
      (cubicBandedInvRiordan R a b c).isUnit_entry_diag).leadPrincipal 6 =
      !![a, 1, 0, 0, 0, 0, 0;
         b, a, 1, 0, 0, 0, 0;
         c, b, a, 1, 0, 0, 0;
         0, c, b, a, 1, 0, 0;
         0, 0, c, b, a, 1, 0;
         0, 0, 0, c, b, a, 1;
         0, 0, 0, 0, c, b, a] := by
  obtain ⟨hA, hZ⟩ := bellInvRiordan_aSeries_zSeries R
    (PowerSeries.C a + PowerSeries.C b * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2)
  have hA' : (cubicBandedInvRiordan R a b c).aSeries =
      1 + PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 +
        PowerSeries.C c * PowerSeries.X ^ 3 := by
    dsimp [cubicBandedInvRiordan]; rw [hA]; ring
  ext i j
  fin_cases j
  · fin_cases i <;>
      simp [cubicBandedInvRiordan,
        productionMatrix_riordanArray_zero _ (isNormalized_bellInvRiordan _ _),
        Combinatorics.RiordanArray.zSeq_def, hZ, PowerSeries.coeff_X_pow]
  all_goals
    fin_cases i <;>
      simp [productionMatrix_riordanArray_succ, Combinatorics.RiordanArray.aSeq_def, hA',
        PowerSeries.coeff_X_pow]

/-- General right-binomial-downshift factorization for `cubicBandedInvRiordan R a b c`:
multiplying by `Bᵀ` and downshifting yields
`cubicBandedInvRiordan R a b c * (1, X(1 + X) / (1 + aX + bX² + cX³))`. -/
theorem cubicBandedInvRiordan_rightBinom_eq_mul (R : Type*) [CommRing R] (a b c : R) :
    let p : R⟦X⟧ :=
      1 + PowerSeries.X *
        (PowerSeries.C a + PowerSeries.C b * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2)
    rightBinomDownshift (cubicBandedInvRiordan R a b c) =
      cubicBandedInvRiordan R a b c *
        { g := 1
          f := PowerSeries.X * (1 + PowerSeries.X) * PowerSeries.invOfUnit p 1
          isUnit_constantCoeff_g := by simp
          constantCoeff_f := by simp
          isUnit_coeff_one_f := by
            rw [mul_assoc, PowerSeries.coeff_succ_X_mul 0,
              PowerSeries.coeff_zero_eq_constantCoeff_apply]
            simp [p] } := by
  intro p
  dsimp [cubicBandedInvRiordan, bellInvRiordan]
  rw [rightBinomDownshift_inv_eq_mul]
  congr 1
  apply riordan_ext
  · rfl
  · rw [oneAddXMulFRiordan_f]; dsimp [p]; ring

end Papers.arxiv_2505_16718

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wisdom Kwame Attipoe, Andreas Kleefeld,
   Emmanuel Asante-Asamani, "A fourth-order exponential time differencing scheme with real and
   distinct poles rational approximation for solving non-linear reaction-diffusion systems",
   arXiv:2507.01245 (v1), https://arxiv.org/abs/2507.01245v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ExpRationalOrder
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Real and Distinct Pole Rational Approximations for ETDRK4RDP (`arXiv:2507.01245`)

Formalization of the scalar Section 3.2 theory (real and distinct pole rational approximation
$R(z)$ to $\mathrm{e}^z$, partial fractions, residue limits, order-4 algebraic characterization,
Nørsett–Wolfbrandt optimality, $A$- and $L$-acceptability) and Table 1 of Attipoe, Kleefeld, and
Asante-Asamani, *A fourth-order exponential time differencing scheme with real and distinct poles
rational approximation for solving non-linear reaction-diffusion systems*
(`ETDRK4RDP_Scheme_Paper.tex`, `arXiv:2507.01245v1`).
Matrix RDP partial-fraction decompositions and Cauchy integral representations are formalized in
`Papers.arxiv_2507_01245.RDPMatrixCauchy`.

## Main declarations

- **Parameter structure and elementary symmetric polynomials**: `RDPParams`,
  `RDPParams.numNegPoly`, `RDPParams.denomNegPoly`, `RDPParams.numPoly`, `RDPParams.denomPoly`,
  `RDPParams.alpha`, `RDPParams.beta`, `RDPParams.gamma`, `RDPParams.rho`,
  `denomNegPoly_eq_expanded`, `denomPoly_eq_expanded`, `natDegree_numPoly_le`,
  `coeff_numPoly_eval`, `coeff_denomPoly_eval`.
- **Scalar rational evaluation, partial fractions, and residue limit**: `pfWeight`,
  `RDPParams.evalScalar`, `RDPParams.evalNegScalar`, `evalNegScalar_eq_evalScalar_neg`,
  `RDPParams.weight`, `weight_eq_pfWeight`, `poly_deg3_eq_sum_partialFraction_num`,
  `evalScalar_eq_sum_partialFraction`, `evalNegScalar_eq_sum_partialFraction`,
  `tendsto_residue_evalScalar`.
- **Fourth-order exponential approximation and Nørsett–Wolfbrandt optimality**:
  `isExpRationalOrder_four_iff`, `not_isExpRationalOrder_five`.
- **$A$-acceptability, $L$-acceptability, and maximum modulus criterion**:
  `RDPParams.ePoly`, `ePoly_eq`, `ePoly_of_isExpRationalOrder_four`, `IsAAcceptable`,
  `IsLAcceptable`, `denomPoly_ne_zero_of_re_nonpos`, `tendsto_evalScalar_cobounded_zero`,
  `evalScalar_differentiableAt_of_re_nonpos`, `isAStableAmplification_evalScalar`,
  `isAAcceptable_evalScalar`, `ePoly_nonneg_of_isAAcceptable`, `isLAcceptable_evalScalar`,
  `isLAcceptable_of_pos_of_ePoly_nonneg`, `tendsto_norm_evalScalar_re_atBot_zero`.
- **Concrete parameter witnesses and Eq. (2.31) counterexample**:
  `vossKhaliqTableParams`, `vossKhaliqTableParams_poles_pos`,
  `vossKhaliqTableParams_poles_injective`, `vossKhaliqTableParams_ePoly_nonneg`,
  `vossKhaliqTableParams_isLAcceptable`, `vossKhaliqTableParams_weights_approx`,
  `vossKhaliqTableParams_order4_approx`, `exactOrder4RDPParams`,
  `exactOrder4RDPParams_poles_pos`, `exactOrder4RDPParams_poles_injective`,
  `exactOrder4RDPParams_order_four`, `exactOrder4RDPParams_not_order_five`,
  `exactOrder4RDPParams_isLAcceptable`, `eq2_31_sign_erratum_counterexample`.

## Source correspondence

- `ETDRK4RDP_Scheme_Paper.tex` (`arXiv:2507.01245v1`):
  - Section 3.2, Eq. `\eqref{eqn2.31}` (sign-corrected): `RDPParams.numPoly`,
    `RDPParams.denomPoly`, `RDPParams.evalScalar`, `isExpRationalOrder_four_iff`,
    `not_isExpRationalOrder_five`.
  - Section 3.2, Eq. `\eqref{eqn2.32}`: `RDPParams.weight`, `evalScalar_eq_sum_partialFraction`,
    `tendsto_residue_evalScalar`.
  - Section 3.2, line 214 ($A$- and $L$-acceptability and maximum modulus theorem):
    `RDPParams.ePoly`, `IsAAcceptable`, `IsLAcceptable`, `isAAcceptable_evalScalar`,
    `ePoly_nonneg_of_isAAcceptable`, `isLAcceptable_of_pos_of_ePoly_nonneg`,
    `tendsto_norm_evalScalar_re_atBot_zero`.
  - Section 3.2, Table 1: `vossKhaliqTableParams`,
    `vossKhaliqTableParams_weights_approx`, `vossKhaliqTableParams_order4_approx`.
  - Section 3.3, line 343: `RDPParams.alpha`, `RDPParams.beta`, `RDPParams.gamma`,
    `RDPParams.rho`, `denomNegPoly_eq_expanded`.

## Formalization Notes

- In Eq. `\eqref{eqn2.31}` (Section 3.2, line 206), the printed formula writes
  `1 + a_1 z + a_2 z^2 + a_3 z^3` in the numerator of `R(z)`, which has opposite odd-power signs
  relative to `R(-kA)` in Eq. `\eqref{eqn2.33}`, Table 1, and Section 3.3. Using
  `1 - a_1 z + a_2 z^2 - a_3 z^3` resolves the sign discrepancy, while literal Eq. (2.31) fails
  order-1 approximation in `eq2_31_sign_erratum_counterexample`.
- In Table 1 (`\label{tab_etd4_para}`, lines 245–248), the entries `a_1, a_2, a_3` appear shifted
  down by one row (`k = 2, 3, 4`) and are 15–16 digit rounded values (`vossKhaliqTableParams`,
  verified to satisfy the order-4 algebraic equations within $10^{-13}$ in
  `vossKhaliqTableParams_order4_approx`); exact rational order-4 parameters are witnessed by
  `exactOrder4RDPParams`.
-/

@[expose] public section

namespace Papers.arxiv_2507_01245

open Polynomial
open scoped Topology

/-! ### RDP Parameter Structure and Elementary Symmetric Polynomials -/

/-- Parameter record for a 4-pole real and distinct pole (RDP) rational approximation to the
exponential function, storing reciprocal poles `b : Fin 4 → ℝ` and coefficients `a1, a2, a3`. -/
@[ext]
structure RDPParams where
  /-- Reciprocal real poles $b_0, b_1, b_2, b_3 \in \mathbb{R}$ (0-indexed for $b_1,\dots,b_4$). -/
  b : Fin 4 → ℝ
  /-- First numerator coefficient $a_1 \in \mathbb{R}$. -/
  a1 : ℝ
  /-- Second numerator coefficient $a_2 \in \mathbb{R}$. -/
  a2 : ℝ
  /-- Third numerator coefficient $a_3 \in \mathbb{R}$. -/
  a3 : ℝ

/-- Numerator polynomial $1 + a_1 X + a_2 X^2 + a_3 X^3$ of $R(-z)$ (Eq. (2.33)). -/
noncomputable def RDPParams.numNegPoly (p : RDPParams) : ℝ[X] :=
  1 + C p.a1 * X + C p.a2 * X ^ 2 + C p.a3 * X ^ 3

lemma RDPParams.numNegPoly_def (p : RDPParams) :
    p.numNegPoly = 1 + C p.a1 * X + C p.a2 * X ^ 2 + C p.a3 * X ^ 3 := rfl

/-- Evaluation of `p.numNegPoly` in $\mathbb{C}$. -/
@[simp, grind =] theorem aeval_numNegPoly (p : RDPParams) (z : ℂ) :
    Polynomial.aeval z p.numNegPoly =
      1 + (p.a1 : ℂ) * z + (p.a2 : ℂ) * z ^ 2 + (p.a3 : ℂ) * z ^ 3 := by
  rw [RDPParams.numNegPoly_def]
  simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]

/-- Denominator polynomial $\prod_{i=0}^3 (1 + b_i X)$ of $R(-z)$ (Eq. (2.33)). -/
noncomputable def RDPParams.denomNegPoly (p : RDPParams) : ℝ[X] :=
  ∏ i : Fin 4, (1 + C (p.b i) * X)

lemma RDPParams.denomNegPoly_def (p : RDPParams) :
    p.denomNegPoly = ∏ i : Fin 4, (1 + C (p.b i) * X) := rfl

/-- Evaluation of `p.denomNegPoly` in $\mathbb{C}$. -/
@[simp, grind =] theorem aeval_denomNegPoly (p : RDPParams) (z : ℂ) :
    Polynomial.aeval z p.denomNegPoly = ∏ i : Fin 4, (1 + (p.b i : ℂ) * z) := by
  rw [RDPParams.denomNegPoly_def]
  simp only [map_prod, map_add, map_one, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]

/-- Numerator polynomial $1 - a_1 X + a_2 X^2 - a_3 X^3$ of $R(z)$ approximating $e^z$. -/
noncomputable def RDPParams.numPoly (p : RDPParams) : ℝ[X] :=
  1 - C p.a1 * X + C p.a2 * X ^ 2 - C p.a3 * X ^ 3

lemma RDPParams.numPoly_def (p : RDPParams) :
    p.numPoly = 1 - C p.a1 * X + C p.a2 * X ^ 2 - C p.a3 * X ^ 3 := rfl

/-- Evaluation of `p.numPoly` in $\mathbb{C}$. -/
@[simp, grind =] theorem aeval_numPoly (p : RDPParams) (z : ℂ) :
    Polynomial.aeval z p.numPoly =
      1 - (p.a1 : ℂ) * z + (p.a2 : ℂ) * z ^ 2 - (p.a3 : ℂ) * z ^ 3 := by
  rw [RDPParams.numPoly_def]
  simp only [map_sub, map_add, map_one, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]

/-- Denominator polynomial $\prod_{i=0}^3 (1 - b_i X)$ of $R(z)$ approximating $e^z$. -/
noncomputable def RDPParams.denomPoly (p : RDPParams) : ℝ[X] :=
  ∏ i : Fin 4, (1 - C (p.b i) * X)

lemma RDPParams.denomPoly_def (p : RDPParams) :
    p.denomPoly = ∏ i : Fin 4, (1 - C (p.b i) * X) := rfl

/-- Evaluation of `p.denomPoly` in $\mathbb{C}$. -/
@[simp, grind =] theorem aeval_denomPoly (p : RDPParams) (z : ℂ) :
    Polynomial.aeval z p.denomPoly = ∏ i : Fin 4, (1 - (p.b i : ℂ) * z) := by
  rw [RDPParams.denomPoly_def]
  simp only [map_prod, map_sub, map_one, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]

/-- First elementary symmetric polynomial $\alpha = b_0 + b_1 + b_2 + b_3$. -/
def RDPParams.alpha (p : RDPParams) : ℝ := p.b 0 + p.b 1 + p.b 2 + p.b 3
lemma RDPParams.alpha_def (p : RDPParams) : p.alpha = p.b 0 + p.b 1 + p.b 2 + p.b 3 := rfl

/-- Second elementary symmetric polynomial
$\beta = b_0 b_1 + b_2 b_3 + (b_0 + b_1)(b_2 + b_3)$. -/
def RDPParams.beta (p : RDPParams) : ℝ :=
  p.b 0 * p.b 1 + p.b 2 * p.b 3 + (p.b 0 + p.b 1) * (p.b 2 + p.b 3)
lemma RDPParams.beta_def (p : RDPParams) :
    p.beta = p.b 0 * p.b 1 + p.b 2 * p.b 3 + (p.b 0 + p.b 1) * (p.b 2 + p.b 3) := rfl

/-- Third elementary symmetric polynomial
$\gamma = (b_0 + b_1) b_2 b_3 + (b_2 + b_3) b_0 b_1$. -/
def RDPParams.gamma (p : RDPParams) : ℝ :=
  (p.b 0 + p.b 1) * p.b 2 * p.b 3 + (p.b 2 + p.b 3) * p.b 0 * p.b 1
lemma RDPParams.gamma_def (p : RDPParams) :
    p.gamma = (p.b 0 + p.b 1) * p.b 2 * p.b 3 + (p.b 2 + p.b 3) * p.b 0 * p.b 1 := rfl

/-- Fourth elementary symmetric polynomial $\rho = b_0 b_1 b_2 b_3$. -/
def RDPParams.rho (p : RDPParams) : ℝ := p.b 0 * p.b 1 * p.b 2 * p.b 3
lemma RDPParams.rho_def (p : RDPParams) : p.rho = p.b 0 * p.b 1 * p.b 2 * p.b 3 := rfl

/-- Expanded elementary-symmetric form of `p.denomNegPoly`. -/
theorem denomNegPoly_eq_expanded (p : RDPParams) :
    p.denomNegPoly =
      1 + C p.alpha * X + C p.beta * X ^ 2 + C p.gamma * X ^ 3 + C p.rho * X ^ 4 := by
  rw [RDPParams.denomNegPoly_def, Fin.prod_univ_four, RDPParams.alpha_def, RDPParams.beta_def,
    RDPParams.gamma_def, RDPParams.rho_def]
  simp only [map_add, map_mul]
  ring

/-- Expanded elementary-symmetric form of `p.denomPoly`. -/
theorem denomPoly_eq_expanded (p : RDPParams) :
    p.denomPoly =
      1 - C p.alpha * X + C p.beta * X ^ 2 - C p.gamma * X ^ 3 + C p.rho * X ^ 4 := by
  rw [RDPParams.denomPoly_def, Fin.prod_univ_four, RDPParams.alpha_def, RDPParams.beta_def,
    RDPParams.gamma_def, RDPParams.rho_def]
  simp only [map_add, map_mul]
  ring

/-- Degree bound `p.numPoly.natDegree ≤ 3`. -/
theorem natDegree_numPoly_le (p : RDPParams) : p.numPoly.natDegree ≤ 3 := by
  rw [RDPParams.numPoly_def]; compute_degree!

/-- Coefficients of `p.numPoly` in degrees `0` through `4`. -/
theorem coeff_numPoly_eval (p : RDPParams) :
    p.numPoly.coeff 0 = 1 ∧ p.numPoly.coeff 1 = -p.a1 ∧
      p.numPoly.coeff 2 = p.a2 ∧ p.numPoly.coeff 3 = -p.a3 ∧ p.numPoly.coeff 4 = 0 := by
  rw [RDPParams.numPoly_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_one, coeff_X, coeff_X_pow]

/-- Coefficients of `p.denomPoly` in degrees `0` through `4`. -/
theorem coeff_denomPoly_eval (p : RDPParams) :
    p.denomPoly.coeff 0 = 1 ∧ p.denomPoly.coeff 1 = -p.alpha ∧
      p.denomPoly.coeff 2 = p.beta ∧ p.denomPoly.coeff 3 = -p.gamma ∧
      p.denomPoly.coeff 4 = p.rho := by
  rw [denomPoly_eq_expanded]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [coeff_one, coeff_X, coeff_X_pow]

/-! ### Scalar Rational Function, Partial Fraction Decomposition, and Residue Limit -/

/-- Partial-fraction weight for a cubic polynomial $c_0 + c_1 X + c_2 X^2 + c_3 X^3$ divided
by $\prod_{j=0}^3 (1 + b_j X)$ at pole $i \in \mathrm{Fin}\;4$. -/
noncomputable def pfWeight (b : Fin 4 → ℝ) (c₀ c₁ c₂ c₃ : ℝ) (i : Fin 4) : ℝ :=
  (c₀ - c₁ / b i + c₂ / b i ^ 2 - c₃ / b i ^ 3) / ∏ j ∈ Finset.univ.erase i, (1 - b j / b i)
lemma pfWeight_def (b : Fin 4 → ℝ) (c₀ c₁ c₂ c₃ : ℝ) (i : Fin 4) :
    pfWeight b c₀ c₁ c₂ c₃ i =
      (c₀ - c₁ / b i + c₂ / b i ^ 2 - c₃ / b i ^ 3) /
        ∏ j ∈ Finset.univ.erase i, (1 - b j / b i) := rfl

/-- Scalar RDP rational approximation $R(z) = N(z) / D(z)$ evaluated in $\mathbb{C}$. -/
noncomputable def RDPParams.evalScalar (p : RDPParams) (z : ℂ) : ℂ :=
  Polynomial.aeval z p.numPoly / Polynomial.aeval z p.denomPoly
lemma RDPParams.evalScalar_def (p : RDPParams) (z : ℂ) :
    p.evalScalar z = Polynomial.aeval z p.numPoly / Polynomial.aeval z p.denomPoly := rfl

/-- Negated-argument scalar RDP rational approximation $R(-z)$ evaluated directly from
`numNegPoly` and `denomNegPoly`. -/
noncomputable def RDPParams.evalNegScalar (p : RDPParams) (z : ℂ) : ℂ :=
  Polynomial.aeval z p.numNegPoly / Polynomial.aeval z p.denomNegPoly
lemma RDPParams.evalNegScalar_def (p : RDPParams) (z : ℂ) :
    p.evalNegScalar z = Polynomial.aeval z p.numNegPoly / Polynomial.aeval z p.denomNegPoly := rfl

/-- Compatibility identity $R_{\mathrm{neg}}(z) = R(-z)$. -/
theorem evalNegScalar_eq_evalScalar_neg (p : RDPParams) (z : ℂ) :
    p.evalNegScalar z = p.evalScalar (-z) := by
  rw [RDPParams.evalNegScalar_def, RDPParams.evalScalar_def, aeval_numNegPoly,
    aeval_denomNegPoly, aeval_numPoly, aeval_denomPoly]
  congr 1
  · ring
  · exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- Partial-fraction weight $w_i$ of the RDP approximation $R$ at index $i \in \mathrm{Fin}\;4$. -/
noncomputable def RDPParams.weight (p : RDPParams) (i : Fin 4) : ℝ :=
  (1 - p.a1 / p.b i + p.a2 / p.b i ^ 2 - p.a3 / p.b i ^ 3) /
    ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i)

lemma RDPParams.weight_def (p : RDPParams) (i : Fin 4) :
    p.weight i =
      (1 - p.a1 / p.b i + p.a2 / p.b i ^ 2 - p.a3 / p.b i ^ 3) /
        ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i) := rfl

/-- `p.weight i` agrees with `pfWeight p.b 1 p.a1 p.a2 p.a3 i`. -/
theorem weight_eq_pfWeight (p : RDPParams) (i : Fin 4) :
    p.weight i = pfWeight p.b 1 p.a1 p.a2 p.a3 i := rfl

/-- General degree-3 polynomial partial fraction numerator identity: any cubic polynomial
$c_0 + c_1 X + c_2 X^2 + c_3 X^3$ equals the Lagrange-type sum
$\sum_{i=0}^3 \mathrm{pfWeight}\;b\;c_0\;c_1\;c_2\;c_3\;i \cdot \prod_{j \ne i} (1 + b_j X)$
whenever the poles $-1 / b_i$ are finite and pairwise distinct. -/
theorem poly_deg3_eq_sum_partialFraction_num {b : Fin 4 → ℝ}
    (hb0 : ∀ i, b i ≠ 0) (hbinj : Function.Injective b) (c₀ c₁ c₂ c₃ : ℝ) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : ℝ[X]) =
      ∑ i : Fin 4, C (pfWeight b c₀ c₁ c₂ c₃ i) *
        ∏ j ∈ Finset.univ.erase i, (1 + C (b j) * X) := by
  set L : ℝ[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3
  set R : ℝ[X] := ∑ i : Fin 4, C (pfWeight b c₀ c₁ c₂ c₃ i) *
    ∏ j ∈ Finset.univ.erase i, (1 + C (b j) * X)
  let node : Fin 4 → ℝ := fun i ↦ -(b i)⁻¹
  have hnode_inj : Function.Injective node := fun i j hij ↦
    hbinj (inv_inj.mp (neg_inj.mp hij))
  let s : Finset ℝ := Finset.univ.image node
  have hs_card : (s.card : WithBot ℕ) = (4 : ℕ) := by
    rw [Finset.card_image_of_injective _ hnode_inj, Finset.card_fin]
  have hL_deg : L.degree < s.card := by
    rw [hs_card]
    have hnat : L.natDegree ≤ 3 := by dsimp [L]; compute_degree!
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hnat (by decide)))
  have hR_deg : R.degree < s.card := by
    rw [hs_card]
    refine (degree_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 4)]
    intro i _
    have hterm_nat : (C (pfWeight b c₀ c₁ c₂ c₃ i) *
        ∏ j ∈ Finset.univ.erase i, (1 + C (b j) * X)).natDegree ≤ 3 := by
      have hcard : (Finset.univ.erase i).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have hlin_deg : ∀ j : Fin 4, (1 + C (b j) * X).natDegree ≤ 1 := fun j ↦ by compute_degree!
      have hsum_deg : ∑ j ∈ Finset.univ.erase i, (1 + C (b j) * X).natDegree ≤ 3 :=
        (Finset.sum_le_sum (f := fun j ↦ (1 + C (b j) * X).natDegree) (g := fun _ ↦ 1)
          fun j _ ↦ hlin_deg j).trans_eq (by simp [hcard])
      exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans hsum_deg)
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hterm_nat (by decide)))
  refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq s hL_deg hR_deg fun x hx ↦ ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  have hL_eval : L.eval (node k) = c₀ - c₁ / b k + c₂ / b k ^ 2 - c₃ / b k ^ 3 := by
    simp only [L, node, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    field_simp [hb0 k]; ring
  have hden_ne : (∏ j ∈ Finset.univ.erase k, (1 - b j / b k)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj heq
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    exact hjk (hbinj ((div_eq_one_iff_eq (hb0 k)).mp (by linarith)))
  have hR_eval : R.eval (node k) = c₀ - c₁ / b k + c₂ / b k ^ 2 - c₃ / b k ^ 3 := by
    simp only [R, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_X]
    rw [Finset.sum_eq_single k]
    · have hprod : (∏ j ∈ Finset.univ.erase k, (1 + b j * node k)) =
          ∏ j ∈ Finset.univ.erase k, (1 - b j / b k) :=
        Finset.prod_congr rfl fun j _ ↦ by dsimp [node]; ring
      rw [hprod, pfWeight_def, div_mul_cancel₀ _ hden_ne]
    · intro i _ hik
      have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have hk_zero : 1 + b k * node k = 0 := by
        dsimp [node]; rw [mul_neg, mul_inv_cancel₀ (hb0 k), add_neg_cancel]
      rw [Finset.prod_eq_zero hk_mem hk_zero, mul_zero]
    · intro hk_abs
      exact (hk_abs (Finset.mem_univ k)).elim
  rw [hL_eval, hR_eval]

private lemma numPoly_eq_sum_partialFraction_num (p : RDPParams)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) :
    p.numPoly =
      ∑ i : Fin 4, C (p.weight i) * ∏ j ∈ Finset.univ.erase i, (1 - C (p.b j) * X) := by
  have hcomp := congrArg (fun P : ℝ[X] ↦ P.comp (-X))
    (poly_deg3_eq_sum_partialFraction_num hb0 hbinj 1 p.a1 p.a2 p.a3)
  have hL : (C 1 + C p.a1 * X + C p.a2 * X ^ 2 + C p.a3 * X ^ 3 : ℝ[X]).comp (-X) =
      p.numPoly := by
    rw [RDPParams.numPoly_def]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, one_comp, map_one]
    ring
  have hR : (∑ i : Fin 4, C (pfWeight p.b 1 p.a1 p.a2 p.a3 i) *
      ∏ j ∈ Finset.univ.erase i, (1 + C (p.b j) * X)).comp (-X) =
      ∑ i : Fin 4, C (p.weight i) * ∏ j ∈ Finset.univ.erase i, (1 - C (p.b j) * X) := by
    simp only [sum_comp, mul_comp, prod_comp, add_comp, one_comp, C_comp, X_comp,
      ← weight_eq_pfWeight]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg _ (Finset.prod_congr rfl fun j _ ↦ by ring)
  rw [hL, hR] at hcomp
  exact hcomp

/-- Partial fraction decomposition of `p.evalScalar z` (Eq. (2.32)) away from the poles. -/
theorem evalScalar_eq_sum_partialFraction (p : RDPParams) {z : ℂ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hz : ∀ i, 1 - (p.b i : ℂ) * z ≠ 0) :
    p.evalScalar z = ∑ i : Fin 4, (p.weight i : ℂ) / (1 - (p.b i : ℂ) * z) := by
  rw [RDPParams.evalScalar_def]
  have hnum := congrArg (Polynomial.aeval z) (numPoly_eq_sum_partialFraction_num p hb0 hbinj)
  simp only [map_sum, map_mul, map_prod, map_sub, map_one, aeval_C, aeval_X,
    Complex.coe_algebraMap] at hnum
  rw [hnum, aeval_denomPoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : (∏ j : Fin 4, (1 - (p.b j : ℂ) * z)) =
      (1 - (p.b i : ℂ) * z) * ∏ j ∈ Finset.univ.erase i, (1 - (p.b j : ℂ) * z) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - (p.b j : ℂ) * z) (Finset.mem_univ i)).symm
  have hrest_ne : (∏ j ∈ Finset.univ.erase i, (1 - (p.b j : ℂ) * z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j
  rw [hden, mul_div_mul_right _ _ hrest_ne]

/-- Partial fraction decomposition of `p.evalNegScalar z` away from the poles. -/
theorem evalNegScalar_eq_sum_partialFraction (p : RDPParams) {z : ℂ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hz : ∀ i, 1 + (p.b i : ℂ) * z ≠ 0) :
    p.evalNegScalar z = ∑ i : Fin 4, (p.weight i : ℂ) / (1 + (p.b i : ℂ) * z) := by
  rw [evalNegScalar_eq_evalScalar_neg]
  have hz' : ∀ i, 1 - (p.b i : ℂ) * (-z) ≠ 0 := fun i ↦ by
    simpa [sub_eq_add_neg, mul_neg] using hz i
  rw [evalScalar_eq_sum_partialFraction p hb0 hbinj hz']
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Residue limit characterization of `p.weight i` (Eq. (2.32)):
$\lim_{z \to b_i^{-1}} (1 - b_i z) R(z) = w_i$. -/
theorem tendsto_residue_evalScalar (p : RDPParams) (i : Fin 4)
    (hb0 : ∀ j, p.b j ≠ 0) (hbinj : Function.Injective p.b) :
    Filter.Tendsto (fun z : ℂ ↦ (1 - (p.b i : ℂ) * z) * p.evalScalar z)
      (𝓝[≠] ((p.b i : ℂ)⁻¹)) (𝓝 (p.weight i : ℂ)) := by
  let z₀ : ℂ := (p.b i : ℂ)⁻¹
  let g : ℂ → ℂ := fun z ↦
    Polynomial.aeval z p.numPoly / ∏ j ∈ Finset.univ.erase i, (1 - (p.b j : ℂ) * z)
  have hbi_c : (p.b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 i)
  have hden_ne : (∏ j ∈ Finset.univ.erase i, (1 - (p.b j : ℂ) * z₀)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    apply hji (hbinj (Complex.ofReal_injective _))
    have hc : (p.b j : ℂ) * z₀ = 1 := by linear_combination -h0
    calc
      (p.b j : ℂ) = (p.b j : ℂ) * z₀ * (p.b i : ℂ) := by dsimp [z₀]; field_simp [hbi_c]
      _ = 1 * (p.b i : ℂ) := by rw [hc]
      _ = (p.b i : ℂ) := one_mul _
  have hg_cont : ContinuousAt g z₀ := by
    have hnum_cont : Continuous (fun z : ℂ ↦ Polynomial.aeval z p.numPoly) := by
      simpa [aeval_def, eval_map] using (p.numPoly.map (algebraMap ℝ ℂ)).continuous
    have hden_cont : Continuous
        (fun z : ℂ ↦ ∏ j ∈ Finset.univ.erase i, (1 - (p.b j : ℂ) * z)) := by fun_prop
    exact hnum_cont.continuousAt.div hden_cont.continuousAt hden_ne
  have hg_val : g z₀ = (p.weight i : ℂ) := by
    dsimp [g, z₀]
    rw [aeval_numPoly, RDPParams.weight_def]
    push_cast
    congr 1
    field_simp [hbi_c]
  have hev : (fun z : ℂ ↦ (1 - (p.b i : ℂ) * z) * p.evalScalar z) =ᶠ[𝓝[≠] z₀] g := by
    filter_upwards [self_mem_nhdsWithin] with z hzne
    have hfac_ne : 1 - (p.b i : ℂ) * z ≠ 0 := fun h0 ↦ hzne <| by
      dsimp [z₀]
      calc
        z = (p.b i : ℂ)⁻¹ * ((p.b i : ℂ) * z) := by field_simp [hbi_c]
        _ = (p.b i : ℂ)⁻¹ * 1 := by congr 1; linear_combination -h0
        _ = (p.b i : ℂ)⁻¹ := mul_one _
    rw [RDPParams.evalScalar_def, aeval_denomPoly,
      (Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - (p.b j : ℂ) * z) (Finset.mem_univ i)).symm]
    dsimp [g]
    field_simp [hfac_ne]
  exact (hg_val ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-! ### Order-4 Exponential Approximation and Nørsett–Wolfbrandt Optimality -/

/-- Exact algebraic characterization of order-4 exponential approximation for `(p.numPoly,
p.denomPoly)`. -/
theorem isExpRationalOrder_four_iff (p : RDPParams) :
    Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4 ↔
      p.a1 = p.alpha - 1 ∧
        p.a2 = p.beta - p.alpha + 1 / 2 ∧
        p.a3 = p.gamma - p.beta + p.alpha / 2 - 1 / 6 ∧
        p.rho - p.gamma + p.beta / 2 - p.alpha / 6 + 1 / 24 = 0 := by
  rw [Polynomial.isExpRationalOrder_iff_sum_coeff]
  obtain ⟨hnc0, hnc1, hnc2, hnc3, hnc4⟩ := coeff_numPoly_eval p
  obtain ⟨hdc0, hdc1, hdc2, hdc3, hdc4⟩ := coeff_denomPoly_eval p
  have hd_zero : p.denomPoly.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, hdc0]; exact one_ne_zero
  simp only [hd_zero, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    simp only [Finset.sum_range_succ] at h1 h2 h3 h4
    norm_num [hdc0, hdc1, hdc2, hdc3, hdc4, hnc1, hnc2, hnc3, hnc4] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨ha1, ha2, ha3, ha4⟩ n hn
    interval_cases n <;> simp only [Finset.sum_range_succ]
    · norm_num [hdc0, hnc0]
    · norm_num [hdc0, hdc1, hnc1]; linarith
    · norm_num [hdc0, hdc1, hdc2, hnc2]; linarith
    · norm_num [hdc0, hdc1, hdc2, hdc3, hnc3]; linarith
    · norm_num [hdc0, hdc1, hdc2, hdc3, hdc4, hnc4]; linarith

private lemma denomPoly_splits (p : RDPParams) : p.denomPoly.Splits := by
  rw [RDPParams.denomPoly_def]
  refine Splits.prod fun i _ ↦ ?_
  by_cases hbi : p.b i = 0
  · simp [hbi, Splits.one]
  · have hlin : 1 - C (p.b i) * X = C (-p.b i) * (X - C (p.b i)⁻¹) := by
      simp only [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hbi, map_neg, map_one]; ring
    rw [hlin]
    exact (Splits.X_sub_C _).C_mul _

/-- **Nørsett–Wolfbrandt Optimality**: no 4-pole real rational approximation of numerator degree
$\le 3$ can achieve exponential order $5$. -/
theorem not_isExpRationalOrder_five (p : RDPParams) :
    ¬ Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 5 := fun h5 ↦ by
  have hle := h5.le_natDegree_add_one_of_splits (denomPoly_splits p)
  have hdeg := natDegree_numPoly_le p
  omega

/-! ### A-Acceptability, L-Acceptability, and Maximum Modulus Criterion -/

/-- Boundary stability polynomial $E(y) := |D(i y)|^2 - |N(i y)|^2$ along the imaginary axis. -/
noncomputable def RDPParams.ePoly (p : RDPParams) (y : ℝ) : ℝ :=
  ‖Polynomial.aeval (y * Complex.I) p.denomPoly‖ ^ 2 -
    ‖Polynomial.aeval (y * Complex.I) p.numPoly‖ ^ 2

lemma RDPParams.ePoly_def (p : RDPParams) (y : ℝ) :
    p.ePoly y =
      ‖Polynomial.aeval (y * Complex.I) p.denomPoly‖ ^ 2 -
        ‖Polynomial.aeval (y * Complex.I) p.numPoly‖ ^ 2 := rfl

/-- Explicit even degree-8 polynomial expansion of `p.ePoly y`. -/
theorem ePoly_eq (p : RDPParams) (y : ℝ) :
    p.ePoly y =
      ((p.alpha ^ 2 - 2 * p.beta) - (p.a1 ^ 2 - 2 * p.a2)) * y ^ 2 +
        ((p.beta ^ 2 - 2 * p.alpha * p.gamma + 2 * p.rho) -
          (p.a2 ^ 2 - 2 * p.a1 * p.a3)) * y ^ 4 +
        (p.gamma ^ 2 - 2 * p.beta * p.rho - p.a3 ^ 2) * y ^ 6 +
        p.rho ^ 2 * y ^ 8 := by
  rw [RDPParams.ePoly_def]
  have hI2 : ((y : ℂ) * Complex.I) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hI3 : ((y : ℂ) * Complex.I) ^ 3 = -((y ^ 3 : ℝ) : ℂ) * Complex.I := by
    rw [mul_pow, pow_succ Complex.I 2, Complex.I_sq]; push_cast; ring
  have hI4 : ((y : ℂ) * Complex.I) ^ 4 = ((y ^ 4 : ℝ) : ℂ) := by
    rw [mul_pow, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; push_cast; ring
  have hD : Polynomial.aeval ((y : ℂ) * Complex.I) p.denomPoly =
      ((1 - p.beta * y ^ 2 + p.rho * y ^ 4 : ℝ) : ℂ) +
        ((p.gamma * y ^ 3 - p.alpha * y : ℝ) : ℂ) * Complex.I := by
    have hpol := congrArg (Polynomial.aeval ((y : ℂ) * Complex.I)) (denomPoly_eq_expanded p)
    simp only [map_add, map_sub, map_one, map_mul, map_pow, aeval_C, aeval_X,
      Complex.coe_algebraMap] at hpol
    rw [hpol, hI2, hI3, hI4]
    push_cast; ring
  have hN : Polynomial.aeval ((y : ℂ) * Complex.I) p.numPoly =
      ((1 - p.a2 * y ^ 2 : ℝ) : ℂ) +
        ((p.a3 * y ^ 3 - p.a1 * y : ℝ) : ℂ) * Complex.I := by
    rw [aeval_numPoly, hI2, hI3]
    push_cast; ring
  have hnorm : ∀ u v : ℝ, ‖((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]; ring
  rw [hD, hN, hnorm, hnorm]
  ring

/-- Simplified $O(y^6)$ formula for `p.ePoly y` when `(p.numPoly, p.denomPoly)` has order $4$. -/
theorem ePoly_of_isExpRationalOrder_four {p : RDPParams}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4) (y : ℝ) :
    p.ePoly y =
      (p.gamma ^ 2 - 2 * p.beta * p.rho - p.a3 ^ 2) * y ^ 6 + p.rho ^ 2 * y ^ 8 := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := (isExpRationalOrder_four_iff p).mp hord
  rw [ePoly_eq, ha1, ha2, ha3]
  have h2 : (p.alpha ^ 2 - 2 * p.beta) -
      ((p.alpha - 1) ^ 2 - 2 * (p.beta - p.alpha + 1 / 2)) = 0 := by ring
  have h4 : (p.beta ^ 2 - 2 * p.alpha * p.gamma + 2 * p.rho) -
      ((p.beta - p.alpha + 1 / 2) ^ 2 -
        2 * (p.alpha - 1) * (p.gamma - p.beta + p.alpha / 2 - 1 / 6)) = 0 := by
    linear_combination 2 * ha4
  rw [h2, h4]; ring

/-- A complex rational amplification function `R : ℂ → ℂ` is $A$-acceptable if
`‖R z‖ < 1` throughout the open left half-plane `z.re < 0`. -/
def IsAAcceptable (R : ℂ → ℂ) : Prop := ∀ z : ℂ, z.re < 0 → ‖R z‖ < 1
lemma isAAcceptable_def (R : ℂ → ℂ) : IsAAcceptable R = ∀ z : ℂ, z.re < 0 → ‖R z‖ < 1 := rfl
/-- Characterization of `IsAAcceptable`. -/
@[simp, grind =] theorem isAAcceptable_iff {R : ℂ → ℂ} :
    IsAAcceptable R ↔ ∀ z : ℂ, z.re < 0 → ‖R z‖ < 1 := Iff.rfl

/-- A complex rational amplification function `R : ℂ → ℂ` is $L$-acceptable if it is
$A$-acceptable and `‖R x‖ → 0` as `x → -∞` along the negative real axis. -/
def IsLAcceptable (R : ℂ → ℂ) : Prop :=
  IsAAcceptable R ∧ Filter.Tendsto (fun x : ℝ ↦ ‖R (x : ℂ)‖) Filter.atBot (𝓝 0)
lemma isLAcceptable_def (R : ℂ → ℂ) :
    IsLAcceptable R =
      (IsAAcceptable R ∧ Filter.Tendsto (fun x : ℝ ↦ ‖R (x : ℂ)‖) Filter.atBot (𝓝 0)) := rfl
/-- Characterization of `IsLAcceptable`. -/
@[simp, grind =] theorem isLAcceptable_iff {R : ℂ → ℂ} :
    IsLAcceptable R ↔
      IsAAcceptable R ∧ Filter.Tendsto (fun x : ℝ ↦ ‖R (x : ℂ)‖) Filter.atBot (𝓝 0) := Iff.rfl

/-- When all reciprocal poles `p.b i` are positive, `p.denomPoly` has no zeros in the closed
left half-plane `z.re ≤ 0`. -/
theorem denomPoly_ne_zero_of_re_nonpos {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    {z : ℂ} (hz : z.re ≤ 0) : Polynomial.aeval z p.denomPoly ≠ 0 := by
  rw [aeval_denomPoly, Finset.prod_ne_zero_iff]
  intro i _ h0
  have hre : 0 < (1 - (p.b i : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [hb i]
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- When all reciprocal poles `p.b i` are positive, `p.evalScalar z` vanishes at $\infty$. -/
theorem tendsto_evalScalar_cobounded_zero {p : RDPParams} (hb : ∀ i, 0 < p.b i) :
    Filter.Tendsto p.evalScalar (Bornology.cobounded ℂ) (𝓝 0) := by
  have hnum_ne : p.numPoly ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun P : ℝ[X] ↦ P.coeff 0) h0
    rw [(coeff_numPoly_eval p).1, coeff_zero] at h0'; exact one_ne_zero h0'
  have hden_ne : p.denomPoly ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun P : ℝ[X] ↦ P.coeff 0) h0
    rw [(coeff_denomPoly_eval p).1, coeff_zero] at h0'; exact one_ne_zero h0'
  have hden_deg : p.denomPoly.natDegree = 4 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (by rw [denomPoly_eq_expanded]; compute_degree!) ?_
    rw [(coeff_denomPoly_eval p).2.2.2.2, RDPParams.rho_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hb 0).ne' (hb 1).ne') (hb 2).ne') (hb 3).ne'
  exact (Polynomial.tendsto_aeval_div_cobounded_zero_iff hnum_ne hden_ne).mpr
    (hden_deg ▸ Nat.lt_of_le_of_lt (natDegree_numPoly_le p) (by decide))

/-- Complex differentiability of `p.evalScalar` on the closed left half-plane `w.re ≤ 0` when all
reciprocal poles `p.b i` are positive. -/
theorem evalScalar_differentiableAt_of_re_nonpos {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    {w : ℂ} (hw : w.re ≤ 0) : DifferentiableAt ℂ p.evalScalar w := by
  change DifferentiableAt ℂ
    (fun z : ℂ ↦ Polynomial.aeval z p.numPoly / Polynomial.aeval z p.denomPoly) w
  have haev : ∀ P : ℝ[X], DifferentiableAt ℂ (fun z : ℂ ↦ Polynomial.aeval z P) w := fun P ↦ by
    simpa [aeval_def, eval_map] using (P.map (algebraMap ℝ ℂ)).differentiable.differentiableAt
  exact (haev p.numPoly).div (haev p.denomPoly) (denomPoly_ne_zero_of_re_nonpos hb hw)

private lemma norm_evalScalar_le_one_on_imag {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    (he : ∀ y : ℝ, 0 ≤ p.ePoly y) {w : ℂ} (hw : w.re = 0) :
    ‖p.evalScalar w‖ ≤ 1 := by
  have hw_eq : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hw]
  have hden_ne : Polynomial.aeval w p.denomPoly ≠ 0 :=
    denomPoly_ne_zero_of_re_nonpos hb hw.le
  have hden_pos : 0 < ‖Polynomial.aeval w p.denomPoly‖ := norm_pos_iff.mpr hden_ne
  have hew := he w.im
  rw [RDPParams.ePoly_def, ← hw_eq] at hew
  have hsq : ‖Polynomial.aeval w p.numPoly‖ ^ 2 ≤ ‖Polynomial.aeval w p.denomPoly‖ ^ 2 := by
    linarith
  have hle : ‖Polynomial.aeval w p.numPoly‖ ≤ ‖Polynomial.aeval w p.denomPoly‖ := by
    nlinarith [norm_nonneg (Polynomial.aeval w p.numPoly)]
  rw [RDPParams.evalScalar_def, norm_div]
  exact (div_le_one hden_pos).mpr hle

/-- **Maximum Modulus $A$-Stability Criterion**: if all `p.b i > 0` and `0 ≤ p.ePoly y` for
all `y : ℝ`, then `p.evalScalar` is $A$-stable (`Dahlquist.IsAStableAmplification`). -/
theorem isAStableAmplification_evalScalar {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    (he : ∀ y : ℝ, 0 ≤ p.ePoly y) : Dahlquist.IsAStableAmplification p.evalScalar := by
  rw [Dahlquist.isAStableAmplification_iff]
  intro z hz
  by_cases hz0 : z.re = 0
  · exact norm_evalScalar_le_one_on_imag hb he hz0
  have hz_lt : z.re < 0 := lt_of_le_of_ne hz hz0
  have hev_ball : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, p.evalScalar w ∈ Metric.ball 0 1 :=
    (tendsto_evalScalar_cobounded_zero hb).eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev_ball
  set M : ℝ := max R (‖z‖ + 1)
  have hRM : R ≤ M := le_max_left _ _
  have hzM : ‖z‖ < M := lt_of_lt_of_le (lt_add_one ‖z‖) (le_max_right _ _)
  let U : Set ℂ := {w : ℂ | w.re < 0 ∧ ‖w‖ < M}
  have hU_bdd : Bornology.IsBounded U := (Metric.isBounded_ball (x := (0 : ℂ)) (r := M)).subset
    fun _ hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using hw.2
  have hU_open : IsOpen U :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_norm continuous_const)
  have hcl_sub : closure U ⊆ {w : ℂ | w.re ≤ 0 ∧ ‖w‖ ≤ M} :=
    closure_minimal (fun _ hw ↦ ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le continuous_norm continuous_const))
  have hdiff : DiffContOnCl ℂ p.evalScalar U :=
    ⟨fun w hw ↦ (evalScalar_differentiableAt_of_re_nonpos hb hw.1.le).differentiableWithinAt,
      fun w hw ↦ (evalScalar_differentiableAt_of_re_nonpos hb
        (hcl_sub hw).1).continuousAt.continuousWithinAt⟩
  have hfront : ∀ w ∈ frontier U, ‖p.evalScalar w‖ ≤ 1 := fun w hw ↦ by
    have hw_not_int : w ∉ interior U := hw.2
    rw [hU_open.interior_eq] at hw_not_int
    have hw_le := hcl_sub (frontier_subset_closure hw)
    by_cases hre0 : w.re = 0
    · exact norm_evalScalar_le_one_on_imag hb he hre0
    · have hw_norm_eq : ‖w‖ = M := by
        have hnot_lt : ¬ ‖w‖ < M := fun hlt ↦ hw_not_int ⟨lt_of_le_of_ne hw_le.1 hre0, hlt⟩
        linarith [hw_le.2]
      have hball : p.evalScalar w ∈ Metric.ball 0 1 := hR (hRM.trans_eq hw_norm_eq.symm)
      rw [Metric.mem_ball, dist_zero_right] at hball
      exact hball.le
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff hfront
    (subset_closure ⟨hz_lt, hzM⟩)

/-- **Strict $A$-Acceptability**: if all `p.b i > 0` and `0 ≤ p.ePoly y` for all `y : ℝ`,
then `‖p.evalScalar z‖ < 1` for all `z.re < 0`. -/
theorem isAAcceptable_evalScalar {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    (he : ∀ y : ℝ, 0 ≤ p.ePoly y) : IsAAcceptable p.evalScalar := by
  rw [isAAcceptable_iff]
  intro z hz
  have hA := Dahlquist.isAStableAmplification_iff.mp (isAStableAmplification_evalScalar hb he)
  refine lt_of_le_of_ne (hA z hz.le) fun hnorm_eq ↦ ?_
  let U : Set ℂ := {w : ℂ | w.re < 0}
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb_nn hab ↦ by
    have hx' : x.re < 0 := hx
    have hy' : y.re < 0 := hy
    change (a • x + b • y).re < 0
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · linarith [mul_neg_of_pos_of_neg ha_pos hx', mul_nonpos_of_nonneg_of_nonpos hb_nn hy'.le]
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hdiff : DifferentiableOn ℂ p.evalScalar U :=
    fun w hw ↦ (evalScalar_differentiableAt_of_re_nonpos hb hw.le).differentiableWithinAt
  have hmax : IsMaxOn (norm ∘ p.evalScalar) U z := fun w hw ↦ by
    change ‖p.evalScalar w‖ ≤ ‖p.evalScalar z‖
    rw [hnorm_eq]; exact hA w hw.le
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    hU_conv.isPreconnected hU_open hdiff hz hmax
  have hev_ball : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, p.evalScalar w ∈ Metric.ball 0 1 :=
    (tendsto_evalScalar_cobounded_zero hb).eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev_ball
  let t : ℝ := -(max R 1)
  have ht_neg : t < 0 := by dsimp [t]; linarith [le_max_right R 1]
  have ht_mem : (t : ℂ) ∈ U := by change ((t : ℂ)).re < 0; simpa using ht_neg
  have ht_norm : R ≤ ‖(t : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht_neg]
    dsimp [t]; linarith [le_max_left R 1]
  have hball := hR ht_norm
  rw [Metric.mem_ball, dist_zero_right, hconst ht_mem] at hball
  simp only [Function.const_apply, hnorm_eq] at hball
  exact lt_irrefl 1 hball

/-- **Boundary Converse of $A$-Acceptability**: if all `p.b i > 0` and `p.evalScalar` is
$A$-acceptable (`‖p.evalScalar z‖ < 1` for `z.re < 0`), then `0 ≤ p.ePoly y` for all `y : ℝ`. -/
theorem ePoly_nonneg_of_isAAcceptable {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    (hA : IsAAcceptable p.evalScalar) (y : ℝ) : 0 ≤ p.ePoly y := by
  let w : ℂ := (y : ℂ) * Complex.I
  have hw_re : w.re ≤ 0 := by simp [w]
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖p.evalScalar z‖) w :=
    continuous_norm.continuousAt.comp
      (evalScalar_differentiableAt_of_re_nonpos hb hw_re).continuousAt
  let seq : ℕ → ℂ := fun n ↦ Complex.ofReal (-(((n : ℝ) + 1)⁻¹ : ℝ)) + w
  have hseq_re : ∀ n : ℕ, (seq n).re < 0 := fun n ↦ by
    simp only [seq, w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Left.neg_neg_iff]
    positivity
  have hseq_le : ∀ n : ℕ, ‖p.evalScalar (seq n)‖ ≤ 1 :=
    fun n ↦ (hA (seq n) (hseq_re n)).le
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹ : ℝ)) Filter.atTop (𝓝 0) := by
    simpa only [one_div, neg_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have htend_seq : Filter.Tendsto seq Filter.atTop (𝓝 w) := by
    simpa only [seq, Function.comp_def, Complex.ofReal_zero, zero_add] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp htend_real).add_const w
  have hnorm_le : ‖p.evalScalar w‖ ≤ 1 :=
    le_of_tendsto (hcont.tendsto.comp htend_seq) (Filter.Eventually.of_forall hseq_le)
  have hden_ne : Polynomial.aeval w p.denomPoly ≠ 0 :=
    denomPoly_ne_zero_of_re_nonpos hb hw_re
  have hden_pos : 0 < ‖Polynomial.aeval w p.denomPoly‖ := norm_pos_iff.mpr hden_ne
  rw [RDPParams.evalScalar_def, norm_div] at hnorm_le
  have hnum_le : ‖Polynomial.aeval w p.numPoly‖ ≤ ‖Polynomial.aeval w p.denomPoly‖ :=
    (div_le_one hden_pos).mp hnorm_le
  have hsq : ‖Polynomial.aeval w p.numPoly‖ ^ 2 ≤ ‖Polynomial.aeval w p.denomPoly‖ ^ 2 := by
    nlinarith [norm_nonneg (Polynomial.aeval w p.numPoly)]
  rw [RDPParams.ePoly_def]
  linarith

/-- **$L$-Acceptability**: if all `p.b i > 0` and `0 ≤ p.ePoly y` for all `y : ℝ`, then
`p.evalScalar` is $L$-acceptable. -/
theorem isLAcceptable_evalScalar {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    (he : ∀ y : ℝ, 0 ≤ p.ePoly y) : IsLAcceptable p.evalScalar := by
  refine ⟨isAAcceptable_evalScalar hb he, ?_⟩
  have htend_cob : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) Filter.atBot (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm_eq : (fun x : ℝ ↦ ‖(x : ℂ)‖) = fun x : ℝ ↦ |-x| := by
      ext x; rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    rw [hnorm_eq]
    exact Filter.tendsto_abs_atTop_atTop.comp Filter.tendsto_neg_atBot_atTop
  have htend_c : Filter.Tendsto (fun x : ℝ ↦ p.evalScalar (x : ℂ)) Filter.atBot (𝓝 0) :=
    (tendsto_evalScalar_cobounded_zero hb).comp htend_cob
  simpa only [Function.comp_def, norm_zero] using
    (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.comp htend_c

/-- Summary acceptability theorem (Section 3.2, line 214): positivity of the reciprocal poles
`p.b i > 0` and nonnegativity of `p.ePoly` on $\mathbb{R}$ imply pole-freeness on the closed
left half-plane, decay at $\infty$, $A$-stability, $A$-acceptability, and $L$-acceptability. -/
theorem isLAcceptable_of_pos_of_ePoly_nonneg {p : RDPParams} (hb : ∀ i, 0 < p.b i)
    (he : ∀ y : ℝ, 0 ≤ p.ePoly y) :
    (∀ z : ℂ, z.re ≤ 0 → Polynomial.aeval z p.denomPoly ≠ 0) ∧
      Filter.Tendsto p.evalScalar (Bornology.cobounded ℂ) (𝓝 0) ∧
      Dahlquist.IsAStableAmplification p.evalScalar ∧
      IsLAcceptable p.evalScalar :=
  ⟨fun _ hz ↦ denomPoly_ne_zero_of_re_nonpos hb hz,
    tendsto_evalScalar_cobounded_zero hb,
    isAStableAmplification_evalScalar hb he,
    isLAcceptable_evalScalar hb he⟩

/-- When all reciprocal poles `p.b i` are positive, `‖p.evalScalar z‖ → 0` as `z.re → -∞`
uniformly in `z.im`, complementing `IsLAcceptable` along the negative real axis. -/
theorem tendsto_norm_evalScalar_re_atBot_zero {p : RDPParams} (hb : ∀ i, 0 < p.b i) :
    Filter.Tendsto (fun z : ℂ ↦ ‖p.evalScalar z‖)
      (Filter.comap Complex.re Filter.atBot) (𝓝 0) := by
  have hle : Filter.Tendsto (id : ℂ → ℂ) (Filter.comap Complex.re Filter.atBot)
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro R
    refine Filter.mem_comap.mpr ⟨Set.Iic (-R), Filter.Iic_mem_atBot (-R), fun z hz ↦ ?_⟩
    have hre : z.re ≤ -R := hz
    exact le_trans (by linarith) ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z))
  have htend_c : Filter.Tendsto p.evalScalar (Filter.comap Complex.re Filter.atBot) (𝓝 0) :=
    (tendsto_evalScalar_cobounded_zero hb).comp hle
  simpa only [Function.comp_def, norm_zero] using
    (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.comp htend_c

/-! ### Concrete Parameter Witnesses and Eq. (2.31) Sign Erratum Counterexample -/

/-- The rounded rational RDP parameters from Table 1 of
Attipoe–Kleefeld–Asante-Asamani (from Voss–Khaliq 1996). -/
noncomputable def vossKhaliqTableParams : RDPParams where
  b := ![4751834017787114 / 10000000000000000, 1,
    3888888888888889 / 10000000000000000, 7155553412275962 / 10000000000000000]
  a1 := 1579627631895178 / 1000000000000000
  a2 := 303085087930133 / 1000000000000000
  a3 := -3242504743677 / 10000000000000

lemma vossKhaliqTableParams_def :
    vossKhaliqTableParams =
      ⟨![4751834017787114 / 10000000000000000, 1,
          3888888888888889 / 10000000000000000, 7155553412275962 / 10000000000000000],
        1579627631895178 / 1000000000000000, 303085087930133 / 1000000000000000,
        -3242504743677 / 10000000000000⟩ := rfl

/-- Positivity of all four reciprocal poles in `vossKhaliqTableParams`. -/
theorem vossKhaliqTableParams_poles_pos : ∀ i : Fin 4, 0 < vossKhaliqTableParams.b i := by
  intro i; fin_cases i <;> norm_num [vossKhaliqTableParams_def]

/-- Distinctness (injectivity) of the four reciprocal poles in `vossKhaliqTableParams`. -/
theorem vossKhaliqTableParams_poles_injective : Function.Injective vossKhaliqTableParams.b := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [vossKhaliqTableParams_def] <;>
    norm_num at hij

/-- Nonnegativity of `vossKhaliqTableParams.ePoly` across $\mathbb{R}$. -/
theorem vossKhaliqTableParams_ePoly_nonneg : ∀ y : ℝ, 0 ≤ vossKhaliqTableParams.ePoly y := by
  intro y; rw [ePoly_eq]
  have hc2 : 0 ≤ (vossKhaliqTableParams.alpha ^ 2 - 2 * vossKhaliqTableParams.beta) -
      (vossKhaliqTableParams.a1 ^ 2 - 2 * vossKhaliqTableParams.a2) := by
    norm_num [vossKhaliqTableParams_def, RDPParams.alpha_def, RDPParams.beta_def]
  have hc4 : 0 ≤ (vossKhaliqTableParams.beta ^ 2 -
      2 * vossKhaliqTableParams.alpha * vossKhaliqTableParams.gamma +
      2 * vossKhaliqTableParams.rho) -
      (vossKhaliqTableParams.a2 ^ 2 - 2 * vossKhaliqTableParams.a1 * vossKhaliqTableParams.a3) := by
    norm_num [vossKhaliqTableParams_def, RDPParams.alpha_def, RDPParams.beta_def,
      RDPParams.gamma_def, RDPParams.rho_def]
  have hc6 : 0 ≤ vossKhaliqTableParams.gamma ^ 2 -
      2 * vossKhaliqTableParams.beta * vossKhaliqTableParams.rho -
      vossKhaliqTableParams.a3 ^ 2 := by
    norm_num [vossKhaliqTableParams_def, RDPParams.beta_def, RDPParams.gamma_def,
      RDPParams.rho_def]
  positivity

/-- $L$-acceptability of the Table 1 RDP rational function `vossKhaliqTableParams.evalScalar`. -/
theorem vossKhaliqTableParams_isLAcceptable : IsLAcceptable vossKhaliqTableParams.evalScalar :=
  isLAcceptable_evalScalar vossKhaliqTableParams_poles_pos vossKhaliqTableParams_ePoly_nonneg

/-- The partial-fraction weights computed from the rounded Table 1 poles and numerator
coefficients match the four printed $w_k$ entries in Table 1 within
$10^{-12}$ (reflecting 14–16 digit decimal rounding of $b_k, a_k, w_k$). -/
theorem vossKhaliqTableParams_weights_approx (i : Fin 4) :
    |vossKhaliqTableParams.weight i -
      (![2010707940496431 / 100000000000000,
        5229558818011362 / 10000000000000000,
        -1521083750434353 / 100000000000000,
        -4419197782421921 / 1000000000000000] : Fin 4 → ℝ) i| < (10 : ℝ) ^ (-12 : ℤ) := by
  have hprod : ∀ (f : Fin 4 → ℝ),
      (∏ j ∈ Finset.univ.erase (0 : Fin 4), f j = f 1 * f 2 * f 3) ∧
      (∏ j ∈ Finset.univ.erase (1 : Fin 4), f j = f 0 * f 2 * f 3) ∧
      (∏ j ∈ Finset.univ.erase (2 : Fin 4), f j = f 0 * f 1 * f 3) ∧
      (∏ j ∈ Finset.univ.erase (3 : Fin 4), f j = f 0 * f 1 * f 2) := by
    intro f; refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
      rw [h0, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        mul_assoc]
    · have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
      rw [h1, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        mul_assoc]
    · have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
      rw [h2, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        mul_assoc]
    · have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
      rw [h3, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        mul_assoc]
  fin_cases i
  · change |vossKhaliqTableParams.weight 0 - 2010707940496431 / 100000000000000| <
      (10 : ℝ) ^ (-12 : ℤ)
    rw [RDPParams.weight_def, (hprod _).1]; norm_num [vossKhaliqTableParams_def]
  · change |vossKhaliqTableParams.weight 1 - 5229558818011362 / 10000000000000000| <
      (10 : ℝ) ^ (-12 : ℤ)
    rw [RDPParams.weight_def, (hprod _).2.1]; norm_num [vossKhaliqTableParams_def]
  · change |vossKhaliqTableParams.weight 2 - (-1521083750434353 / 100000000000000)| <
      (10 : ℝ) ^ (-12 : ℤ)
    rw [RDPParams.weight_def, (hprod _).2.2.1]; norm_num [vossKhaliqTableParams_def]
  · change |vossKhaliqTableParams.weight 3 - (-4419197782421921 / 1000000000000000)| <
      (10 : ℝ) ^ (-12 : ℤ)
    rw [RDPParams.weight_def, (hprod _).2.2.2]; norm_num [vossKhaliqTableParams_def]

/-- All four fourth-order algebraic residuals of the rounded Table 1 parameters
`vossKhaliqTableParams` are strictly bounded by $10^{-13}$. -/
theorem vossKhaliqTableParams_order4_approx :
    |vossKhaliqTableParams.a1 - (vossKhaliqTableParams.alpha - 1)| < (10 : ℝ) ^ (-13 : ℤ) ∧
      |vossKhaliqTableParams.a2 -
          (vossKhaliqTableParams.beta - vossKhaliqTableParams.alpha + 1 / 2)| <
        (10 : ℝ) ^ (-13 : ℤ) ∧
      |vossKhaliqTableParams.a3 -
          (vossKhaliqTableParams.gamma - vossKhaliqTableParams.beta +
            vossKhaliqTableParams.alpha / 2 - 1 / 6)| <
        (10 : ℝ) ^ (-13 : ℤ) ∧
      |vossKhaliqTableParams.rho - vossKhaliqTableParams.gamma +
          vossKhaliqTableParams.beta / 2 - vossKhaliqTableParams.alpha / 6 + 1 / 24| <
        (10 : ℝ) ^ (-13 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [vossKhaliqTableParams_def, RDPParams.alpha_def, RDPParams.beta_def,
      RDPParams.gamma_def, RDPParams.rho_def]

/-- Exact rational 4-pole RDP parameters satisfying exact fourth-order exponential accuracy,
distinct positive poles, and $L$-acceptability. -/
noncomputable def exactOrder4RDPParams : RDPParams where
  b := ![1 / 2, 1, 7 / 18, 2 / 3]
  a1 := 14 / 9
  a2 := 31 / 108
  a3 := -17 / 54

lemma exactOrder4RDPParams_def :
    exactOrder4RDPParams = ⟨![1 / 2, 1, 7 / 18, 2 / 3], 14 / 9, 31 / 108, -17 / 54⟩ := rfl

/-- Positivity of all four reciprocal poles in `exactOrder4RDPParams`. -/
theorem exactOrder4RDPParams_poles_pos : ∀ i : Fin 4, 0 < exactOrder4RDPParams.b i := by
  intro i; fin_cases i <;> norm_num [exactOrder4RDPParams_def]

/-- Distinctness (injectivity) of the four reciprocal poles in `exactOrder4RDPParams`. -/
theorem exactOrder4RDPParams_poles_injective : Function.Injective exactOrder4RDPParams.b := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [exactOrder4RDPParams_def] <;>
    norm_num at hij

/-- Exact fourth-order exponential approximation witness for `exactOrder4RDPParams`. -/
theorem exactOrder4RDPParams_order_four :
    Polynomial.IsExpRationalOrder
      exactOrder4RDPParams.numPoly exactOrder4RDPParams.denomPoly 4 := by
  rw [isExpRationalOrder_four_iff]
  norm_num [exactOrder4RDPParams_def, RDPParams.alpha_def, RDPParams.beta_def,
    RDPParams.gamma_def, RDPParams.rho_def]

/-- Optimality witness: `exactOrder4RDPParams` cannot achieve order $5$. -/
theorem exactOrder4RDPParams_not_order_five :
    ¬ Polynomial.IsExpRationalOrder exactOrder4RDPParams.numPoly exactOrder4RDPParams.denomPoly 5 :=
  not_isExpRationalOrder_five exactOrder4RDPParams

/-- $L$-acceptability of `exactOrder4RDPParams.evalScalar`. -/
theorem exactOrder4RDPParams_isLAcceptable : IsLAcceptable exactOrder4RDPParams.evalScalar := by
  refine isLAcceptable_evalScalar exactOrder4RDPParams_poles_pos fun y ↦ ?_
  rw [ePoly_of_isExpRationalOrder_four exactOrder4RDPParams_order_four]
  have hc6 : 0 ≤ exactOrder4RDPParams.gamma ^ 2 -
      2 * exactOrder4RDPParams.beta * exactOrder4RDPParams.rho - exactOrder4RDPParams.a3 ^ 2 := by
    norm_num [exactOrder4RDPParams_def, RDPParams.beta_def, RDPParams.gamma_def, RDPParams.rho_def]
  positivity

/-- Counterexample to the printed sign in Eq. (2.31): pairing the literal numerator
`p.numNegPoly` ($1 + a_1 z + a_2 z^2 + a_3 z^3$) with `p.denomPoly`
($\prod_{i=0}^3 (1 - b_i z)$) on the genuine fourth-order $L$-acceptable witness
`p = exactOrder4RDPParams` fails even order-1 exponential approximation. -/
theorem eq2_31_sign_erratum_counterexample :
    ¬ Polynomial.IsExpRationalOrder
      exactOrder4RDPParams.numNegPoly exactOrder4RDPParams.denomPoly 1 := by
  rw [Polynomial.isExpRationalOrder_iff_sum_coeff]; rintro ⟨_, h⟩
  have h1 := h 1 le_rfl; rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  have hdc0 : exactOrder4RDPParams.denomPoly.coeff 0 = 1 :=
    (coeff_denomPoly_eval exactOrder4RDPParams).1
  have hdc1 : exactOrder4RDPParams.denomPoly.coeff 1 = -exactOrder4RDPParams.alpha :=
    (coeff_denomPoly_eval exactOrder4RDPParams).2.1
  have hnc1 : exactOrder4RDPParams.numNegPoly.coeff 1 = exactOrder4RDPParams.a1 := by
    rw [RDPParams.numNegPoly_def]; simp [coeff_one, coeff_X_pow]
  rw [hdc0, hdc1, hnc1] at h1
  norm_num [exactOrder4RDPParams_def, RDPParams.alpha_def] at h1

end Papers.arxiv_2507_01245

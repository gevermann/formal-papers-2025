module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll,
   "RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous
   Domains", arXiv:2512.06140, https://arxiv.org/abs/2512.06140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.TrapezoidalQuadrature
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Prescribed-Poles Partial Fractions and Circular Trapezoidal Residue Computation

This module formalizes the prescribed-poles partial-fraction representation, its canonical reduced
`RatFunc` numerator, denominator, degree, pole, and root invariants, and both representation-aware
and universal circular trapezoidal residue computation at isolated simple poles from
Tobin A. Driscoll, *"RationalFunctionApproximation.jl: Rational Approximation On Discrete and
Continuous Domains"* (`arXiv:2512.06140v1`), under standard Lean axioms.

## Main declarations

- **Prescribed-poles partial fractions and canonical `RatFunc` invariants**:
  - `Papers.arxiv_2512_06140.partialFractionEval`,
    `Papers.arxiv_2512_06140.partialFractionRatFunc`,
    `Papers.arxiv_2512_06140.nodalPoly`,
    `Papers.arxiv_2512_06140.partialFractionClearedNum`.
  - `Papers.arxiv_2512_06140.isCoprime_partialFractionClearedNum_nodalPoly`,
    `Papers.arxiv_2512_06140.denom_partialFractionRatFunc`,
    `Papers.arxiv_2512_06140.num_partialFractionRatFunc`,
    `Papers.arxiv_2512_06140.degree_denom_partialFractionRatFunc`,
    `Papers.arxiv_2512_06140.eval_denom_partialFractionRatFunc_eq_zero_iff`,
    `Papers.arxiv_2512_06140.degree_num_partialFractionRatFunc`,
    `Papers.arxiv_2512_06140.eval_partialFractionRatFunc`,
    `Papers.arxiv_2512_06140.not_isRoot_num_partialFractionRatFunc_of_mem_range`,
    `Papers.arxiv_2512_06140.isRoot_num_partialFractionRatFunc_iff_of_notMem_range`.
- **Holomorphy, residue limits, and partial-fraction trapezoidal quadrature**:
  - `Papers.arxiv_2512_06140.differentiableOn_partialFractionEval`,
    `Papers.arxiv_2512_06140.tendsto_sub_mul_partialFractionEval`,
    `Papers.arxiv_2512_06140.circleTrapezoidalQuad_eval_eq_zero_of_degree_add_two_le`,
    `Papers.arxiv_2512_06140.circleTrapezoidalQuad_sub_inv_exterior`,
    `Papers.arxiv_2512_06140.circleTrapezoidalQuad_partialFractionEval_single_pole`,
    `Papers.arxiv_2512_06140.circleTrapezoidalQuad_partialFractionEval_single_pole_of_degree_le`,
    `Papers.arxiv_2512_06140.norm_circleTrapezoidalQuad_partialFractionEval_sub_le`,
    `Papers.arxiv_2512_06140.tendsto_circleTrapezoidalQuad_partialFractionEval`.
- **Universal circular trapezoidal residue convergence at isolated simple poles**:
  - `Papers.arxiv_2512_06140.exists_exp_bound_circleTrapezoidalQuad_div_sub_of_differentiableOn`,
    `Papers.arxiv_2512_06140.tendsto_circleTrapezoidalQuad_div_sub_of_differentiableOn`,
    `Papers.arxiv_2512_06140.exists_exp_bound_circleTrapezoidalQuad_poly_div_simple_pole`,
    `Papers.arxiv_2512_06140.tendsto_circleTrapezoidalQuad_poly_div_simple_pole`,
    `Papers.arxiv_2512_06140.exists_exp_bound_circleTrapezoidalQuad_ratFunc_eval_simple_pole`,
    `Papers.arxiv_2512_06140.tendsto_circleTrapezoidalQuad_ratFunc_eval_simple_pole`.

## Source correspondence

- Subsection 2.3, equation `\label{eq:parfrac}` (lines 112–118), Table 1
  (`\label{tab:ratfun_methods}`, lines 168–184), and Subsection 3.3.3 (`PartialFractions`, lines
  209–212) of `arXiv:2512.06140v1`: partial-fraction evaluation `r(z)`, reduced `RatFunc`
  numerator and denominator degrees (`degrees(r)`, `degree(r)`), pole locus (`poles(r)`), roots
  away from the prescribed poles (`roots(r)`), holomorphy off the prescribed poles, simple-pole
  residue limits (`residues(r)`), and finite-$N$ aliasing and convergence of the circular
  trapezoidal rule on partial-fraction sums.
- Table 1 (`\label{tab:ratfun_methods}`, line 181, universal `Res(r, z)` method on
  `AbstractRationalFunction`) and Subsection 3.3.2 (`Thiele`, lines 205–208, trapezoidal residue
  computation) of `arXiv:2512.06140v1`: exponential $O(e^{-c_0 N})$ convergence and limit as
  $N \to \infty$ of the $N$-point circular trapezoidal residue rule around any isolated simple pole
  of a meromorphic quotient $g(\xi) / (\xi - z_0)$, a rational polynomial quotient
  $P(\xi) / Q(\xi)$ (with residue $P(z_0) / Q'(z_0)$), or a canonical `RatFunc ℂ` element.

## Formalization Notes

None.
-/

public section

open scoped Polynomial
open Filter Set Topology

namespace Papers.arxiv_2512_06140

/-! ### 1. Prescribed-Poles Partial Fractions and Canonical `RatFunc` Invariants -/

section PartialFractionsAlgebraic

variable {K : Type*} [Field K]

/-- Pointwise evaluation $p(z) + \sum_{j=0}^{\nu-1} \frac{c_j}{z - \zeta_j}$ of a rational
approximant with polynomial part $p \in K[X]$, prescribed poles $\zeta$, and residues $c$. -/
def partialFractionEval (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) (z : K) : K :=
  p.eval z + ∑ j : Fin ν, c j / (z - ζ j)

/-- Definitional expansion of `partialFractionEval`. -/
theorem partialFractionEval_def (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) (z : K) :
    partialFractionEval p ζ c z = p.eval z + ∑ j : Fin ν, c j / (z - ζ j) := by rfl

/-- With zero prescribed poles, `partialFractionEval` reduces to polynomial evaluation. -/
@[simp, grind =]
theorem partialFractionEval_zero_poles (p : K[X]) (ζ c : Fin 0 → K) (z : K) :
    partialFractionEval p ζ c z = p.eval z := by
  simp [partialFractionEval_def]

/-- Canonical element $p(X) + \sum_{j=0}^{\nu-1} \frac{c_j}{X - \zeta_j}$ in the field of rational
functions `RatFunc K` associated with polynomial part $p$, poles $\zeta$, and residues $c$. -/
noncomputable def partialFractionRatFunc (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) p +
    ∑ j : Fin ν, RatFunc.C (c j) / (RatFunc.X - RatFunc.C (ζ j))

/-- Definitional expansion of `partialFractionRatFunc`. -/
theorem partialFractionRatFunc_def (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) :
    partialFractionRatFunc p ζ c =
      algebraMap K[X] (RatFunc K) p +
        ∑ j : Fin ν, RatFunc.C (c j) / (RatFunc.X - RatFunc.C (ζ j)) := by rfl

/-- With zero prescribed poles, `partialFractionRatFunc` embeds the polynomial $p$. -/
@[simp, grind =]
theorem partialFractionRatFunc_zero_poles (p : K[X]) (ζ c : Fin 0 → K) :
    partialFractionRatFunc p ζ c = algebraMap K[X] (RatFunc K) p := by
  simp [partialFractionRatFunc_def]

/-- Monic nodal polynomial $\prod_{j=0}^{\nu-1} (X - \zeta_j) \in K[X]$ of the prescribed poles. -/
noncomputable def nodalPoly {ν : ℕ} (ζ : Fin ν → K) : K[X] :=
  ∏ j : Fin ν, (Polynomial.X - Polynomial.C (ζ j))

/-- Definitional expansion of `nodalPoly`. -/
theorem nodalPoly_def {ν : ℕ} (ζ : Fin ν → K) :
    nodalPoly ζ = ∏ j : Fin ν, (Polynomial.X - Polynomial.C (ζ j)) := by rfl

/-- The nodal polynomial $\prod_j (X - \zeta_j)$ is monic. -/
theorem monic_nodalPoly {ν : ℕ} (ζ : Fin ν → K) : (nodalPoly ζ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (ζ j)

/-- The nodal polynomial $\prod_j (X - \zeta_j)$ has exact `Polynomial.degree` equal to $\nu$. -/
@[simp, grind =]
theorem degree_nodalPoly {ν : ℕ} (ζ : Fin ν → K) :
    (nodalPoly ζ).degree = ((ν : ℕ) : WithBot ℕ) := by
  rw [nodalPoly_def, Polynomial.degree_prod]
  simp [Polynomial.degree_X_sub_C]

/-- Evaluating `nodalPoly ζ` at $z \in K$ yields $\prod_j (z - \zeta_j)$. -/
@[simp, grind =]
theorem eval_nodalPoly {ν : ℕ} (ζ : Fin ν → K) (z : K) :
    (nodalPoly ζ).eval z = ∏ j : Fin ν, (z - ζ j) := by
  simp [nodalPoly_def, Polynomial.eval_prod]

/-- The roots of `nodalPoly ζ` in $K$ are precisely the prescribed poles `Set.range ζ`. -/
theorem eval_nodalPoly_eq_zero_iff {ν : ℕ} (ζ : Fin ν → K) (z : K) :
    (nodalPoly ζ).eval z = 0 ↔ z ∈ Set.range ζ := by
  rw [eval_nodalPoly, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Cleared-denominator numerator polynomial
$p(X)\prod_j (X - \zeta_j) + \sum_j c_j \prod_{k \ne j} (X - \zeta_k)$ for a partial-fraction
representation. -/
noncomputable def partialFractionClearedNum (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) : K[X] :=
  p * nodalPoly ζ +
    ∑ j : Fin ν,
      Polynomial.C (c j) * ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k))

/-- Definitional expansion of `partialFractionClearedNum`. -/
theorem partialFractionClearedNum_def (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) :
    partialFractionClearedNum p ζ c =
      p * nodalPoly ζ +
        ∑ j : Fin ν,
          Polynomial.C (c j) *
            ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k)) := by rfl

/-- Evaluating `partialFractionClearedNum p ζ c` at a pole $\zeta_j$ isolates the $j$-th Lagrange
factor $c_j \prod_{k \ne j} (\zeta_j - \zeta_k)$. -/
theorem eval_partialFractionClearedNum_at_pole (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K)
    (j : Fin ν) :
    (partialFractionClearedNum p ζ c).eval (ζ j) =
      c j * ∏ k ∈ Finset.univ.erase j, (ζ j - ζ k) := by
  rw [partialFractionClearedNum_def, Polynomial.eval_add, Polynomial.eval_mul, eval_nodalPoly,
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero, zero_add,
    Polynomial.eval_finsetSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j,
      (Polynomial.C (c i) *
        ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (ζ k))).eval (ζ j) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hji : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ j⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Finset.prod_eq_zero hji (by simp), mul_zero]
  rw [hrest, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp

/-- Away from the poles, `partialFractionClearedNum p ζ c` evaluates to
`nodalPoly ζ * partialFractionEval p ζ c`. -/
theorem eval_partialFractionClearedNum_of_ne (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) {z : K}
    (hz : ∀ j : Fin ν, z ≠ ζ j) :
    (partialFractionClearedNum p ζ c).eval z =
      (nodalPoly ζ).eval z * partialFractionEval p ζ c z := by
  rw [partialFractionClearedNum_def, partialFractionEval_def, Polynomial.eval_add,
    Polynomial.eval_mul, eval_nodalPoly, mul_add, mul_comm (p.eval z), Polynomial.eval_finsetSum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzj : z - ζ j ≠ 0 := sub_ne_zero.mpr (hz j)
  have hsplit : (∏ k : Fin ν, (z - ζ k)) =
      (z - ζ j) * ∏ k ∈ Finset.univ.erase j, (z - ζ k) :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ z - ζ k) (Finset.mem_univ j)).symm
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hsplit]
  field_simp [hzj]

/-- Ratio representation of `partialFractionRatFunc` over the monic nodal denominator. -/
theorem partialFractionRatFunc_eq_div (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) :
    partialFractionRatFunc p ζ c =
      algebraMap K[X] (RatFunc K) (partialFractionClearedNum p ζ c) /
        algebraMap K[X] (RatFunc K) (nodalPoly ζ) := by
  have hD_ne : algebraMap K[X] (RatFunc K) (nodalPoly ζ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (monic_nodalPoly ζ).ne_zero
  rw [eq_div_iff hD_ne, partialFractionRatFunc_def, partialFractionClearedNum_def, map_add,
    map_mul, add_mul, Finset.sum_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlin_ne : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (ζ j)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.monic_X_sub_C (ζ j)).ne_zero
  have hlin_eq : RatFunc.X - RatFunc.C (ζ j) =
      algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (ζ j)) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hsplit : nodalPoly ζ =
      (Polynomial.X - Polynomial.C (ζ j)) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k)) := by
    rw [nodalPoly_def]
    exact (Finset.mul_prod_erase Finset.univ
      (fun k ↦ Polynomial.X - Polynomial.C (ζ k)) (Finset.mem_univ j)).symm
  rw [hlin_eq, hsplit, map_mul, map_mul, RatFunc.algebraMap_C]
  field_simp [hlin_ne]

private lemma isCoprime_of_eval_ne_zero {P : K[X]} {a : K} (ha : P.eval a ≠ 0) :
    IsCoprime P (Polynomial.X - Polynomial.C a) := by
  have hdvd : Polynomial.X - Polynomial.C a ∣ P - Polynomial.C (P.eval a) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
      sub_self]
  rcases hdvd with ⟨q, hq⟩
  refine ⟨Polynomial.C (P.eval a)⁻¹, -(Polynomial.C (P.eval a)⁻¹ * q), ?_⟩
  have hP : P - (Polynomial.X - Polynomial.C a) * q = Polynomial.C (P.eval a) := by
    rw [← hq]; ring
  calc
    Polynomial.C (P.eval a)⁻¹ * P +
        -(Polynomial.C (P.eval a)⁻¹ * q) * (Polynomial.X - Polynomial.C a)
      = Polynomial.C (P.eval a)⁻¹ * (P - (Polynomial.X - Polynomial.C a) * q) := by ring
    _ = Polynomial.C ((P.eval a)⁻¹ * P.eval a) := by rw [hP, ← Polynomial.C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ ha, Polynomial.C_1]

/-- When the prescribed poles $\zeta$ are distinct and every residue $c_j$ is nonzero, the cleared
numerator polynomial and the nodal denominator $\prod_j (X - \zeta_j)$ are coprime in $K[X]$. -/
theorem isCoprime_partialFractionClearedNum_nodalPoly (p : K[X]) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) :
    IsCoprime
      (p * (∏ j : Fin ν, (Polynomial.X - Polynomial.C (ζ j))) +
        ∑ j : Fin ν,
          Polynomial.C (c j) *
            ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k)))
      (∏ j : Fin ν, (Polynomial.X - Polynomial.C (ζ j))) := by
  change IsCoprime (partialFractionClearedNum p ζ c) (nodalPoly ζ)
  rw [nodalPoly_def]
  refine IsCoprime.prod_right fun j _ ↦ isCoprime_of_eval_ne_zero ?_
  rw [eval_partialFractionClearedNum_at_pole]
  refine mul_ne_zero (hc j) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
  exact sub_ne_zero.mpr fun hEq ↦ (Finset.ne_of_mem_erase hk).symm (hζ hEq)

/-- Under distinct poles and nonzero residues, the reduced denominator of
`partialFractionRatFunc p ζ c` in `RatFunc K` is $\prod_j (X - \zeta_j)$. -/
theorem denom_partialFractionRatFunc (p : K[X]) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) :
    (partialFractionRatFunc p ζ c).denom =
      ∏ j : Fin ν, (Polynomial.X - Polynomial.C (ζ j)) := by
  set r := partialFractionRatFunc p ζ c
  have hmul : r.num * nodalPoly ζ = partialFractionClearedNum p ζ c * r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (monic_nodalPoly ζ).ne_zero).mpr
      (partialFractionRatFunc_eq_div p ζ c)
  have hdvd1 : r.denom ∣ nodalPoly ζ :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left
      (hmul ▸ dvd_mul_left r.denom (partialFractionClearedNum p ζ c))
  have hdvd2 : nodalPoly ζ ∣ r.denom :=
    (isCoprime_partialFractionClearedNum_nodalPoly p hζ hc).symm.dvd_of_dvd_mul_left
      (hmul ▸ dvd_mul_left (nodalPoly ζ) r.num)
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom r) (monic_nodalPoly ζ)
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- Under distinct poles and nonzero residues, the reduced numerator of
`partialFractionRatFunc p ζ c` in `RatFunc K` equals `partialFractionClearedNum p ζ c`. -/
theorem num_partialFractionRatFunc (p : K[X]) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) :
    (partialFractionRatFunc p ζ c).num = partialFractionClearedNum p ζ c := by
  have hmul : (partialFractionRatFunc p ζ c).num * nodalPoly ζ =
      partialFractionClearedNum p ζ c * (partialFractionRatFunc p ζ c).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (monic_nodalPoly ζ).ne_zero).mpr
      (partialFractionRatFunc_eq_div p ζ c)
  rw [denom_partialFractionRatFunc p hζ hc, ← nodalPoly_def] at hmul
  exact mul_right_cancel₀ (monic_nodalPoly ζ).ne_zero hmul

/-- Under distinct poles and nonzero residues, the denominator degree of
`partialFractionRatFunc p ζ c` equals $\nu$. -/
theorem degree_denom_partialFractionRatFunc (p : K[X]) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) :
    (partialFractionRatFunc p ζ c).denom.degree = ((ν : ℕ) : WithBot ℕ) := by
  rw [denom_partialFractionRatFunc p hζ hc, ← nodalPoly_def, degree_nodalPoly]

/-- Under distinct poles and nonzero residues, the zeros of the reduced denominator of
`partialFractionRatFunc p ζ c` in $K$ are precisely `Set.range ζ`. -/
theorem eval_denom_partialFractionRatFunc_eq_zero_iff (p : K[X]) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) (z : K) :
    (partialFractionRatFunc p ζ c).denom.eval z = 0 ↔ z ∈ Set.range ζ := by
  rw [denom_partialFractionRatFunc p hζ hc, ← nodalPoly_def, eval_nodalPoly_eq_zero_iff]

private lemma degree_lagrangeSum_lt {ν : ℕ} (hν : 0 < ν) (ζ c : Fin ν → K) :
    (∑ j : Fin ν,
      Polynomial.C (c j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k))).degree <
      ((ν : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe ν)).mpr fun j _ ↦ ?_
  have hcard : (Finset.univ.erase j).card = ν - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hprod_deg : (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k))).degree =
      ((ν - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_prod]
    simp [Polynomial.degree_X_sub_C, hcard]
  calc
    (Polynomial.C (c j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k))).degree
      ≤ Polynomial.degree (Polynomial.C (c j)) +
          (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k))).degree :=
      Polynomial.degree_mul_le _ _
    _ ≤ 0 + ((ν - 1 : ℕ) : WithBot ℕ) := add_le_add Polynomial.degree_C_le hprod_deg.le
    _ = ((ν - 1 : ℕ) : WithBot ℕ) := zero_add _
    _ < ((ν : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.sub_lt hν Nat.one_pos)

/-- Degree bound for `partialFractionClearedNum p ζ c` when $p$ has degree at most $N$. -/
theorem degree_partialFractionClearedNum_le {p : K[X]} {N ν : ℕ}
    (hp : p.degree ≤ ((N : ℕ) : WithBot ℕ)) (ζ c : Fin ν → K) :
    (partialFractionClearedNum p ζ c).degree ≤ ((N + ν : ℕ) : WithBot ℕ) := by
  rw [partialFractionClearedNum_def]
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
  · calc
      (p * nodalPoly ζ).degree ≤ p.degree + (nodalPoly ζ).degree := Polynomial.degree_mul_le _ _
      _ ≤ ((N : ℕ) : WithBot ℕ) + ((ν : ℕ) : WithBot ℕ) :=
        add_le_add hp (degree_nodalPoly ζ).le
      _ = ((N + ν : ℕ) : WithBot ℕ) := rfl
  · rcases Nat.eq_zero_or_pos ν with rfl | hν
    · simp
    · exact (degree_lagrangeSum_lt hν ζ c).le.trans (WithBot.coe_le_coe.mpr (Nat.le_add_left ν N))

/-- Under distinct poles, nonzero residues, and $p \ne 0$, the reduced numerator degree of
`partialFractionRatFunc p ζ c` equals $\deg(p) + \nu$. -/
theorem degree_num_partialFractionRatFunc {p : K[X]} (hp : p ≠ 0) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) :
    (partialFractionRatFunc p ζ c).num.degree = p.degree + ((ν : ℕ) : WithBot ℕ) := by
  rw [num_partialFractionRatFunc p hζ hc, partialFractionClearedNum_def]
  have hpD : (p * nodalPoly ζ).degree = p.degree + ((ν : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, degree_nodalPoly]
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp [hpD]
  · have hp_nonneg : (0 : WithBot ℕ) ≤ p.degree := Polynomial.zero_le_degree_iff.mpr hp
    have hlt : (∑ j : Fin ν,
        Polynomial.C (c j) *
          ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ζ k))).degree <
        (p * nodalPoly ζ).degree := by
      refine (degree_lagrangeSum_lt hν ζ c).trans_le ?_
      rw [hpD]
      calc
        ((ν : ℕ) : WithBot ℕ) = 0 + ((ν : ℕ) : WithBot ℕ) := (zero_add _).symm
        _ ≤ p.degree + ((ν : ℕ) : WithBot ℕ) := add_le_add hp_nonneg le_rfl
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hpD]

/-- Evaluating `partialFractionRatFunc p ζ c` via `RatFunc.eval` away from the prescribed poles
agrees with `partialFractionEval p ζ c`. -/
theorem eval_partialFractionRatFunc (p : K[X]) {ν : ℕ} (ζ c : Fin ν → K) {z : K}
    (hz : z ∉ Set.range ζ) :
    RatFunc.eval (RingHom.id K) z (partialFractionRatFunc p ζ c) =
      partialFractionEval p ζ c z := by
  have hz_ne : ∀ j : Fin ν, z ≠ ζ j := fun j h ↦ hz ⟨j, h.symm⟩
  have hD_eval : (nodalPoly ζ).eval z ≠ 0 := mt (eval_nodalPoly_eq_zero_iff ζ z).mp hz
  have hmul : (partialFractionRatFunc p ζ c).num * nodalPoly ζ =
      partialFractionClearedNum p ζ c * (partialFractionRatFunc p ζ c).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (monic_nodalPoly ζ).ne_zero).mpr
      (partialFractionRatFunc_eq_div p ζ c)
  have hdenom_dvd : (partialFractionRatFunc p ζ c).denom ∣ nodalPoly ζ := by
    rw [partialFractionRatFunc_eq_div]
    exact RatFunc.denom_div_dvd _ _
  have hdenom_ne : (partialFractionRatFunc p ζ c).denom.eval z ≠ 0 := fun h0 ↦
    hD_eval (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdenom_dvd h0)
  rw [RatFunc.eval]
  simp only [Polynomial.eval₂_id]
  have heval_mul := congrArg (Polynomial.eval z) hmul
  simp only [Polynomial.eval_mul] at heval_mul
  rw [eval_partialFractionClearedNum_of_ne p ζ c hz_ne] at heval_mul
  rw [div_eq_iff hdenom_ne]
  exact mul_right_cancel₀ hD_eval (by linear_combination heval_mul)

/-- Under distinct poles and nonzero residues, no prescribed pole $z \in \mathrm{range}(\zeta)$ is a
root of the reduced numerator of `partialFractionRatFunc p ζ c`. -/
theorem not_isRoot_num_partialFractionRatFunc_of_mem_range (p : K[X]) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) {z : K} (hz : z ∈ Set.range ζ) :
    ¬ (partialFractionRatFunc p ζ c).num.IsRoot z := by
  rcases hz with ⟨j, rfl⟩
  rw [num_partialFractionRatFunc p hζ hc, Polynomial.IsRoot.def,
    eval_partialFractionClearedNum_at_pole]
  refine mul_ne_zero (hc j) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
  exact sub_ne_zero.mpr fun hEq ↦ (Finset.ne_of_mem_erase hk).symm (hζ hEq)

/-- Under distinct poles and nonzero residues, a point $z \notin \mathrm{range}(\zeta)$ away from
the prescribed poles is a root of the reduced numerator `(partialFractionRatFunc p ζ c).num` if and
only if `partialFractionEval p ζ c z = 0`. -/
theorem isRoot_num_partialFractionRatFunc_iff_of_notMem_range (p : K[X]) {ν : ℕ} {ζ c : Fin ν → K}
    (hζ : Function.Injective ζ) (hc : ∀ j : Fin ν, c j ≠ 0) {z : K} (hz : z ∉ Set.range ζ) :
    (partialFractionRatFunc p ζ c).num.IsRoot z ↔ partialFractionEval p ζ c z = 0 := by
  have hz_ne : ∀ j : Fin ν, z ≠ ζ j := fun j h ↦ hz ⟨j, h.symm⟩
  have hD_eval : (nodalPoly ζ).eval z ≠ 0 := mt (eval_nodalPoly_eq_zero_iff ζ z).mp hz
  rw [num_partialFractionRatFunc p hζ hc, Polynomial.IsRoot.def,
    eval_partialFractionClearedNum_of_ne p ζ c hz_ne, mul_eq_zero]
  exact or_iff_right hD_eval

end PartialFractionsAlgebraic

/-! ### 2. Holomorphy, Residue Limits, and Partial-Fraction Trapezoidal Quadrature -/

section PartialFractionsComplex

private lemma differentiable_eval_poly (p : ℂ[X]) : Differentiable ℂ fun z ↦ p.eval z :=
  p.differentiable

/-- On $\mathbb{C}$, `partialFractionEval p ζ c` is holomorphic away from `Set.range ζ`. -/
theorem differentiableOn_partialFractionEval (p : ℂ[X]) {ν : ℕ} (ζ c : Fin ν → ℂ) :
    DifferentiableOn ℂ (partialFractionEval p ζ c) (Set.range ζ)ᶜ := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (differentiable_eval_poly p).differentiableAt.add
    (DifferentiableAt.fun_sum fun j _ ↦ ?_)
  refine (differentiableAt_const (c j)).div (differentiableAt_id.sub_const (ζ j)) ?_
  exact sub_ne_zero.mpr fun hEq ↦ hz ⟨j, hEq.symm⟩

/-- Simple-pole residue limit: when $\zeta$ is injective, $(z - \zeta_k) r(z) \to c_k$ as
$z \to \zeta_k$ ($z \ne \zeta_k$). -/
theorem tendsto_sub_mul_partialFractionEval (p : ℂ[X]) {ν : ℕ} {ζ : Fin ν → ℂ}
    (hζ : Function.Injective ζ) (c : Fin ν → ℂ) (k : Fin ν) :
    Tendsto (fun z ↦ (z - ζ k) * partialFractionEval p ζ c z) (𝓝[≠] (ζ k)) (𝓝 (c k)) := by
  have hpoly : Tendsto (fun z : ℂ ↦ (z - ζ k) * p.eval z) (𝓝[≠] (ζ k)) (𝓝 0) := by
    have hcont : Continuous fun z : ℂ ↦ (z - ζ k) * p.eval z :=
      (continuous_id.sub continuous_const).mul (differentiable_eval_poly p).continuous
    simpa using (hcont.tendsto (ζ k)).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun z : ℂ ↦ (z - ζ k) * ∑ j : Fin ν, c j / (z - ζ j))
      (𝓝[≠] (ζ k)) (𝓝 (c k)) := by
    have hrest : Tendsto
        (fun z : ℂ ↦ ∑ j ∈ Finset.univ.erase k, (z - ζ k) * (c j / (z - ζ j)))
        (𝓝[≠] (ζ k)) (𝓝 0) := by
      have hterm : ∀ j ∈ Finset.univ.erase k,
          Tendsto (fun z : ℂ ↦ (z - ζ k) * (c j / (z - ζ j))) (𝓝[≠] (ζ k)) (𝓝 0) := by
        intro j hj
        have hne : ζ k - ζ j ≠ 0 :=
          sub_ne_zero.mpr (hζ.ne (Finset.ne_of_mem_erase hj).symm)
        have hcont : ContinuousAt (fun z : ℂ ↦ (z - ζ k) * (c j / (z - ζ j))) (ζ k) :=
          (continuousAt_id.sub continuousAt_const).mul
            (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using tendsto_finsetSum (Finset.univ.erase k) hterm
    have hmain : Tendsto (fun z : ℂ ↦ c k +
        ∑ j ∈ Finset.univ.erase k, (z - ζ k) * (c j / (z - ζ j)))
        (𝓝[≠] (ζ k)) (𝓝 (c k)) := by
      simpa using (tendsto_const_nhds (x := c k)).add hrest
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzk : z - ζ k ≠ 0 := sub_ne_zero.mpr hz
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), mul_add, mul_div_cancel₀ _ hzk,
      Finset.mul_sum]
  simpa [partialFractionEval_def, mul_add] using hpoly.add hsum

private lemma not_dvd_int_of_pos_of_lt {a b : ℤ} (ha : 0 < a) (hab : a < b) : ¬ (b ∣ a) :=
  fun hdvd ↦ not_le_of_gt hab (Int.le_of_dvd ha hdvd)

/-- Circular trapezoidal quadrature annihilates any polynomial $p \in \mathbb{C}[X]$ satisfying
$\deg(p) + 2 \le N$ ($R > 0$, $N > 0$). -/
theorem circleTrapezoidalQuad_eval_eq_zero_of_degree_add_two_le (p : ℂ[X]) (z₀ : ℂ) {R : ℝ}
    (hR : 0 < R) {N : ℕ} (hN : 0 < N) (hdeg : p.degree + 2 ≤ ((N : ℕ) : WithBot ℕ)) :
    Complex.circleTrapezoidalQuad (fun ξ ↦ p.eval ξ) z₀ R N = 0 := by
  have hmonom : ∀ m : ℕ, m + 2 ≤ N →
      Complex.circleTrapezoidalQuad (fun ξ ↦ ξ ^ m) z₀ R N = 0 := by
    intro m hm
    have hexpand : (fun ξ : ℂ ↦ ξ ^ m) = fun ξ : ℂ ↦
        ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℂ) * z₀ ^ (m - r)) • (ξ - z₀) ^ r := by
      ext ξ
      have hbin := add_pow (ξ - z₀) z₀ m
      rw [sub_add_cancel] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [smul_eq_mul]
      ring
    rw [hexpand, Complex.circleTrapezoidalQuad_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Complex.circleTrapezoidalQuad_smul]
    have hr_lt : r < m + 1 := Finset.mem_range.mp hr
    have hndvd : ¬ ((N : ℤ) ∣ ((r : ℤ) + 1)) :=
      not_dvd_int_of_pos_of_lt (by omega) (by omega)
    have hq := Complex.circleTrapezoidalQuad_sub_zpow z₀ hR hN (r : ℤ)
    simp only [zpow_natCast, hndvd, ↓reduceIte] at hq
    rw [hq, smul_zero]
  have hp_eq : (fun ξ : ℂ ↦ p.eval ξ) =
      fun ξ : ℂ ↦ ∑ m ∈ p.support, p.coeff m • ξ ^ m := by
    ext ξ
    rw [Polynomial.eval_eq_sum_range]
    symm
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp m hm)))
      fun m _ hm ↦ ?_
    rw [Polynomial.notMem_support_iff.mp hm, zero_smul]
  rw [hp_eq, Complex.circleTrapezoidalQuad_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Complex.circleTrapezoidalQuad_smul]
  have hm_le : ((m : ℕ) : WithBot ℕ) ≤ p.degree :=
    Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hm)
  have hmN : ((m + 2 : ℕ) : WithBot ℕ) ≤ ((N : ℕ) : WithBot ℕ) := by
    calc
      ((m + 2 : ℕ) : WithBot ℕ) = ((m : ℕ) : WithBot ℕ) + 2 := rfl
      _ ≤ p.degree + 2 := add_le_add hm_le le_rfl
      _ ≤ ((N : ℕ) : WithBot ℕ) := hdeg
  rw [hmonom m (WithBot.coe_le_coe.mp hmN), smul_zero]

/-- Exact finite-$N$ aliasing formula for the circular trapezoidal rule applied to an exterior
simple pole $(\xi - w)^{-1}$ when $0 < R < \|w - z_0\|$. -/
theorem circleTrapezoidalQuad_sub_inv_exterior (z₀ w : ℂ) {R : ℝ} (hR : 0 < R) {N : ℕ}
    (hN : 0 < N) (hw : R < ‖w - z₀‖) :
    Complex.circleTrapezoidalQuad (fun ξ ↦ (ξ - w)⁻¹) z₀ R N =
      -(R : ℂ) ^ N / ((w - z₀) ^ N - (R : ℂ) ^ N) := by
  set δ : ℂ := w - z₀
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hδ_pow_gt : R ^ N < ‖δ‖ ^ N := pow_lt_pow_left₀ hw hR.le hN.ne'
  have hden_ne : δ ^ N - (R : ℂ) ^ N ≠ 0 := by
    intro h0
    have hEq : ‖δ ^ N‖ = ‖(R : ℂ) ^ N‖ := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at hEq
    exact hδ_pow_gt.ne' hEq
  have hR_sub_ne : (R : ℂ) ^ N - δ ^ N ≠ 0 := fun h0 ↦ hden_ne (by linear_combination -h0)
  have hnode_eq : ∀ m : Fin N,
      (Complex.circleTrapezoidalNode z₀ R N m - w)⁻¹ =
        ((R : ℂ) ^ N - δ ^ N)⁻¹ *
          ∑ n ∈ Finset.range N,
            δ ^ (N - 1 - n) * (Complex.circleTrapezoidalNode z₀ R N m - z₀) ^ n := by
    intro m
    set u : ℂ := Complex.circleTrapezoidalNode z₀ R N m - z₀
    have huN : u ^ N = (R : ℂ) ^ N := by
      dsimp only [u]
      rw [Complex.circleTrapezoidalNode_sub_center, mul_pow, ← Complex.exp_nat_mul]
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          ((m : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hgeom := geom_sum₂_mul u δ N
    have hsub : u - δ = Complex.circleTrapezoidalNode z₀ R N m - w := by
      dsimp only [u, δ]; ring
    rw [huN, hsub] at hgeom
    have hcomm : (∑ n ∈ Finset.range N, δ ^ (N - 1 - n) * u ^ n) *
        (Complex.circleTrapezoidalNode z₀ R N m - w) = (R : ℂ) ^ N - δ ^ N := by
      convert hgeom using 2
      exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
    have hξw_ne : Complex.circleTrapezoidalNode z₀ R N m - w ≠ 0 :=
      right_ne_zero_of_mul (hcomm.symm ▸ hR_sub_ne)
    apply mul_right_cancel₀ hξw_ne
    rw [inv_mul_cancel₀ hξw_ne, mul_assoc, hcomm, inv_mul_cancel₀ hR_sub_ne]
  have hquad_rewrite : Complex.circleTrapezoidalQuad (fun ξ ↦ (ξ - w)⁻¹) z₀ R N =
      Complex.circleTrapezoidalQuad
        (fun ξ ↦ ((R : ℂ) ^ N - δ ^ N)⁻¹ •
          ∑ n ∈ Finset.range N, δ ^ (N - 1 - n) • (ξ - z₀) ^ n) z₀ R N := by
    rw [Complex.circleTrapezoidalQuad_def, Complex.circleTrapezoidalQuad_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [smul_eq_mul, hnode_eq m]
  rw [hquad_rewrite, Complex.circleTrapezoidalQuad_smul, Complex.circleTrapezoidalQuad_sum]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [Nat.succ_eq_add_one] at *
  rw [Finset.sum_range_succ]
  have hinit : ∑ n ∈ Finset.range M,
      Complex.circleTrapezoidalQuad
        (fun ξ ↦ δ ^ (M + 1 - 1 - n) • (ξ - z₀) ^ n) z₀ R (M + 1) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Complex.circleTrapezoidalQuad_smul]
    have hn_lt : n < M := Finset.mem_range.mp hn
    have hndvd : ¬ (((M + 1 : ℕ) : ℤ) ∣ ((n : ℤ) + 1)) :=
      not_dvd_int_of_pos_of_lt (by omega) (by omega)
    have hq := Complex.circleTrapezoidalQuad_sub_zpow z₀ hR hN (n : ℤ)
    simp only [zpow_natCast, hndvd, ↓reduceIte] at hq
    rw [hq, smul_zero]
  rw [hinit, zero_add, Complex.circleTrapezoidalQuad_smul]
  have hlast_q : Complex.circleTrapezoidalQuad (fun ξ ↦ (ξ - z₀) ^ M) z₀ R (M + 1) =
      (R : ℂ) ^ (M + 1) := by
    have hq := Complex.circleTrapezoidalQuad_sub_zpow z₀ hR hN (M : ℤ)
    have hdvd : ((M + 1 : ℕ) : ℤ) ∣ ((M : ℤ) + 1) := dvd_rfl
    rw [ite_eq_left hdvd] at hq
    have hpow : (R : ℂ) ^ ((M : ℤ) + 1) = (R : ℂ) ^ (M + 1) := by norm_cast
    simpa only [zpow_natCast, hpow] using hq
  have hpow0 : δ ^ (M + 1 - 1 - M) = 1 := by simp
  rw [hpow0, one_smul, hlast_q, smul_eq_mul, eq_div_iff hden_ne, inv_mul_eq_div,
    div_mul_eq_mul_div, div_eq_iff hR_sub_ne]
  ring

/-- Single-pole exactness: for a partial fraction with a single prescribed pole $\zeta_0$
($\nu = 1$), any circle radius $R > 0$, and any node count $N > 0$ with $\deg(p) + 2 \le N$, the
$N$-point circular trapezoidal rule recovers the exact residue $c_0$. -/
theorem circleTrapezoidalQuad_partialFractionEval_single_pole (p : ℂ[X]) (ζ c : Fin 1 → ℂ)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (hdeg : p.degree + 2 ≤ ((N : ℕ) : WithBot ℕ)) :
    Complex.circleTrapezoidalQuad (partialFractionEval p ζ c) (ζ 0) R N = c 0 := by
  have hfun : partialFractionEval p ζ c = fun ξ ↦ p.eval ξ + c 0 • (ξ - ζ 0)⁻¹ := by
    ext ξ; simp [partialFractionEval_def, div_eq_mul_inv]
  rw [hfun, Complex.circleTrapezoidalQuad_add,
    circleTrapezoidalQuad_eval_eq_zero_of_degree_add_two_le p (ζ 0) hR hN hdeg, zero_add,
    Complex.circleTrapezoidalQuad_smul]
  have hinv : Complex.circleTrapezoidalQuad (fun ξ ↦ (ξ - ζ 0)⁻¹) (ζ 0) R N = 1 := by
    simpa [zpow_neg_one] using Complex.circleTrapezoidalQuad_sub_zpow (ζ 0) hR hN (-1)
  rw [hinv, smul_eq_mul, mul_one]

/-- Single-pole exactness at $N = d + 2$ quadrature nodes whenever $\deg(p) \le d$. -/
theorem circleTrapezoidalQuad_partialFractionEval_single_pole_of_degree_le (p : ℂ[X]) {d : ℕ}
    (hp : p.degree ≤ ((d : ℕ) : WithBot ℕ)) (ζ c : Fin 1 → ℂ) {R : ℝ} (hR : 0 < R) :
    Complex.circleTrapezoidalQuad (partialFractionEval p ζ c) (ζ 0) R (d + 2) = c 0 := by
  refine circleTrapezoidalQuad_partialFractionEval_single_pole p ζ c hR (by omega) ?_
  calc
    p.degree + 2 ≤ ((d : ℕ) : WithBot ℕ) + 2 := add_le_add hp le_rfl
    _ = ((d + 2 : ℕ) : WithBot ℕ) := rfl

/-- Quantitative geometric aliasing bound for circular trapezoidal residue computation at pole
$\zeta_k$ when all other poles satisfy $R < \|\zeta_j - \zeta_k\|$ and $\deg(p) + 2 \le N$. -/
theorem norm_circleTrapezoidalQuad_partialFractionEval_sub_le (p : ℂ[X]) {ν : ℕ}
    (ζ c : Fin ν → ℂ) (k : Fin ν) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ j : Fin ν, j ≠ k → R < ‖ζ j - ζ k‖) {N : ℕ} (hN : 0 < N)
    (hdeg : p.degree + 2 ≤ ((N : ℕ) : WithBot ℕ)) :
    ‖Complex.circleTrapezoidalQuad (partialFractionEval p ζ c) (ζ k) R N - c k‖ ≤
      ∑ j ∈ Finset.univ.erase k, ‖c j‖ * (R ^ N / (‖ζ j - ζ k‖ ^ N - R ^ N)) := by
  have hfun : partialFractionEval p ζ c = fun ξ ↦
      p.eval ξ + (c k • (ξ - ζ k)⁻¹ +
        ∑ j ∈ Finset.univ.erase k, c j • (ξ - ζ j)⁻¹) := by
    ext ξ
    rw [partialFractionEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp [div_eq_mul_inv]
  have hinv_k : Complex.circleTrapezoidalQuad (fun ξ ↦ (ξ - ζ k)⁻¹) (ζ k) R N = 1 := by
    simpa [zpow_neg_one] using Complex.circleTrapezoidalQuad_sub_zpow (ζ k) hR hN (-1)
  rw [hfun, Complex.circleTrapezoidalQuad_add,
    circleTrapezoidalQuad_eval_eq_zero_of_degree_add_two_le p (ζ k) hR hN hdeg, zero_add,
    Complex.circleTrapezoidalQuad_add, Complex.circleTrapezoidalQuad_smul, hinv_k, smul_eq_mul,
    mul_one, add_sub_cancel_left, Complex.circleTrapezoidalQuad_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hsep_j : R < ‖ζ j - ζ k‖ := hsep j (Finset.ne_of_mem_erase hj)
  rw [Complex.circleTrapezoidalQuad_smul,
    circleTrapezoidalQuad_sub_inv_exterior (ζ k) (ζ j) hR hN hsep_j, smul_eq_mul, norm_mul,
    norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hsub_pos : 0 < ‖ζ j - ζ k‖ ^ N - R ^ N :=
    sub_pos.mpr (pow_lt_pow_left₀ hsep_j hR.le hN.ne')
  refine div_le_div_of_nonneg_left (pow_nonneg hR.le N) hsub_pos ?_
  have htri := norm_add_le ((ζ j - ζ k) ^ N - (R : ℂ) ^ N) ((R : ℂ) ^ N)
  rw [sub_add_cancel, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at htri
  linarith

/-- Convergence of the circular trapezoidal residue rule to $c_k$ as $N \to \infty$ whenever
$0 < R$ and every other pole $\zeta_j$ ($j \ne k$) lies strictly outside the circle
$\|\zeta_j - \zeta_k\| > R$. -/
theorem tendsto_circleTrapezoidalQuad_partialFractionEval (p : ℂ[X]) {ν : ℕ} (ζ c : Fin ν → ℂ)
    (k : Fin ν) {R : ℝ} (hR : 0 < R) (hsep : ∀ j : Fin ν, j ≠ k → R < ‖ζ j - ζ k‖) :
    Tendsto (fun N ↦ Complex.circleTrapezoidalQuad (partialFractionEval p ζ c) (ζ k) R N)
      Filter.atTop (𝓝 (c k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let maj : ℕ → ℝ := fun N ↦
    ∑ j ∈ Finset.univ.erase k,
      ‖c j‖ * ((R / ‖ζ j - ζ k‖) ^ N / (1 - (R / ‖ζ j - ζ k‖) ^ N))
  have hmaj_tendsto : Tendsto maj Filter.atTop (𝓝 0) := by
    suffices Tendsto maj Filter.atTop (𝓝 (∑ _j ∈ Finset.univ.erase k, (0 : ℝ))) by
      simpa using this
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hsep_j : R < ‖ζ j - ζ k‖ := hsep j (Finset.ne_of_mem_erase hj)
    have hd_pos : 0 < ‖ζ j - ζ k‖ := hR.trans hsep_j
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hR.le hd_pos.le)
      ((div_lt_one hd_pos).mpr hsep_j)
    have hdiv := hpow0.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using hdiv.const_mul ‖c j‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_tendsto
  filter_upwards [Filter.eventually_ge_atTop (p.natDegree + 2)] with N hN
  have hN_pos : 0 < N := by omega
  have hdeg : p.degree + 2 ≤ ((N : ℕ) : WithBot ℕ) := by
    calc
      p.degree + 2 ≤ ((p.natDegree : ℕ) : WithBot ℕ) + 2 :=
        add_le_add Polynomial.degree_le_natDegree le_rfl
      _ = ((p.natDegree + 2 : ℕ) : WithBot ℕ) := rfl
      _ ≤ ((N : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr hN
  refine (norm_circleTrapezoidalQuad_partialFractionEval_sub_le p ζ c k hR hsep hN_pos hdeg).trans
    (Finset.sum_le_sum fun j hj ↦ ?_)
  have hsep_j : R < ‖ζ j - ζ k‖ := hsep j (Finset.ne_of_mem_erase hj)
  have hdN_ne : ‖ζ j - ζ k‖ ^ N ≠ 0 := pow_ne_zero N (hR.trans hsep_j).ne'
  refine le_of_eq (congrArg (‖c j‖ * ·) ?_)
  rw [div_pow]
  field_simp [hdN_ne]

end PartialFractionsComplex

/-! ### 3. Universal Circular Trapezoidal Residue Computation at Isolated Simple Poles -/

section UniversalSimplePoleResidue

private lemma tendsto_zero_of_exists_exp_bound {u : ℕ → ℂ} {w : ℂ}
    (h : ∃ C > 0, ∃ c₀ > 0, ∀ N ≥ 1, ‖u N - w‖ ≤ C * Real.exp (-c₀ * (N : ℝ))) :
    Tendsto u Filter.atTop (𝓝 w) := by
  rcases h with ⟨C, _, c₀, hc₀, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp0 : Tendsto (fun N : ℕ ↦ C * Real.exp (-c₀ * (N : ℝ))) Filter.atTop (𝓝 0) := by
    have hlin : Tendsto (fun N : ℕ ↦ c₀ * (N : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc₀
    have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-c₀ * (N : ℝ))) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa only [mul_zero] using hexp.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact hbound N hN

/-- Exponential $O(e^{-c_0 N})$ convergence of the $N$-point circular trapezoidal residue rule on
$\xi \mapsto g(\xi) / (\xi - z_0)$ to $g(z_0)$ whenever $g$ is complex-differentiable on
`Metric.ball z₀ r₂` and $0 < R < r_2$. -/
theorem exists_exp_bound_circleTrapezoidalQuad_div_sub_of_differentiableOn
    {g : ℂ → ℂ} {z₀ : ℂ} {R r₂ : ℝ} (hR : 0 < R) (hRr₂ : R < r₂)
    (hg : DifferentiableOn ℂ g (Metric.ball z₀ r₂)) :
    ∃ C > 0, ∃ c₀ > 0, ∀ N ≥ 1,
      ‖Complex.circleTrapezoidalQuad (fun ξ ↦ g ξ / (ξ - z₀)) z₀ R N - g z₀‖ ≤
        C * Real.exp (-c₀ * (N : ℝ)) := by
  let f : ℂ → ℂ := fun ξ ↦ g ξ / (ξ - z₀)
  have hcauchy : (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ ξ in C(z₀, R), f ξ) = g z₀ := by
    have hint : (∮ ξ in C(z₀, R), g ξ / (ξ - z₀)) = 2 * Real.pi * Complex.I * g z₀ :=
      Complex.circleIntegral_div_sub_of_differentiable_on_off_countable Set.countable_empty
        (Metric.mem_ball_self hR) (hg.continuousOn.mono (Metric.closedBall_subset_ball hRr₂))
        fun z hz ↦ (hg z (Metric.ball_subset_ball hRr₂.le hz.1)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hRr₂.le hz.1))
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [smul_eq_mul, hint, inv_mul_cancel_left₀ h2piI]
  let r₁ : ℝ := R / 2
  let r₂' : ℝ := (R + r₂) / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp [r₁]; linarith
  have hRr₂' : R < r₂' := by dsimp [r₂']; linarith
  have hr₂'r₂ : r₂' < r₂ := by dsimp [r₂']; linarith
  let A : Set ℂ := Metric.closedBall z₀ r₂' \ Metric.ball z₀ r₁
  have hA_diff : DifferentiableOn ℂ f A := by
    intro z hz
    have hz_ball : z ∈ Metric.ball z₀ r₂ := Metric.closedBall_subset_ball hr₂'r₂ hz.1
    have hz_ne : z - z₀ ≠ 0 := by
      intro h0
      have hdist : dist z z₀ = 0 := by rw [dist_eq_norm, h0, norm_zero]
      exact hz.2 (by rw [Metric.mem_ball, hdist]; exact hr₁)
    exact (((hg z hz_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).div
      (differentiableAt_id.sub_const z₀) hz_ne).differentiableWithinAt
  have hfc : ContinuousOn f A := hA_diff.continuousOn
  have hfd : DifferentiableOn ℂ f (Metric.ball z₀ r₂' \ Metric.closedBall z₀ r₁) :=
    hA_diff.mono fun z hz ↦
      ⟨Metric.ball_subset_closedBall hz.1, fun h ↦ hz.2 (Metric.ball_subset_closedBall h)⟩
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall z₀ r₂').diff Metric.isOpen_ball).exists_bound_of_continuousOn hfc
  have hr₁_le_r₂' : r₁ ≤ r₂' := (hr₁R.trans hRr₂').le
  have hM₁ : ∀ z ∈ Metric.sphere z₀ r₁, ‖f z‖ ≤ M := fun z hz ↦
    hM z ⟨Metric.closedBall_subset_closedBall hr₁_le_r₂' (Metric.sphere_subset_closedBall hz),
      by simp [Metric.mem_ball, Metric.mem_sphere.mp hz]⟩
  have hM₂ : ∀ z ∈ Metric.sphere z₀ r₂', ‖f z‖ ≤ M := fun z hz ↦
    hM z ⟨Metric.sphere_subset_closedBall hz,
      by simp [Metric.mem_ball, Metric.mem_sphere.mp hz, hr₁_le_r₂']⟩
  obtain ⟨C, hC, c₀, hc₀, hbound⟩ :=
    Complex.exists_exp_bound_circleTrapezoidalQuad_sub_integral hr₁ hr₁R hRr₂' hfc hfd hM₁ hM₂
  refine ⟨C, hC, c₀, hc₀, fun N hN ↦ ?_⟩
  simpa only [hcauchy] using hbound N hN

/-- Convergence as $N \to \infty$ of the circular trapezoidal residue rule on
$\xi \mapsto g(\xi) / (\xi - z_0)$ to $g(z_0)$ whenever $g$ is complex-differentiable on
`Metric.ball z₀ r₂` and $0 < R < r_2$. -/
theorem tendsto_circleTrapezoidalQuad_div_sub_of_differentiableOn
    {g : ℂ → ℂ} {z₀ : ℂ} {R r₂ : ℝ} (hR : 0 < R) (hRr₂ : R < r₂)
    (hg : DifferentiableOn ℂ g (Metric.ball z₀ r₂)) :
    Tendsto (fun N ↦ Complex.circleTrapezoidalQuad (fun ξ ↦ g ξ / (ξ - z₀)) z₀ R N)
      Filter.atTop (𝓝 (g z₀)) :=
  tendsto_zero_of_exists_exp_bound
    (exists_exp_bound_circleTrapezoidalQuad_div_sub_of_differentiableOn hR hRr₂ hg)

/-- Universal simple-pole residue convergence for rational polynomial quotients: if $z_0$ is a
simple root of $Q \in \mathbb{C}[X]$ ($Q(z_0) = 0$ and $Q'(z_0) \ne 0$), $0 < R < r_2$, and $Q$
has no other zeros in `Metric.ball z₀ r₂`, then the $N$-point circular trapezoidal rule on
$\xi \mapsto P(\xi) / Q(\xi)$ converges to $P(z_0) / Q'(z_0)$ at rate $O(e^{-c_0 N})$. -/
theorem exists_exp_bound_circleTrapezoidalQuad_poly_div_simple_pole
    (P Q : ℂ[X]) {z₀ : ℂ} {R r₂ : ℝ}
    (hroot : Q.IsRoot z₀) (hderiv : Q.derivative.eval z₀ ≠ 0)
    (hR : 0 < R) (hRr₂ : R < r₂)
    (hno_other : ∀ ξ ∈ Metric.ball z₀ r₂, ξ ≠ z₀ → Q.eval ξ ≠ 0) :
    ∃ C > 0, ∃ c₀ > 0, ∀ N ≥ 1,
      ‖Complex.circleTrapezoidalQuad (fun ξ ↦ P.eval ξ / Q.eval ξ) z₀ R N -
          P.eval z₀ / Q.derivative.eval z₀‖ ≤
        C * Real.exp (-c₀ * (N : ℝ)) := by
  let Q₁ : ℂ[X] := Q /ₘ (Polynomial.X - Polynomial.C z₀)
  have hQ_eq : (Polynomial.X - Polynomial.C z₀) * Q₁ = Q :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hQ₁_z₀ : Q₁.eval z₀ = Q.derivative.eval z₀ := by
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval z₀) hQ_eq
    simpa [Polynomial.derivative_mul] using hd
  have hQ_eval : ∀ ξ : ℂ, Q.eval ξ = (ξ - z₀) * Q₁.eval ξ := fun ξ ↦ by
    have he := congrArg (Polynomial.eval ξ) hQ_eq.symm
    simpa using he
  have hQ₁_ne : ∀ ξ ∈ Metric.ball z₀ r₂, Q₁.eval ξ ≠ 0 := by
    intro ξ hξ
    rcases eq_or_ne ξ z₀ with rfl | hne
    · rwa [hQ₁_z₀]
    · exact right_ne_zero_of_mul (hQ_eval ξ ▸ hno_other ξ hξ hne)
  let g : ℂ → ℂ := fun ξ ↦ P.eval ξ / Q₁.eval ξ
  have hg : DifferentiableOn ℂ g (Metric.ball z₀ r₂) := fun ξ hξ ↦
    (P.differentiableAt.div Q₁.differentiableAt (hQ₁_ne ξ hξ)).differentiableWithinAt
  have hfun_eq : (fun ξ : ℂ ↦ P.eval ξ / Q.eval ξ) = fun ξ : ℂ ↦ g ξ / (ξ - z₀) := by
    ext ξ
    simp only [g, div_div, mul_comm (Q₁.eval ξ), ← hQ_eval ξ]
  have hgz₀ : g z₀ = P.eval z₀ / Q.derivative.eval z₀ := by
    dsimp only [g]
    rw [hQ₁_z₀]
  rw [hfun_eq, ← hgz₀]
  exact exists_exp_bound_circleTrapezoidalQuad_div_sub_of_differentiableOn hR hRr₂ hg

/-- Limit as $N \to \infty$ of the circular trapezoidal residue rule on a rational polynomial
quotient $\xi \mapsto P(\xi) / Q(\xi)$ around an isolated simple root $z_0$ of $Q$. -/
theorem tendsto_circleTrapezoidalQuad_poly_div_simple_pole
    (P Q : ℂ[X]) {z₀ : ℂ} {R r₂ : ℝ}
    (hroot : Q.IsRoot z₀) (hderiv : Q.derivative.eval z₀ ≠ 0)
    (hR : 0 < R) (hRr₂ : R < r₂)
    (hno_other : ∀ ξ ∈ Metric.ball z₀ r₂, ξ ≠ z₀ → Q.eval ξ ≠ 0) :
    Tendsto (fun N ↦ Complex.circleTrapezoidalQuad (fun ξ ↦ P.eval ξ / Q.eval ξ) z₀ R N)
      Filter.atTop (𝓝 (P.eval z₀ / Q.derivative.eval z₀)) :=
  tendsto_zero_of_exists_exp_bound
    (exists_exp_bound_circleTrapezoidalQuad_poly_div_simple_pole P Q hroot hderiv hR hRr₂
      hno_other)

/-- Universal simple-pole residue convergence on `RatFunc ℂ`: if $z_0$ is an isolated simple zero
of `r.denom` in `Metric.ball z₀ r₂` ($0 < R < r_2$), then the circular trapezoidal rule applied to
`RatFunc.eval (RingHom.id ℂ) · r` converges at rate $O(e^{-c_0 N})$ to
`r.num.eval z₀ / r.denom.derivative.eval z₀`. -/
theorem exists_exp_bound_circleTrapezoidalQuad_ratFunc_eval_simple_pole
    (r : RatFunc ℂ) {z₀ : ℂ} {R r₂ : ℝ}
    (hroot : r.denom.IsRoot z₀) (hderiv : r.denom.derivative.eval z₀ ≠ 0)
    (hR : 0 < R) (hRr₂ : R < r₂)
    (hno_other : ∀ ξ ∈ Metric.ball z₀ r₂, ξ ≠ z₀ → r.denom.eval ξ ≠ 0) :
    ∃ C > 0, ∃ c₀ > 0, ∀ N ≥ 1,
      ‖Complex.circleTrapezoidalQuad (fun ξ ↦ RatFunc.eval (RingHom.id ℂ) ξ r) z₀ R N -
          r.num.eval z₀ / r.denom.derivative.eval z₀‖ ≤
        C * Real.exp (-c₀ * (N : ℝ)) := by
  have heval : (fun ξ : ℂ ↦ RatFunc.eval (RingHom.id ℂ) ξ r) =
      fun ξ : ℂ ↦ r.num.eval ξ / r.denom.eval ξ := by
    ext ξ; simp [RatFunc.eval]
  rw [heval]
  exact exists_exp_bound_circleTrapezoidalQuad_poly_div_simple_pole r.num r.denom hroot hderiv hR
    hRr₂ hno_other

/-- Limit as $N \to \infty$ of the circular trapezoidal residue rule applied to
`RatFunc.eval (RingHom.id ℂ) · r` around an isolated simple pole $z_0$ of `r : RatFunc ℂ`. -/
theorem tendsto_circleTrapezoidalQuad_ratFunc_eval_simple_pole
    (r : RatFunc ℂ) {z₀ : ℂ} {R r₂ : ℝ}
    (hroot : r.denom.IsRoot z₀) (hderiv : r.denom.derivative.eval z₀ ≠ 0)
    (hR : 0 < R) (hRr₂ : R < r₂)
    (hno_other : ∀ ξ ∈ Metric.ball z₀ r₂, ξ ≠ z₀ → r.denom.eval ξ ≠ 0) :
    Tendsto (fun N ↦ Complex.circleTrapezoidalQuad
        (fun ξ ↦ RatFunc.eval (RingHom.id ℂ) ξ r) z₀ R N)
      Filter.atTop (𝓝 (r.num.eval z₀ / r.denom.derivative.eval z₀)) :=
  tendsto_zero_of_exists_exp_bound
    (exists_exp_bound_circleTrapezoidalQuad_ratFunc_eval_simple_pole r hroot hderiv hR hRr₂
      hno_other)

end UniversalSimplePoleResidue

end Papers.arxiv_2512_06140

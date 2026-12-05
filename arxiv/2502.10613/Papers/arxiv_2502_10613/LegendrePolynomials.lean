module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Papers.arxiv_2502_10613.Setup

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Example: Legendre Polynomial Approximation on `(-1, 1)` and Bernstein Growth

Formalizes Section 2.3 and Bernstein's exterior polynomial growth lemma
(used in Section 4.1) from Ben Adcock, *Function recovery and optimal
sampling in the presence of nonuniform evaluation costs* (`arXiv:2502.10613`), under standard Lean
axioms:

1. **Main example domain and polynomial space**: `TauCeti.Probability.uniformMeasure (-1) 1` on
   `ℝ`, equivalence of integrals over `Set.Ioo (-1 : ℝ) 1` and `Set.Ioc (-1 : ℝ) 1`, and the
   `n`-dimensional polynomial approximation space `polyApproxSpace n hn` (`\bbP_{n-1}`) for
   `1 ≤ n`.
2. **Orthonormal Legendre basis and Christoffel bounds**: `orthonormalLegendreFun` (`\phi_i`),
   `orthonormalLegendreBasis`, the endpoint maximum `\eqref{leg-poly-max}`, the interior envelope
   bound `\eqref{envelope}`, and the Christoffel function upper bounds `\eqref{Christoffel-UB}`.
3. **Chebyshev (arcsine) equilibrium measure**: `chebyshevArcsineDensity` and
   `chebyshevArcsineMeasure` (`\eqref{arcsine-meas}`), proved to be a probability measure on `ℝ`.
4. **Bernstein's exterior polynomial growth lemma**: sharp exterior growth bound
   `‖p(y)‖ ≤ M * ρ ^ d` for `|y| ≤ (ρ + ρ⁻¹) / 2` (`ρ > 1`) via Lagrange interpolation at
   Chebyshev extrema.

## Main declarations

* `Papers.arxiv_2502_10613.integral_uniformMeasure_eq_half_setIntegral_Ioo`,
  `Papers.arxiv_2502_10613.polyApproxSpace`, `Papers.arxiv_2502_10613.polyApproxSpace_dim`.
* `Papers.arxiv_2502_10613.orthonormalLegendreFun`,
  `Papers.arxiv_2502_10613.orthonormalLegendreBasis`,
  `Papers.arxiv_2502_10613.abs_orthonormalLegendreFun_le_one_eval`,
  `Papers.arxiv_2502_10613.abs_orthonormalLegendreFun_le_envelope`,
  `Papers.arxiv_2502_10613.christoffelFun_polyApproxSpace_le_min`,
  `Papers.arxiv_2502_10613.christoffelFun_polyApproxSpace_one`.
* `Papers.arxiv_2502_10613.chebyshevArcsineDensity`,
  `Papers.arxiv_2502_10613.integral_chebyshevArcsineDensity`,
  `Papers.arxiv_2502_10613.chebyshevArcsineMeasure`.
* `Papers.arxiv_2502_10613.norm_eval_le_mul_rpow_of_le_half_add_inv`,
  `Papers.arxiv_2502_10613.abs_eval_le_mul_rpow_of_le_half_add_inv`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 2.3 (`\label{ss:main-examp}`, `\eqref{leg-poly-max}`, `\eqref{envelope}`,
    `\eqref{Christoffel-UB}`, `\eqref{arcsine-meas}`): `polyApproxSpace`,
    `orthonormalLegendreFun`, `orthonormalLegendreBasis`,
    `abs_orthonormalLegendreFun_le_one_eval`, `abs_orthonormalLegendreFun_le_envelope`,
    `christoffelFun_polyApproxSpace_le_min`, `christoffelFun_polyApproxSpace_one`,
    `chebyshevArcsineDensity`, `chebyshevArcsineMeasure`.
  - Section 4.1 (Bernstein polynomial growth step in `\label{lem:Remez}`):
    `norm_eval_le_mul_rpow_of_le_half_add_inv`, `abs_eval_le_mul_rpow_of_le_half_add_inv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace Polynomial

namespace Polynomial
export PaperLib.Polynomial (legendre)
end Polynomial

namespace Papers.arxiv_2502_10613

/-! ### 1. Main Example Domain and Polynomial Approximation Subspace -/

section MainExampleSpace

local instance instIsProbabilityMeasureUniformNegOneOne :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)

/-- `TauCeti.Probability.uniformMeasure (-1) 1` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformMeasure_neg_one_one :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  instIsProbabilityMeasureUniformNegOneOne

/-- Integrating against `uniformMeasure (-1) 1` equals `(1 / 2) • ∫ x in Set.Ioo (-1) 1, g x`
(since endpoints have Lebesgue measure zero, `Set.Ioc (-1) 1` and `Set.Ioo (-1) 1` agree). -/
theorem integral_uniformMeasure_eq_half_setIntegral_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂uniformMeasure (-1) 1 = (1 / 2 : ℝ) • ∫ x in Set.Ioo (-1 : ℝ) 1, g x := by
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  norm_num

/-- Real-valued specialization of `integral_uniformMeasure_eq_half_setIntegral_Ioo`. -/
theorem integral_uniformMeasure_real_eq_half_setIntegral_Ioo (g : ℝ → ℝ) :
    ∫ x, g x ∂uniformMeasure (-1) 1 = (1 / 2 : ℝ) * ∫ x in Set.Ioo (-1 : ℝ) 1, g x := by
  simpa [smul_eq_mul] using integral_uniformMeasure_eq_half_setIntegral_Ioo g

/-- Evaluation linear map from `Polynomial.degreeLE ℂ (n - 1)` to functions `ℝ → ℂ`. -/
def polyEvalLinear (n : ℕ) : Polynomial.degreeLE ℂ ((n - 1 : ℕ)) →ₗ[ℂ] (ℝ → ℂ) where
  toFun p x := p.1.eval (x : ℂ)
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- Pointwise evaluation formula for `polyEvalLinear`. -/
@[simp, grind =]
lemma polyEvalLinear_apply (n : ℕ) (p : Polynomial.degreeLE ℂ ((n - 1 : ℕ))) (x : ℝ) :
    polyEvalLinear n p x = p.1.eval (x : ℂ) := rfl

/-- Evaluation on `ℝ` is injective on `Polynomial.degreeLE ℂ (n - 1)`. -/
theorem polyEvalLinear_injective (n : ℕ) : Function.Injective (polyEvalLinear n) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hzero : ∀ x : ℝ, p.1.eval (x : ℂ) = 0 := fun x ↦ congr_fun hp x
  have hp0 : p.1 = 0 := by
    by_contra hne
    have hfin : (Set.range (Complex.ofReal : ℝ → ℂ)).Finite := by
      refine (p.1.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨x, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hzero x
    rw [← Set.image_univ] at hfin
    exact Set.infinite_univ (hfin.of_finite_image Complex.ofReal_injective.injOn)
  exact Subtype.ext hp0

private lemma poly_memLp_two_uniformMeasure (p : ℂ[X]) :
    MemLp (fun x : ℝ ↦ p.eval (x : ℂ)) 2 (uniformMeasure (-1) 1) := by
  have hcont : Continuous fun x : ℝ ↦ p.eval (x : ℂ) :=
    p.continuous.comp Complex.continuous_ofReal
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hmem_Ioc : MemLp (fun x : ℝ ↦ p.eval (x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Set.Ioc_subset_Icc_self hx)
  rw [uniformMeasure_eq_smul]
  exact hmem_Ioc.smul_measure (by simp)

private lemma poly_eq_zero_of_ae_uniformMeasure (p : ℂ[X])
    (hae : (fun x : ℝ ↦ p.eval (x : ℂ)) =ᵐ[uniformMeasure (-1) 1] 0) :
    (fun x : ℝ ↦ p.eval (x : ℂ)) = 0 := by
  have hcont : Continuous fun x : ℝ ↦ p.eval (x : ℂ) :=
    p.continuous.comp Complex.continuous_ofReal
  let U : Set ℝ := {x : ℝ | p.eval (x : ℂ) ≠ 0} ∩ Set.Ioo (-1 : ℝ) 1
  have hU_open : IsOpen U :=
    (isOpen_ne_fun hcont continuous_const).inter isOpen_Ioo
  have hmeas_zero : uniformMeasure (-1) 1 {x : ℝ | p.eval (x : ℂ) ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hae
  rw [uniformMeasure_apply] at hmeas_zero
  have hpos : (ENNReal.ofReal ((1 : ℝ) - -1))⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.ofReal_ne_top
  have hvol_Ioc : volume ({x : ℝ | p.eval (x : ℂ) ≠ 0} ∩ Set.Ioc (-1 : ℝ) 1) = 0 :=
    (mul_eq_zero.mp hmeas_zero).resolve_left hpos
  have hvol_U : volume U ≤ 0 :=
    (measure_mono (Set.inter_subset_inter_right {x : ℝ | p.eval (x : ℂ) ≠ 0}
      Set.Ioo_subset_Ioc_self)).trans hvol_Ioc.le
  have hU_empty : U = ∅ :=
    (hU_open.measure_eq_zero_iff (μ := volume)).mp (nonpos_iff_eq_zero.mp hvol_U)
  have hIoo_zero : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval (x : ℂ) = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ U := ⟨hne, hx⟩
    rw [hU_empty] at hmem
    exact hmem
  have hp0 : p = 0 := by
    by_contra hne
    have hfin : ((Complex.ofReal : ℝ → ℂ) '' Set.Ioo (-1 : ℝ) 1).Finite := by
      refine (p.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hIoo_zero x hx
    exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1))
      (hfin.of_finite_image Complex.ofReal_injective.injOn)
  ext x
  simp [hp0]

/-- The polynomial approximation space `\𝒫 = \bbP_{n-1}` of complex polynomials of degree less
than `n` (`1 ≤ n`) on `(-1, 1)` equipped with the uniform probability measure. -/
def polyApproxSpace (n : ℕ) (_hn : 1 ≤ n) : ApproxSpace ℝ (uniformMeasure (-1) 1) where
  carrier := LinearMap.range (polyEvalLinear n)
  memLp_two := by
    rintro _ ⟨p, rfl⟩
    exact poly_memLp_two_uniformMeasure p.1
  ae_injective := by
    rintro _ ⟨p, rfl⟩ hae
    exact poly_eq_zero_of_ae_uniformMeasure p.1 hae
  finiteDimensional := by
    have _ : FiniteDimensional ℂ (Polynomial.degreeLE ℂ ((n - 1 : ℕ))) :=
      Module.Finite.of_basis (Polynomial.Chebyshev.chebyshevBasisDegreeLE ℂ (n - 1))
    exact LinearEquiv.finiteDimensional
      (LinearEquiv.ofInjective (polyEvalLinear n) (polyEvalLinear_injective n))
  one_mem := by
    have h1 : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ ((n - 1 : ℕ)) := by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
    refine ⟨⟨1, h1⟩, ?_⟩
    ext x
    simp

/-- Membership characterization for `(polyApproxSpace n hn).carrier`. -/
theorem mem_polyApproxSpace_carrier_iff (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℂ) :
    f ∈ (polyApproxSpace n hn).carrier ↔
      ∃ p ∈ Polynomial.degreeLE ℂ ((n - 1 : ℕ)), ∀ x : ℝ, f x = p.eval (x : ℂ) := by
  change f ∈ LinearMap.range (polyEvalLinear n) ↔ _
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, hp, fun _ ↦ rfl⟩
  · rintro ⟨p, hp, hf⟩
    exact ⟨⟨p, hp⟩, funext fun x ↦ (hf x).symm⟩

/-- Every element of `(polyApproxSpace n hn).carrier` is continuous. -/
theorem continuous_of_mem_polyApproxSpace (n : ℕ) (hn : 1 ≤ n) {f : ℝ → ℂ}
    (hf : f ∈ (polyApproxSpace n hn).carrier) : Continuous f := by
  rcases (mem_polyApproxSpace_carrier_iff n hn f).mp hf with ⟨p, _, hfeq⟩
  have hfun : f = fun x : ℝ ↦ p.eval (x : ℂ) := funext hfeq
  rw [hfun]
  exact p.continuous.comp Complex.continuous_ofReal

/-- Every element of `(polyApproxSpace n hn).carrier` is Borel measurable. -/
theorem measurable_of_mem_polyApproxSpace (n : ℕ) (hn : 1 ≤ n) {f : ℝ → ℂ}
    (hf : f ∈ (polyApproxSpace n hn).carrier) : Measurable f :=
  (continuous_of_mem_polyApproxSpace n hn hf).measurable

/-- The dimension of `polyApproxSpace n hn` equals `n`. -/
theorem polyApproxSpace_dim (n : ℕ) (hn : 1 ≤ n) : (polyApproxSpace n hn).dim = n := by
  change Module.finrank ℂ (LinearMap.range (polyEvalLinear n)) = n
  rw [LinearEquiv.finrank_eq
      (LinearEquiv.ofInjective (polyEvalLinear n) (polyEvalLinear_injective n)).symm,
    Module.finrank_eq_card_basis (Polynomial.Chebyshev.chebyshevBasisDegreeLE ℂ (n - 1)),
    Fintype.card_fin]
  omega

end MainExampleSpace

/-! ### 2. Orthonormal Legendre Basis and Christoffel Function Bounds -/

section LegendreBasisAndChristoffel

/-- The `k`-th orthonormal Legendre polynomial on `(-1, 1)` (`k = 0, 1, ...`, corresponding to
`\phi_{k+1}` in Section 2.3): `ϕ_k(x) = √(2k + 1) * P_k(x)`. -/
def orthonormalLegendreFun (k : ℕ) (x : ℝ) : ℝ :=
  Polynomial.probLegendreFun (-1) 1 k x

/-- Definitional unfolding of `orthonormalLegendreFun`. -/
lemma orthonormalLegendreFun_def (k : ℕ) (x : ℝ) :
    orthonormalLegendreFun k x = Polynomial.probLegendreFun (-1) 1 k x := rfl

/-- Expression of `orthonormalLegendreFun k x` via `Polynomial.legendre k`. -/
theorem orthonormalLegendreFun_eq_sqrt_mul_aeval_legendre (k : ℕ) (x : ℝ) :
    orthonormalLegendreFun k x =
      Real.sqrt (2 * k + 1 : ℝ) * Polynomial.aeval x (Polynomial.legendre k) := by
  rw [orthonormalLegendreFun_def, Polynomial.probLegendreFun_symm_eq 1 k x, div_one]

/-- Expression of `orthonormalLegendreFun k x` via `Polynomial.jacobiPoly ℝ 0 0 k`. -/
theorem orthonormalLegendreFun_eq_sqrt_mul_eval_jacobiPoly (k : ℕ) (x : ℝ) :
    orthonormalLegendreFun k x =
      Real.sqrt (2 * k + 1 : ℝ) * (Polynomial.jacobiPoly ℝ 0 0 k).eval x := by
  rw [orthonormalLegendreFun_eq_sqrt_mul_aeval_legendre,
    Polynomial.aeval_legendre_eq_eval_jacobiPoly]

private lemma gegenbauerPoly_half_eq_jacobiPoly_zero (k : ℕ) :
    Polynomial.gegenbauerPoly ℝ (1 / 2) k = Polynomial.jacobiPoly ℝ 0 0 k := by
  have h := Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 1 / 2) k
  have h1 : (k : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (k : ℝ) := by ring
  have h2 : (k : ℝ) + (1 / 2 : ℝ) - 1 / 2 = (k : ℝ) := by ring
  rw [h1, h2, show (1 / 2 : ℝ) - 1 / 2 = 0 by ring, _root_.Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one, div_one, Polynomial.C_1, one_mul] at h
  exact h

/-- Endpoint value of `orthonormalLegendreFun k` at `x = 1` (`\eqref{leg-poly-max}`):
`ϕ_k(1) = √(2k + 1)`. -/
theorem orthonormalLegendreFun_one (k : ℕ) :
    orthonormalLegendreFun k 1 = Real.sqrt (2 * k + 1 : ℝ) := by
  rw [orthonormalLegendreFun_eq_sqrt_mul_eval_jacobiPoly, Polynomial.eval_one_jacobiPoly,
    zero_add, _root_.Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]

/-- Pointwise bound on `[-1, 1]` (`\eqref{leg-poly-max}`):
`|ϕ_k(x)| ≤ ϕ_k(1)` for all `x ∈ [-1, 1]`. -/
theorem abs_orthonormalLegendreFun_le_one_eval (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |orthonormalLegendreFun k x| ≤ orthonormalLegendreFun k 1 := by
  rw [orthonormalLegendreFun_eq_sqrt_mul_eval_jacobiPoly, orthonormalLegendreFun_one,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← gegenbauerPoly_half_eq_jacobiPoly_zero k]
  have hle := Polynomial.abs_gegenbauerPoly_eval_le_eval_one
    (by norm_num : (0 : ℝ) < 1 / 2) k hx
  rw [gegenbauerPoly_half_eq_jacobiPoly_zero k] at hle ⊢
  rw [Polynomial.eval_one_jacobiPoly, zero_add, _root_.Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one] at hle
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hle

/-- Pointwise bound `|ϕ_k(x)| ≤ √(2k + 1)` on `[-1, 1]` (`\eqref{leg-poly-max}`). -/
theorem abs_orthonormalLegendreFun_le_sqrt (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |orthonormalLegendreFun k x| ≤ Real.sqrt (2 * k + 1 : ℝ) :=
  (abs_orthonormalLegendreFun_le_one_eval k hx).trans_eq (orthonormalLegendreFun_one k)

/-- Interior envelope bound (`\eqref{envelope}`): for all `x ∈ (-1, 1)` and `k : ℕ`,
`|ϕ_k(x)| ≤ √2 / (√(π / 2) * (1 - x²)^(1/4))`. -/
theorem abs_orthonormalLegendreFun_le_envelope (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |orthonormalLegendreFun k x| ≤
      Real.sqrt 2 / (Real.sqrt (Real.pi / 2) * (1 - x ^ 2) ^ (1 / 4 : ℝ)) := by
  set θ : ℝ := Real.arccos x
  have hθ : θ ∈ Set.Ioo 0 Real.pi := ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1.le hx.2.le
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsin_eq : Real.sin θ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hbern := Polynomial.sin_rpow_half_mul_abs_legendre_le k (Set.Ioo_subset_Icc_self hθ)
  rw [hcos] at hbern
  have hsin_rpow : Real.sin θ ^ (1 / 2 : ℝ) = (1 - x ^ 2) ^ (1 / 4 : ℝ) := by
    rw [hsin_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul h1x.le]
    norm_num
  have h2k : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hk_half : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern (Real.sqrt_nonneg (2 * (k : ℝ) + 1))
  have hscale : Real.sqrt (2 * (k : ℝ) + 1) *
      (Real.sqrt (2 / Real.pi) * ((k : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ)) =
      Real.sqrt 2 / Real.sqrt (Real.pi / 2) := by
    have hsplit : 2 * (k : ℝ) + 1 = 2 * ((k : ℝ) + 1 / 2) := by ring
    rw [hsplit, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ((k : ℝ) + 1 / 2),
      Real.sqrt_div zero_le_two, Real.sqrt_div Real.pi_pos.le]
    have hcancel : ((k : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hk_half]
      norm_num
    calc Real.sqrt 2 * ((k : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) *
          (Real.sqrt 2 / Real.sqrt Real.pi * ((k : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ))
        = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt Real.pi *
            (((k : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) * ((k : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ)) := by ring
      _ = 2 / Real.sqrt Real.pi * 1 := by rw [Real.mul_self_sqrt zero_le_two, hcancel]
      _ = Real.sqrt 2 / (Real.sqrt Real.pi / Real.sqrt 2) := by
            field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne',
              (Real.sqrt_pos.mpr Real.pi_pos).ne']
            rw [Real.sq_sqrt zero_le_two]
  rw [orthonormalLegendreFun_eq_sqrt_mul_eval_jacobiPoly, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hden_pos : 0 < (1 - x ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1x _
  rw [le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) hden_pos)]
  calc Real.sqrt (2 * (k : ℝ) + 1) * |(Polynomial.jacobiPoly ℝ 0 0 k).eval x| *
        (Real.sqrt (Real.pi / 2) * (1 - x ^ 2) ^ (1 / 4 : ℝ))
      = Real.sqrt (Real.pi / 2) *
          (Real.sqrt (2 * (k : ℝ) + 1) *
            (Real.sin θ ^ (1 / 2 : ℝ) * |(Polynomial.jacobiPoly ℝ 0 0 k).eval x|)) := by
          rw [hsin_rpow]; ring
    _ ≤ Real.sqrt (Real.pi / 2) * (Real.sqrt 2 / Real.sqrt (Real.pi / 2)) := by
          gcongr
          exact hmul.trans_eq hscale
    _ = Real.sqrt 2 :=
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp

/-- Complex-valued `k`-th orthonormal Legendre polynomial in `ℂ[X]`. -/
def orthonormalLegendreComplexPoly (k : ℕ) : ℂ[X] :=
  Polynomial.C (Real.sqrt (2 * k + 1 : ℝ) : ℂ) *
    (Polynomial.jacobiPoly ℝ 0 0 k).map (algebraMap ℝ ℂ)

/-- Degree bound showing `orthonormalLegendreComplexPoly k ∈ Polynomial.degreeLE ℂ (n - 1)` for
`k < n`. -/
theorem orthonormalLegendreComplexPoly_mem_degreeLE {n k : ℕ} (hk : k < n) :
    orthonormalLegendreComplexPoly k ∈ Polynomial.degreeLE ℂ ((n - 1 : ℕ)) := by
  rw [Polynomial.mem_degreeLE]
  have hdeg : (orthonormalLegendreComplexPoly k).degree ≤ (k : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hmap : ((Polynomial.jacobiPoly ℝ 0 0 k).map (algebraMap ℝ ℂ)).degree ≤ (k : WithBot ℕ) :=
      (Polynomial.degree_map_le).trans (Polynomial.degree_jacobiPoly_le ℝ 0 0 k)
    simpa using add_le_add Polynomial.degree_C_le hmap
  have hkn : k ≤ n - 1 := by omega
  exact hdeg.trans (WithBot.coe_le_coe.mpr hkn)

/-- Real-argument evaluation of `orthonormalLegendreComplexPoly k` agrees with
`(orthonormalLegendreFun k x : ℂ)`. -/
theorem orthonormalLegendreComplexPoly_eval_ofReal (k : ℕ) (x : ℝ) :
    (orthonormalLegendreComplexPoly k).eval (x : ℂ) = (orthonormalLegendreFun k x : ℂ) := by
  rw [orthonormalLegendreComplexPoly, Polynomial.eval_mul, Polynomial.eval_C,
    eval_map_ofReal, orthonormalLegendreFun_eq_sqrt_mul_eval_jacobiPoly, Complex.ofReal_mul]

/-- Complex-valued `k`-th orthonormal Legendre polynomial as an element of
`(polyApproxSpace n hn).carrier`. -/
def orthonormalLegendreCarrier (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (polyApproxSpace n hn).carrier :=
  ⟨fun x : ℝ ↦ (orthonormalLegendreFun i.1 x : ℂ),
    ⟨⟨orthonormalLegendreComplexPoly i.1, orthonormalLegendreComplexPoly_mem_degreeLE i.2⟩,
      funext fun x ↦ orthonormalLegendreComplexPoly_eval_ofReal i.1 x⟩⟩

/-- Pointwise evaluation of `orthonormalLegendreCarrier`. -/
@[simp, grind =]
lemma orthonormalLegendreCarrier_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (x : ℝ) :
    (orthonormalLegendreCarrier n hn i).1 x = (orthonormalLegendreFun i.1 x : ℂ) := rfl

/-- The `i`-th orthonormal Legendre polynomial embedded in `(polyApproxSpace n hn).lpSubmodule`. -/
def orthonormalLegendreLp (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (polyApproxSpace n hn).lpSubmodule :=
  ⟨(polyApproxSpace n hn).toLp (orthonormalLegendreCarrier n hn i),
    ⟨orthonormalLegendreCarrier n hn i, rfl⟩⟩

/-- Orthonormality of `orthonormalLegendreLp n hn` in `(polyApproxSpace n hn).lpSubmodule`. -/
theorem orthonormal_orthonormalLegendreLp (n : ℕ) (hn : 1 ≤ n) :
    Orthonormal ℂ (orthonormalLegendreLp n hn) := by
  have hinner : ∀ i j : Fin n,
      ⟪orthonormalLegendreLp n hn i, orthonormalLegendreLp n hn j⟫_ℂ =
        if i = j then 1 else 0 := by
    intro i j
    change ⟪(polyApproxSpace n hn).toLp (orthonormalLegendreCarrier n hn i),
      (polyApproxSpace n hn).toLp (orthonormalLegendreCarrier n hn j)⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : ℝ ↦
        ⟪((polyApproxSpace n hn).toLp (orthonormalLegendreCarrier n hn i)) x,
          ((polyApproxSpace n hn).toLp (orthonormalLegendreCarrier n hn j)) x⟫_ℂ) =ᵐ[
            uniformMeasure (-1) 1]
        fun x : ℝ ↦ ((orthonormalLegendreFun i.1 x * orthonormalLegendreFun j.1 x : ℝ) : ℂ) := by
      have hi := ((polyApproxSpace n hn).memLp_two _
        (orthonormalLegendreCarrier n hn i).2).coeFn_toLp
      have hj := ((polyApproxSpace n hn).memLp_two _
        (orthonormalLegendreCarrier n hn j).2).coeFn_toLp
      filter_upwards [hi, hj] with x hxi hxj
      change ⟪(((polyApproxSpace n hn).memLp_two _ (orthonormalLegendreCarrier n hn i).2).toLp _) x,
        (((polyApproxSpace n hn).memLp_two _ (orthonormalLegendreCarrier n hn j).2).toLp _) x⟫_ℂ = _
      rw [hxi, hxj, orthonormalLegendreCarrier_apply, orthonormalLegendreCarrier_apply,
        RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    rw [integral_congr_ae hae, integral_complex_ofReal]
    simp only [orthonormalLegendreFun_def]
    rw [Polynomial.integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1) i.1 j.1]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      simp [hij, hval]
  rw [orthonormal_iff_ite]
  exact hinner

/-- Orthonormal basis constructor from an orthonormal family of length `n = finrank ℂ E`. -/
def mkOrthonormalBasisFin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (hn : 1 ≤ n) (v : Fin n → E)
    (hv : Orthonormal ℂ v) (hdim : Module.finrank ℂ E = n) :
    OrthonormalBasis (Fin n) ℂ E :=
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (basisOfLinearIndependentOfCardEqFinrank (b := v) hv.linearIndependent
    (by rw [Fintype.card_fin, hdim])).toOrthonormalBasis
    (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])

/-- Evaluating `mkOrthonormalBasisFin` at `i` returns `v i`. -/
@[simp]
theorem mkOrthonormalBasisFin_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {n : ℕ} (hn : 1 ≤ n) (v : Fin n → E)
    (hv : Orthonormal ℂ v) (hdim : Module.finrank ℂ E = n) (i : Fin n) :
    mkOrthonormalBasisFin hn v hv hdim i = v i := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold mkOrthonormalBasisFin
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The orthonormal Legendre polynomial basis of `(polyApproxSpace n hn).lpSubmodule`
(Section 2.3). -/
def orthonormalLegendreBasis (n : ℕ) (hn : 1 ≤ n) :
    OrthonormalBasis (Fin n) ℂ (polyApproxSpace n hn).lpSubmodule :=
  mkOrthonormalBasisFin hn (orthonormalLegendreLp n hn)
    (orthonormal_orthonormalLegendreLp n hn)
    ((polyApproxSpace n hn).finrank_lpSubmodule.trans (polyApproxSpace_dim n hn))

/-- Evaluating `orthonormalLegendreBasis n hn` at `i` gives `orthonormalLegendreLp n hn i`. -/
@[simp]
theorem orthonormalLegendreBasis_apply (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    orthonormalLegendreBasis n hn i = orthonormalLegendreLp n hn i := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold orthonormalLegendreBasis mkOrthonormalBasisFin
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Pulling back `orthonormalLegendreBasis n hn i` via `lpSubmoduleEquiv` recovers
`orthonormalLegendreCarrier n hn i`. -/
theorem lpSubmoduleEquiv_orthonormalLegendreBasis (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (polyApproxSpace n hn).lpSubmoduleEquiv (orthonormalLegendreBasis n hn i) =
      orthonormalLegendreCarrier n hn i := by
  apply (polyApproxSpace n hn).toLp_injective
  rw [ApproxSpace.toLp_lpSubmoduleEquiv, orthonormalLegendreBasis_apply]
  rfl

/-- Explicit expansion of the Christoffel function of `polyApproxSpace n hn` as the sum of
squares of the first `n` orthonormal Legendre polynomials. -/
theorem christoffelFun_polyApproxSpace_eq_sum (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    christoffelFun (polyApproxSpace n hn) x =
      ∑ i ∈ Finset.range n, (orthonormalLegendreFun i x) ^ 2 := by
  rw [christoffelFun_eq_sum_onb (polyApproxSpace n hn) (orthonormalLegendreBasis n hn) x]
  simp_rw [lpSubmoduleEquiv_orthonormalLegendreBasis, orthonormalLegendreCarrier_apply,
    Complex.normSq_ofReal, sq]
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp [hi]

private lemma sum_range_two_mul_add_one (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Uniform upper bound `𝒦(x) ≤ n²` on `[-1, 1]` (`\eqref{Christoffel-UB}`). -/
theorem christoffelFun_polyApproxSpace_le_sq (n : ℕ) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    christoffelFun (polyApproxSpace n hn) x ≤ (n : ℝ) ^ 2 := by
  rw [christoffelFun_polyApproxSpace_eq_sum, ← sum_range_two_mul_add_one n]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := abs_orthonormalLegendreFun_le_sqrt i hx
  have hsq : (orthonormalLegendreFun i x) ^ 2 ≤ (Real.sqrt (2 * i + 1 : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  rwa [Real.sq_sqrt (by positivity)] at hsq

/-- Exact endpoint value `𝒦(1) = n²` (`\eqref{Christoffel-UB}`). -/
theorem christoffelFun_polyApproxSpace_one (n : ℕ) (hn : 1 ≤ n) :
    christoffelFun (polyApproxSpace n hn) 1 = (n : ℝ) ^ 2 := by
  rw [christoffelFun_polyApproxSpace_eq_sum, ← sum_range_two_mul_add_one n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orthonormalLegendreFun_one, Real.sq_sqrt (by positivity)]

/-- Interior envelope upper bound `𝒦(x) ≤ 4n / (π (1 - x²)^(1/2))` for `x ∈ (-1, 1)`
(`\eqref{Christoffel-UB}`). -/
theorem christoffelFun_polyApproxSpace_le_envelope (n : ℕ) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    christoffelFun (polyApproxSpace n hn) x ≤
      4 * (n : ℝ) / (Real.pi * (1 - x ^ 2) ^ (1 / 2 : ℝ)) := by
  rw [christoffelFun_polyApproxSpace_eq_sum]
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq_env :
      (Real.sqrt 2 / (Real.sqrt (Real.pi / 2) * (1 - x ^ 2) ^ (1 / 4 : ℝ))) ^ 2 =
        4 / (Real.pi * (1 - x ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast ((1 - x ^ 2) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul h1x.le]
    have hexp : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [hexp]
    field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos h1x _).ne']
    ring
  calc ∑ i ∈ Finset.range n, (orthonormalLegendreFun i x) ^ 2
      ≤ ∑ _ ∈ Finset.range n,
          (Real.sqrt 2 / (Real.sqrt (Real.pi / 2) * (1 - x ^ 2) ^ (1 / 4 : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_orthonormalLegendreFun_le_envelope i hx) 2
    _ = (n : ℝ) * (4 / (Real.pi * (1 - x ^ 2) ^ (1 / 2 : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsq_env]
    _ = 4 * (n : ℝ) / (Real.pi * (1 - x ^ 2) ^ (1 / 2 : ℝ)) := by ring

/-- Combined Christoffel function bound `\eqref{Christoffel-UB}` on `(-1, 1)`:
`𝒦(x) ≤ min(n², 4n / (π (1 - x²)^(1/2)))`. -/
theorem christoffelFun_polyApproxSpace_le_min (n : ℕ) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    christoffelFun (polyApproxSpace n hn) x ≤
      min ((n : ℝ) ^ 2) (4 * (n : ℝ) / (Real.pi * (1 - x ^ 2) ^ (1 / 2 : ℝ))) :=
  le_min (christoffelFun_polyApproxSpace_le_sq n hn (Set.Ioo_subset_Icc_self hx))
    (christoffelFun_polyApproxSpace_le_envelope n hn hx)

end LegendreBasisAndChristoffel

/-! ### 3. Chebyshev (Arcsine) Equilibrium Measure -/

section ChebyshevArcsineMeasure

/-- The Chebyshev (arcsine) equilibrium probability density `\eqref{arcsine-meas}` on `(-1, 1)`:
`(π √(1 - x²))⁻¹` on `(-1, 1)` and `0` elsewhere. -/
def chebyshevArcsineDensity (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun x ↦ (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹) x

/-- Definitional unfolding of `chebyshevArcsineDensity`. -/
lemma chebyshevArcsineDensity_def (x : ℝ) :
    chebyshevArcsineDensity x =
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun x ↦ (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹) x := rfl

/-- Nonnegativity of `chebyshevArcsineDensity`. -/
theorem chebyshevArcsineDensity_nonneg (x : ℝ) : 0 ≤ chebyshevArcsineDensity x := by
  rw [chebyshevArcsineDensity_def]
  exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x

/-- Borel measurability of `chebyshevArcsineDensity`. -/
theorem measurable_chebyshevArcsineDensity : Measurable chebyshevArcsineDensity := by
  unfold chebyshevArcsineDensity
  refine Measurable.indicator ?_ measurableSet_Ioo
  exact (measurable_const.mul ((continuous_const.sub (continuous_pow 2)).measurable.sqrt)).inv

private lemma hasDerivAt_inv_pi_mul_arcsin {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.pi⁻¹ * Real.arcsin t)
      ((Real.pi * Real.sqrt (1 - x ^ 2))⁻¹) x := by
  have hd := (Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_mul Real.pi⁻¹
  refine hd.congr_deriv ?_
  rw [mul_inv, one_div]

/-- Lebesgue integrability of `chebyshevArcsineDensity` on `ℝ`. -/
theorem integrable_chebyshevArcsineDensity : Integrable chebyshevArcsineDensity volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.pi⁻¹ * Real.arcsin t) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul Real.continuous_arcsin.continuousOn
  have hnonneg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹ :=
    fun _ _ ↦ by positivity
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹)
      (Set.Ioc (-1 : ℝ) 1) volume :=
    _root_.intervalIntegral.integrableOn_deriv_of_nonneg hcont
      (fun x hx ↦ hasDerivAt_inv_pi_mul_arcsin hx) hnonneg
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹)
      (Set.Ioo (-1 : ℝ) 1) volume :=
    hint_Ioc.mono_set Set.Ioo_subset_Ioc_self
  unfold chebyshevArcsineDensity
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact hint_Ioo

/-- Total mass of the Chebyshev (arcsine) density `\eqref{arcsine-meas}` equals `1`. -/
theorem integral_chebyshevArcsineDensity : ∫ x, chebyshevArcsineDensity x ∂volume = 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.pi⁻¹ * Real.arcsin t) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul Real.continuous_arcsin.continuousOn
  have hnonneg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹ :=
    fun _ _ ↦ by positivity
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    (by norm_num : (-1 : ℝ) ≤ 1) hcont (fun x hx ↦ hasDerivAt_inv_pi_mul_arcsin hx) hnonneg
  rw [Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one] at hftc
  have hval : Real.pi⁻¹ * (Real.pi / 2) - Real.pi⁻¹ * -(Real.pi / 2) = 1 := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [hval, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  unfold chebyshevArcsineDensity
  rw [integral_indicator measurableSet_Ioo]
  exact hftc

/-- The Chebyshev (arcsine) equilibrium measure `\eqref{arcsine-meas}` on `ℝ`. -/
def chebyshevArcsineMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (chebyshevArcsineDensity x))

/-- `chebyshevArcsineMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_chebyshevArcsineMeasure :
    IsProbabilityMeasure chebyshevArcsineMeasure :=
  isProbabilityMeasure_samplingMeasure chebyshevArcsineDensity_nonneg
    integral_chebyshevArcsineDensity

end ChebyshevArcsineMeasure

/-! ### 4. Bernstein's Exterior Polynomial Growth Lemma on `[-1, 1]` -/

section BernsteinGrowth

private def chebyshevExtremaNode (d : ℕ) (j : Fin (d + 1)) : ℝ :=
  Real.cos ((j : ℝ) * Real.pi / (d : ℝ))

private lemma chebyshevExtremaNode_mem_Icc {d : ℕ} (j : Fin (d + 1)) :
    chebyshevExtremaNode d j ∈ Set.Icc (-1 : ℝ) 1 :=
  Real.cos_mem_Icc _

private lemma chebyshevExtremaNode_strictAnti {d : ℕ} (hd : 1 ≤ d) :
    StrictAnti (chebyshevExtremaNode d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  intro i j hij
  apply Real.strictAntiOn_cos
  · constructor
    · positivity
    · rw [div_le_iff₀ hd_pos]
      have hi : (i : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      nlinarith [Real.pi_pos]
  · constructor
    · positivity
    · rw [div_le_iff₀ hd_pos]
      have hj : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      nlinarith [Real.pi_pos]
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hd_pos

private lemma chebyshevExtremaNode_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (chebyshevExtremaNode d) :=
  (chebyshevExtremaNode_strictAnti hd).injective

private lemma lagrange_basis_ofReal_eval {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℝ) (i : ι) (y : ℝ) :
    (Lagrange.basis s (fun j ↦ (v j : ℂ)) i).eval (y : ℂ) =
      (((Lagrange.basis s v i).eval y : ℝ) : ℂ) := by
  have hmap : Lagrange.basis s (fun j ↦ (v j : ℂ)) i =
      (Lagrange.basis s v i).map (algebraMap ℝ ℂ) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_inv₀, map_sub]
    rfl
  rw [hmap, eval_map_ofReal]

private lemma neg_one_pow_mul_lagrange_chebyshevExtrema_pos {d : ℕ} (hd : 1 ≤ d)
    {y : ℝ} (hy : 1 < y) (j : Fin (d + 1)) :
    0 < (-1 : ℝ) ^ j.1 * (Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y := by
  have hanti := chebyshevExtremaNode_strictAnti hd
  have heval : (Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y =
      ∏ m ∈ Finset.univ.erase j,
        (y - chebyshevExtremaNode d m) /
          (chebyshevExtremaNode d j - chebyshevExtremaNode d m) := by
    simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, div_eq_inv_mul]
  rw [heval]
  have hdecomp :
      ∏ m ∈ Finset.univ.erase j,
        (y - chebyshevExtremaNode d m) /
          (chebyshevExtremaNode d j - chebyshevExtremaNode d m) =
      (-1 : ℝ) ^ j.1 *
        ∏ m ∈ Finset.univ.erase j,
          (y - chebyshevExtremaNode d m) /
            |chebyshevExtremaNode d j - chebyshevExtremaNode d m| := by
    have hsplit : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Iio] at hm1
      rw [Finset.mem_Ioi] at hm2
      exact lt_asymm hm1 hm2
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_union hdisj]
    have hlt_prod :
        ∏ m ∈ Finset.Iio j,
          (y - chebyshevExtremaNode d m) / (chebyshevExtremaNode d j - chebyshevExtremaNode d m) =
        (-1 : ℝ) ^ j.1 *
          ∏ m ∈ Finset.Iio j,
            (y - chebyshevExtremaNode d m) /
              |chebyshevExtremaNode d j - chebyshevExtremaNode d m| := by
      have hterm : ∀ m ∈ Finset.Iio j,
          (y - chebyshevExtremaNode d m) / (chebyshevExtremaNode d j - chebyshevExtremaNode d m) =
            (-1 : ℝ) * ((y - chebyshevExtremaNode d m) /
              |chebyshevExtremaNode d j - chebyshevExtremaNode d m|) := by
        intro m hm
        have hmj : m < j := Finset.mem_Iio.mp hm
        have hneg : chebyshevExtremaNode d j - chebyshevExtremaNode d m < 0 :=
          sub_neg.mpr (hanti hmj)
        rw [abs_of_neg hneg]
        field_simp [hneg.ne]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
    have hgt_prod :
        ∏ m ∈ Finset.Ioi j,
          (y - chebyshevExtremaNode d m) / (chebyshevExtremaNode d j - chebyshevExtremaNode d m) =
        ∏ m ∈ Finset.Ioi j,
          (y - chebyshevExtremaNode d m) /
            |chebyshevExtremaNode d j - chebyshevExtremaNode d m| := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hjm : j < m := Finset.mem_Ioi.mp hm
      have hpos : 0 < chebyshevExtremaNode d j - chebyshevExtremaNode d m :=
        sub_pos.mpr (hanti hjm)
      rw [abs_of_pos hpos]
    rw [hlt_prod, hgt_prod]
    ring
  rw [hdecomp, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  refine Finset.prod_pos fun m hm ↦ div_pos ?_ ?_
  · linarith [(chebyshevExtremaNode_mem_Icc m).2]
  · exact abs_pos.mpr (sub_ne_zero.mpr
      ((chebyshevExtremaNode_injective hd).ne (Finset.ne_of_mem_erase hm).symm))

private lemma sum_abs_lagrange_chebyshevExtrema_eq_eval_T {d : ℕ} (hd : 1 ≤ d)
    {y : ℝ} (hy : 1 < y) :
    ∑ j : Fin (d + 1), |(Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y| =
      (Polynomial.Chebyshev.T ℝ d).eval y := by
  have hsum_abs :
      ∑ j : Fin (d + 1), |(Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y| =
        ∑ j : Fin (d + 1),
          (-1 : ℝ) ^ j.1 * (Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos := neg_one_pow_mul_lagrange_chebyshevExtrema_pos hd hy j
    have habs := abs_of_pos hpos
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
    exact habs
  let R : ℝ[X] := ∑ j : Fin (d + 1),
    Polynomial.C ((-1 : ℝ) ^ j.1) * Lagrange.basis Finset.univ (chebyshevExtremaNode d) j
  have hpoly_eq : R = Polynomial.Chebyshev.T ℝ d := by
    have hinj := chebyshevExtremaNode_injective hd
    let S : Finset ℝ := Finset.univ.image (chebyshevExtremaNode d)
    have hScard : #S = d + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hRdeg : R.degree < (#S : WithBot ℕ) := by
      have hRle : R.degree ≤ (d : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        have hdeg_b : (Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).degree = d := by
          rw [Lagrange.degree_basis hinj.injOn (Finset.mem_univ j), Finset.card_fin,
            Nat.add_sub_cancel]
        refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [hdeg_b]
        exact (add_le_add_left Polynomial.degree_C_le _).trans_eq (zero_add _)
      rw [hScard]
      exact lt_of_le_of_lt hRle (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    have hTdeg : (Polynomial.Chebyshev.T ℝ d).degree < (#S : WithBot ℕ) := by
      rw [hScard, Polynomial.Chebyshev.degree_T]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq S hRdeg hTdeg fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hReval : R.eval (chebyshevExtremaNode d i) = (-1 : ℝ) ^ i.1 := by
      simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [Finset.sum_eq_single i]
      · rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i), mul_one]
      · intro j _ hji
        rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hTeval :
        (Polynomial.Chebyshev.T ℝ d).eval (chebyshevExtremaNode d i) = (-1 : ℝ) ^ i.1 := by
      rw [chebyshevExtremaNode,
        Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div (Nat.ne_of_gt hd),
        Int.cast_negOnePow_natCast]
    exact hReval.trans hTeval.symm
  rw [hsum_abs, ← hpoly_eq]
  simp [R, Polynomial.eval_finsetSum]

private lemma norm_eval_le_mul_eval_T_of_one_lt {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]}
    (hp : p.natDegree ≤ d) {M : ℝ} (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ M)
    {y : ℝ} (hy : 1 < y) :
    ‖p.eval (y : ℂ)‖ ≤ M * (Polynomial.Chebyshev.T ℝ d).eval y := by
  let z : Fin (d + 1) → ℂ := fun j ↦ (chebyshevExtremaNode d j : ℂ)
  have hinj : Function.Injective z :=
    Complex.ofReal_injective.comp (chebyshevExtremaNode_injective hd)
  let q : ℂ[X] := ∑ j : Fin (d + 1), Polynomial.C (p.eval (z j)) * Lagrange.basis Finset.univ z j
  have hpq : p = q := by
    let S : Finset ℂ := Finset.univ.image z
    have hScard : #S = d + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hpdeg : p.degree < (#S : WithBot ℕ) := by
      rw [hScard]
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
    have hqdeg : q.degree < (#S : WithBot ℕ) := by
      have hqle : q.degree ≤ (d : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        have hdeg_b : (Lagrange.basis Finset.univ z j).degree = d := by
          rw [Lagrange.degree_basis hinj.injOn (Finset.mem_univ j), Finset.card_fin,
            Nat.add_sub_cancel]
        refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [hdeg_b]
        exact (add_le_add_left Polynomial.degree_C_le _).trans_eq (zero_add _)
      rw [hScard]
      exact lt_of_le_of_lt hqle (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq S hpdeg hqdeg fun w hw ↦ ?_
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i), mul_one]
    · intro j _ hji
      rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have heval_y : p.eval (y : ℂ) =
      ∑ j : Fin (d + 1), p.eval (z j) *
        (((Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y : ℝ) : ℂ) := by
    conv_lhs => rw [hpq]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lagrange_basis_ofReal_eval]
  rw [heval_y]
  calc ‖∑ j : Fin (d + 1),
        p.eval (z j) * (((Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y : ℝ) : ℂ)‖
      ≤ ∑ j : Fin (d + 1),
          ‖p.eval (z j) *
            (((Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin (d + 1),
          M * |(Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM _ (chebyshevExtremaNode_mem_Icc j)) (abs_nonneg _)
    _ = M * ∑ j : Fin (d + 1),
          |(Lagrange.basis Finset.univ (chebyshevExtremaNode d) j).eval y| :=
        (Finset.mul_sum _ _ _).symm
    _ = M * (Polynomial.Chebyshev.T ℝ d).eval y := by
        rw [sum_abs_lagrange_chebyshevExtrema_eq_eval_T hd hy]

private lemma eval_T_le_rpow_of_le_half_add_inv (d : ℕ) {ρ : ℝ} (hρ : 1 < ρ) {y : ℝ}
    (hy1 : 1 ≤ y) (hy : y ≤ (ρ + ρ⁻¹) / 2) :
    (Polynomial.Chebyshev.T ℝ d).eval y ≤ ρ ^ d := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hcosh_log : Real.cosh (Real.log ρ) = (ρ + ρ⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hρ_pos]
  set u : ℝ := Real.arcosh y
  have hu_nonneg : 0 ≤ u := Real.arcosh_nonneg hy1
  have hlog_nonneg : 0 ≤ Real.log ρ := Real.log_nonneg hρ.le
  have hcosh_u : Real.cosh u = y := Real.cosh_arcosh hy1
  have hu_le : u ≤ Real.log ρ := by
    have habs : |u| ≤ |Real.log ρ| :=
      Real.cosh_le_cosh.mp (by rw [hcosh_u, hcosh_log]; exact hy)
    rwa [abs_of_nonneg hu_nonneg, abs_of_nonneg hlog_nonneg] at habs
  have hT_eq : (Polynomial.Chebyshev.T ℝ d).eval y = Real.cosh ((d : ℝ) * u) := by
    nth_rw 1 [← hcosh_u]
    rw [Polynomial.Chebyshev.T_real_cosh]
    simp
  have hcosh_le : Real.cosh ((d : ℝ) * u) ≤ Real.cosh ((d : ℝ) * Real.log ρ) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hu_nonneg),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hlog_nonneg)]
    exact mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg d)
  have hcosh_d : Real.cosh ((d : ℝ) * Real.log ρ) = (ρ ^ d + (ρ ^ d)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hρ_pos]
  have hinv_le : (ρ ^ d)⁻¹ ≤ ρ ^ d := by
    have hpow_ge : 1 ≤ ρ ^ d := one_le_pow₀ hρ.le
    exact (inv_le_one_of_one_le₀ hpow_ge).trans hpow_ge
  rw [hT_eq]
  linarith [hcosh_le, hcosh_d, hinv_le]

private lemma norm_eval_le_mul_rpow_of_pos_side {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ M)
    {ρ : ℝ} (hρ : 1 < ρ) {y : ℝ} (hy_nonneg : 0 ≤ y) (hy : y ≤ (ρ + ρ⁻¹) / 2) :
    ‖p.eval (y : ℂ)‖ ≤ M * ρ ^ d := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (hM y ⟨by linarith, hy1⟩).trans (le_mul_of_one_le_right hM0 (one_le_pow₀ hρ.le))
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hp0 : p.natDegree = 0 := Nat.le_zero.mp hp
      have h0 := hM 0 ⟨by norm_num, by norm_num⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp0] at h0 ⊢
      simpa using h0
    · exact (norm_eval_le_mul_eval_T_of_one_lt hd hp hM hy1).trans
        (mul_le_mul_of_nonneg_left (eval_T_le_rpow_of_le_half_add_inv d hρ hy1.le hy) hM0)

/-- **Bernstein's exterior polynomial growth lemma** on `[-1, 1]` (used in Section 4.1): if `p ∈
\bbP_d` satisfies `‖p(t)‖ ≤ M` for all `t ∈ [-1, 1]` and `ρ > 1`,
then `‖p(y)‖ ≤ M ρ^d` for every `y ∈ ℝ` with `|y| ≤ (ρ + ρ⁻¹) / 2`. -/
theorem norm_eval_le_mul_rpow_of_le_half_add_inv {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (t : ℂ)‖ ≤ M)
    {ρ : ℝ} (hρ : 1 < ρ) {y : ℝ} (hy : |y| ≤ (ρ + ρ⁻¹) / 2) :
    ‖p.eval (y : ℂ)‖ ≤ M * ρ ^ d := by
  rcases le_total 0 y with hy0 | hy0
  · exact norm_eval_le_mul_rpow_of_pos_side hp hM hρ hy0 (abs_of_nonneg hy0 ▸ hy)
  · let q : ℂ[X] := p.comp (-Polynomial.X)
    have hq_deg : q.natDegree ≤ d := by
      have hdeg : q.natDegree ≤ p.natDegree * (-Polynomial.X : ℂ[X]).natDegree :=
        Polynomial.natDegree_comp_le
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one] at hdeg
      exact hdeg.trans hp
    have hq_M : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖q.eval (t : ℂ)‖ ≤ M := by
      intro t ht
      have hneg_t : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa [q, Polynomial.eval_comp] using hM (-t) hneg_t
    have hres := norm_eval_le_mul_rpow_of_pos_side hq_deg hq_M hρ (neg_nonneg.mpr hy0)
      (abs_of_nonpos hy0 ▸ hy)
    simpa [q, Polynomial.eval_comp] using hres

/-- Real-polynomial specialization of Bernstein's exterior polynomial growth lemma on `[-1, 1]`. -/
theorem abs_eval_le_mul_rpow_of_le_half_add_inv {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ M)
    {ρ : ℝ} (hρ : 1 < ρ) {y : ℝ} (hy : |y| ≤ (ρ + ρ⁻¹) / 2) :
    |p.eval y| ≤ M * ρ ^ d := by
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_deg : pC.natDegree ≤ d := (Polynomial.natDegree_map_le).trans hp
  have hpC_M : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖pC.eval (t : ℂ)‖ ≤ M := by
    intro t ht
    rw [eval_map_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact hM t ht
  have hres := norm_eval_le_mul_rpow_of_le_half_add_inv hpC_deg hpC_M hρ hy
  rwa [eval_map_ofReal, Complex.norm_real, Real.norm_eq_abs] at hres

end BernsteinGrowth

end Papers.arxiv_2502_10613

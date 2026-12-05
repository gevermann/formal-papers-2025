module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.Sobolev.BesselPair
public import Papers.arxiv_2509_14513.MainInequality

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Riccati–Sturm–Liouville Reductions, Hardy Improving Potentials, and Bessel Pairs

This file formalizes the analysis of first-order (`n = 1`) factorization coefficients on open
intervals `(a, b) ⊆ ℝ` (`-∞ ≤ a < b ≤ ∞`), including:
1. Pointwise and interval-level equivalences between the factorization coefficient equation
   `-a_0^2 + (a_0 a_1)' = g`, scalar Riccati equations (`ODE.IsRiccatiSolOn`), quotient Riccati
   equations for `a_0 / a_1`, second-order linear equations, and Sturm–Liouville equations
   `-(a_1^2 u')' - g u = 0` via the Cole–Hopf transformation `a_0 = -a_1 u' / u`.
2. Hardy improving potentials (`IsHardyImprovingPotential`) on `(0, R)`, their
   integrating-factor and Liouville-transform characterizations, the resulting weighted and
   unweighted improved Hardy inequalities, perturbative Sturm–Liouville improvements, and explicit
   positive and negative benchmark witnesses.
3. `k`-dimensional Bessel pairs (`IsDimBesselPair`) on `(0, R)`, their integrating
   factor equivalence, their bridge to `MeasureTheory.IsBesselPairOn`, and the resulting weighted
   first-order `L²` inequalities.
4. The alternative antiderivative-weight method (`antiderivWeight`) solving
   `(a_0 a_1)' = a_0^2 + g` for `a_1` and producing parameterized integral inequalities.

## Main declarations

* `factorizationCoeff_one_eq_iff_riccati`,
  `factorizationCoeff_one_eq_iff_isRiccatiSolOn`,
  `riccati_iff_quotient_riccati`,
  `quotient_riccati_coleHopf_iff_linear_ode`,
  `linear_ode_iff_sturmLiouville`,
  `coleHopf_isRiccatiSolOn_iff_sturmLiouville`,
  `coleHopf_const_mul`: equivalences between the `n = 1` factorization equation,
  scalar Riccati equations, linear ODEs, and Sturm–Liouville equations, plus constant-scaling
  invariance of the Cole–Hopf coefficient.
* `IsHardyImprovingPotential`: nonnegative `C¹` potentials `P` on `(0, R)` admitting
  `c > 0` and a positive `C²` solution to `y'' + r⁻¹ y' + c P y = 0`.
* `hardyImproving_ode_iff_sturmLiouville`,
  `IsHardyImprovingPotential.exists_isBesselPairOn`,
  `exists_integral_weighted_le_of_isHardyImprovingPotential`,
  `exists_integral_weighted_le_testFunction_of_isHardyImprovingPotential`:
  integrating-factor Sturm–Liouville form, Bessel-pair bridge, and weighted integral inequalities.
* `hardyImproving_solution_iff_liouville`,
  `isHardyImprovingPotential_iff_liouville`,
  `exists_integral_hardy_improve_le`,
  `exists_integral_hardy_improve_le_testFunction`: Liouville transform `u = x^{1/2} y`
  equivalence with `-u'' - ((2x)^{-2} + c P) u = 0` and improved unweighted Hardy inequalities.
* `integral_perturbative_sturmLiouville_le`,
  `integral_perturbative_sturmLiouville_le_testFunction`: perturbative improvement of
  first-order Sturm–Liouville inequalities by nonnegative potentials `h ≥ 0`.
* `isHardyImprovingPotential_inv_mul_log_sq_one`,
  `not_isHardyImprovingPotential_one_top`: logarithmic positive witness on `(0, 1)`
  and Sturm-oscillation negative witness `P = 1` on `(0, ∞)`.
* `IsDimBesselPair`,
  `IsHardyImprovingPotential.isDimBesselPair_two`,
  `dimBesselPair_ode_iff_sturmLiouville`,
  `IsDimBesselPair.exists_isBesselPairOn`,
  `exists_integral_dimBesselPair_le`,
  `exists_integral_dimBesselPair_le_testFunction`: `k`-dimensional Bessel pairs,
  Bessel-pair bridge, and weighted radial `L²` inequalities.
* `antiderivWeight`,
  `contDiffOn_mul_antiderivWeight_and_deriv`,
  `integral_antiderivWeight_le`,
  `integral_antiderivWeight_le_testFunction`: the antiderivative weight
  `a_1(x) = a_0(x)⁻¹ (C + ∫_{x_0}^x (a_0^2 + g))` and its family of integral inequalities.

## Source correspondence

* `RS-Factorizations1D.tex` (`arXiv:2509.14513v1`):
  * Eqs. `\label{4.1}`–`\label{4.6}` (`factorizationCoeff_one_eq_iff_riccati`,
    `factorizationCoeff_one_eq_iff_isRiccatiSolOn`,
    `riccati_iff_quotient_riccati`,
    `quotient_riccati_coleHopf_iff_linear_ode`,
    `linear_ode_iff_sturmLiouville`,
    `coleHopf_isRiccatiSolOn_iff_sturmLiouville`,
    `coleHopf_const_mul`)
  * Definition `\label{d4.2a}`, Eq. `\label{HI}`, Eq. `\label{HI2}`
    (`IsHardyImprovingPotential`,
    `hardyImproving_ode_iff_sturmLiouville`,
    `IsHardyImprovingPotential.exists_isBesselPairOn`,
    `exists_integral_weighted_le_of_isHardyImprovingPotential`,
    `exists_integral_weighted_le_testFunction_of_isHardyImprovingPotential`,
    `hardyImproving_solution_iff_liouville`,
    `isHardyImprovingPotential_iff_liouville`,
    `exists_integral_hardy_improve_le`,
    `exists_integral_hardy_improve_le_testFunction`,
    `integral_perturbative_sturmLiouville_le`,
    `integral_perturbative_sturmLiouville_le_testFunction`,
    `isHardyImprovingPotential_inv_mul_log_sq_one`,
    `not_isHardyImprovingPotential_one_top`)
  * Eq. `\label{3.12a}` (`IsDimBesselPair`,
    `IsHardyImprovingPotential.isDimBesselPair_two`,
    `dimBesselPair_ode_iff_sturmLiouville`,
    `IsDimBesselPair.exists_isBesselPairOn`,
    `exists_integral_dimBesselPair_le`,
    `exists_integral_dimBesselPair_le_testFunction`)
  * Section `\lb{s3}`, Subsection 3.2 (`antiderivWeight`,
    `contDiffOn_mul_antiderivWeight_and_deriv`,
    `integral_antiderivWeight_le`,
    `integral_antiderivWeight_le_testFunction`)
-/

@[expose] public section

open scoped ContDiff Distributions ENNReal Topology

namespace Papers.arxiv_2509_14513

open MeasureTheory Polynomial Real

/-! ### Private calculus and interval bridges -/

private lemma pos_of_mem_openPosInterval {R : ℝ≥0∞} {r : ℝ} (hr : r ∈ openPosInterval R) :
    0 < r :=
  (mem_openPosInterval_iff.mp hr).1

private lemma exists_erealOpenInterval_eq_openPosInterval {R : ℝ≥0∞} (hR : 0 < R) :
    ∃ b : EReal, (0 : EReal) < b ∧ erealOpenInterval 0 b = openPosInterval R := by
  rcases eq_or_ne R ⊤ with rfl | hR_top
  · refine ⟨⊤, EReal.coe_lt_top (0 : ℝ), ?_⟩
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, erealOpenInterval_coe_top,
      openPosInterval_top]
  · lift R to NNReal using hR_top
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    refine ⟨((R : ℝ) : EReal), by exact_mod_cast hR_pos, ?_⟩
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, erealOpenInterval_coe_coe,
      ← ENNReal.ofReal_coe_nnreal, openPosInterval_ofReal R.coe_nonneg]

private lemma differentiableAt_of_contDiffOn_one {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f U) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero

private lemma differentiableAt_deriv_of_contDiffOn_two {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ (deriv f) x :=
  ((hf.deriv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero

private lemma deriv_deriv_eq_iteratedDeriv_two (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv f) x = iteratedDeriv 2 f x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma contDiffOn_rpow_openPosInterval (R : ℝ≥0∞) (p : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun x : ℝ ↦ x ^ p) (openPosInterval R) :=
  fun x hx ↦
    (Real.contDiffAt_rpow_const_of_ne (x := x) (pos_of_mem_openPosInterval hx).ne').contDiffWithinAt

private lemma uIcc_subset_erealOpenInterval {a b : EReal} {x₀ x : ℝ}
    (hx₀ : x₀ ∈ erealOpenInterval a b) (hx : x ∈ erealOpenInterval a b) :
    Set.uIcc x₀ x ⊆ erealOpenInterval a b := by
  intro y hy
  rw [Set.mem_uIcc] at hy
  rw [mem_erealOpenInterval_iff] at hx₀ hx ⊢
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_lt_of_le hx₀.1 (EReal.coe_le_coe_iff.mpr h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr h2) hx.2⟩
  · exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr h2) hx₀.2⟩

/-! ### 1. First-order Riccati and Sturm–Liouville equivalences -/

section RiccatiSturmLiouville

/-- Pointwise equivalence between the first-order factorization coefficient equation
`-a_0(x)^2 + (a_0 a_1)'(x) = g(x)` and the scalar Riccati equation
`a_0'(x) = (1 / a_1(x)) a_0(x)^2 - (a_1'(x) / a_1(x)) a_0(x) + g(x) / a_1(x)` when `a_0` and `a_1`
are differentiable at `x` and `a_1(x) ≠ 0`. -/
theorem factorizationCoeff_one_eq_iff_riccati
    {a₀ a₁ g : ℝ → ℝ} {x : ℝ}
    (ha₀ : DifferentiableAt ℝ a₀ x) (ha₁ : DifferentiableAt ℝ a₁ x) (ha₁_ne : a₁ x ≠ 0) :
    -a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x = g x ↔
      deriv a₀ x = (1 / a₁ x) * a₀ x ^ 2 - (deriv a₁ x / a₁ x) * a₀ x + g x / a₁ x := by
  rw [deriv_fun_mul ha₀ ha₁]
  field_simp [ha₁_ne]
  constructor <;> intro h <;> linarith

/-- On `U = erealOpenInterval a b`, when `a_0, a_1 ∈ C^1(U)` and `a_1` is nonvanishing on `U`,
`-a_0(x)^2 + (a_0 a_1)'(x) = g(x)` holds throughout `U` if and only if `a_0` satisfies
`ODE.IsRiccatiSolOn (g / a_1) (-(a_1' / a_1)) (1 / a_1) a_0 U`. -/
theorem factorizationCoeff_one_eq_iff_isRiccatiSolOn
    {a b : EReal} {a₀ a₁ g : ℝ → ℝ}
    (ha₀ : ContDiffOn ℝ 1 a₀ (erealOpenInterval a b))
    (ha₁ : ContDiffOn ℝ 1 a₁ (erealOpenInterval a b))
    (ha₁_ne : ∀ x ∈ erealOpenInterval a b, a₁ x ≠ 0) :
    (∀ x ∈ erealOpenInterval a b, -a₀ x ^ 2 + deriv (fun y ↦ a₀ y * a₁ y) x = g x) ↔
      ODE.IsRiccatiSolOn (fun x ↦ g x / a₁ x) (fun x ↦ -(deriv a₁ x / a₁ x))
        (fun x ↦ 1 / a₁ x) a₀ (erealOpenInterval a b) := by
  have hU := isOpen_erealOpenInterval a b
  rw [ODE.isRiccatiSolOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have ha₀_diff := differentiableAt_of_contDiffOn_one hU ha₀ hx
  have ha₁_diff := differentiableAt_of_contDiffOn_one hU ha₁ hx
  rw [factorizationCoeff_one_eq_iff_riccati ha₀_diff ha₁_diff (ha₁_ne x hx)]
  constructor
  · intro h
    exact (ha₀_diff.hasDerivAt.congr_deriv (by rw [h]; ring)).hasDerivWithinAt
  · intro h
    rw [(h.hasDerivAt (hU.mem_nhds hx)).deriv]
    ring

/-- Pointwise equivalence between the Riccati equation for `a_0` and the transformed Riccati
equation `(a_0 / a_1)'(x) = (a_0(x) / a_1(x))^2 - 2 (a_1'(x) / a_1(x)) (a_0(x) / a_1(x)) +
g(x) / a_1(x)^2` when `a_0` and `a_1` are differentiable at `x` and `a_1(x) ≠ 0`. -/
theorem riccati_iff_quotient_riccati
    {a₀ a₁ g : ℝ → ℝ} {x : ℝ}
    (ha₀ : DifferentiableAt ℝ a₀ x) (ha₁ : DifferentiableAt ℝ a₁ x) (ha₁_ne : a₁ x ≠ 0) :
    deriv a₀ x = (1 / a₁ x) * a₀ x ^ 2 - (deriv a₁ x / a₁ x) * a₀ x + g x / a₁ x ↔
      deriv (fun y ↦ a₀ y / a₁ y) x =
        (a₀ x / a₁ x) ^ 2 - 2 * (deriv a₁ x / a₁ x) * (a₀ x / a₁ x) + g x / a₁ x ^ 2 := by
  rw [(ha₀.hasDerivAt.fun_div ha₁.hasDerivAt ha₁_ne).deriv]
  have hid :
      (deriv a₀ x * a₁ x - a₀ x * deriv a₁ x) / a₁ x ^ 2 -
          ((a₀ x / a₁ x) ^ 2 - 2 * (deriv a₁ x / a₁ x) * (a₀ x / a₁ x) + g x / a₁ x ^ 2) =
        (deriv a₀ x - ((1 / a₁ x) * a₀ x ^ 2 - (deriv a₁ x / a₁ x) * a₀ x + g x / a₁ x)) /
          a₁ x := by
    field_simp [ha₁_ne]
    ring
  exact ⟨fun h ↦ sub_eq_zero.mp (by rw [hid, sub_eq_zero.mpr h, zero_div]),
    fun h ↦ sub_eq_zero.mp ((div_eq_zero_iff.mp (hid ▸ sub_eq_zero.mpr h)).resolve_right ha₁_ne)⟩

/-- Pointwise Cole–Hopf equivalence on `erealOpenInterval a b` between the quotient Riccati
equation evaluated at `-u' / u` and the second-order linear differential equation
`u''(x) + 2 (a_1'(x) / a_1(x)) u'(x) + (g(x) / a_1(x)^2) u(x) = 0` when `u ∈ C^2((a, b))` and
`u(x) ≠ 0`. -/
theorem quotient_riccati_coleHopf_iff_linear_ode
    {a b : EReal} {a₁ g u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffOn ℝ 2 u (erealOpenInterval a b))
    (hx : x ∈ erealOpenInterval a b)
    (hu_ne : u x ≠ 0) :
    deriv (fun y ↦ -deriv u y / u y) x =
        (-deriv u x / u x) ^ 2 - 2 * (deriv a₁ x / a₁ x) * (-deriv u x / u x) + g x / a₁ x ^ 2 ↔
      iteratedDeriv 2 u x + 2 * (deriv a₁ x / a₁ x) * deriv u x + (g x / a₁ x ^ 2) * u x = 0 := by
  have hU := isOpen_erealOpenInterval a b
  have hu_diff := differentiableAt_of_contDiffOn_one hU (hu.of_le one_le_two) hx
  have hdu_diff := differentiableAt_deriv_of_contDiffOn_two hU hu hx
  have hquot : deriv (fun y ↦ -deriv u y / u y) x =
      (-iteratedDeriv 2 u x * u x - -deriv u x * deriv u x) / u x ^ 2 := by
    rw [← deriv_deriv_eq_iteratedDeriv_two]
    exact (hdu_diff.hasDerivAt.fun_neg.fun_div hu_diff.hasDerivAt hu_ne).deriv
  rw [hquot]
  have hid :
      (-iteratedDeriv 2 u x * u x - -deriv u x * deriv u x) / u x ^ 2 -
          ((-deriv u x / u x) ^ 2 - 2 * (deriv a₁ x / a₁ x) * (-deriv u x / u x) +
            g x / a₁ x ^ 2) =
        -(iteratedDeriv 2 u x + 2 * (deriv a₁ x / a₁ x) * deriv u x +
            (g x / a₁ x ^ 2) * u x) / u x := by
    field_simp [hu_ne]
    ring
  constructor
  · intro h
    have h0 : -(iteratedDeriv 2 u x + 2 * (deriv a₁ x / a₁ x) * deriv u x +
        (g x / a₁ x ^ 2) * u x) / u x = 0 := hid ▸ sub_eq_zero.mpr h
    have hneg := (div_eq_zero_iff.mp h0).resolve_right hu_ne
    linarith
  · intro h
    refine sub_eq_zero.mp ?_
    rw [hid, h, neg_zero, zero_div]

/-- Pointwise equivalence on `erealOpenInterval a b` between the second-order linear ODE
`u''(x) + 2 (a_1'(x) / a_1(x)) u'(x) + (g(x) / a_1(x)^2) u(x) = 0` and the self-adjoint
Sturm–Liouville equation `-(a_1^2 u')'(x) - g(x) u(x) = 0` when `a_1 ∈ C^1((a, b))`,
`u ∈ C^2((a, b))`, and `a_1(x) ≠ 0`. -/
theorem linear_ode_iff_sturmLiouville
    {a b : EReal} {a₁ g u : ℝ → ℝ} {x : ℝ}
    (ha₁ : ContDiffOn ℝ 1 a₁ (erealOpenInterval a b))
    (hu : ContDiffOn ℝ 2 u (erealOpenInterval a b))
    (hx : x ∈ erealOpenInterval a b)
    (ha₁_ne : a₁ x ≠ 0) :
    iteratedDeriv 2 u x + 2 * (deriv a₁ x / a₁ x) * deriv u x + (g x / a₁ x ^ 2) * u x = 0 ↔
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
  have hU := isOpen_erealOpenInterval a b
  have ha₁_diff := differentiableAt_of_contDiffOn_one hU ha₁ hx
  have hdu_diff := differentiableAt_deriv_of_contDiffOn_two hU hu hx
  have hprod : deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x =
      2 * a₁ x * deriv a₁ x * deriv u x + a₁ x ^ 2 * iteratedDeriv 2 u x := by
    rw [← deriv_deriv_eq_iteratedDeriv_two]
    have hsq : HasDerivAt (fun y ↦ a₁ y ^ 2) (2 * a₁ x * deriv a₁ x) x := by
      convert ha₁_diff.hasDerivAt.fun_pow 2 using 1; ring
    exact (hsq.fun_mul hdu_diff.hasDerivAt).deriv
  rw [hprod]
  field_simp [ha₁_ne]
  constructor <;> intro h <;> linarith

/-- On `U = erealOpenInterval a b`, when `a_1 ∈ C^1(U)` and `u ∈ C^2(U)` are nonvanishing on `U`,
the Cole–Hopf profile `a_0(x) = -a_1(x) (u'(x) / u(x))` solves the scalar Riccati equation
`ODE.IsRiccatiSolOn (g / a_1) (-(a_1' / a_1)) (1 / a_1) a_0 U` if and only if `u` solves the
Sturm–Liouville equation `-(a_1^2 u')'(x) - g(x) u(x) = 0` on `U`. -/
theorem coleHopf_isRiccatiSolOn_iff_sturmLiouville
    {a b : EReal} {a₁ g u : ℝ → ℝ}
    (ha₁ : ContDiffOn ℝ 1 a₁ (erealOpenInterval a b))
    (hu : ContDiffOn ℝ 2 u (erealOpenInterval a b))
    (ha₁_ne : ∀ x ∈ erealOpenInterval a b, a₁ x ≠ 0)
    (hu_ne : ∀ x ∈ erealOpenInterval a b, u x ≠ 0) :
    ODE.IsRiccatiSolOn (fun x ↦ g x / a₁ x) (fun x ↦ -(deriv a₁ x / a₁ x))
        (fun x ↦ 1 / a₁ x) (fun x ↦ -a₁ x * (deriv u x / u x)) (erealOpenInterval a b) ↔
      ∀ x ∈ erealOpenInterval a b, -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
  have hU := isOpen_erealOpenInterval a b
  have ha₀_cd : ContDiffOn ℝ 1 (fun x ↦ -a₁ x * (deriv u x / u x)) (erealOpenInterval a b) :=
    ha₁.neg.mul ((hu.deriv_of_isOpen hU (by norm_num)).div (hu.of_le one_le_two) hu_ne)
  rw [← factorizationCoeff_one_eq_iff_isRiccatiSolOn ha₀_cd ha₁ ha₁_ne]
  refine forall₂_congr fun x hx ↦ ?_
  have ha₀_diff := differentiableAt_of_contDiffOn_one hU ha₀_cd hx
  have ha₁_diff := differentiableAt_of_contDiffOn_one hU ha₁ hx
  have hquot_ev : (fun y ↦ (-a₁ y * (deriv u y / u y)) / a₁ y) =ᶠ[𝓝 x]
      fun y ↦ -deriv u y / u y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hy_ne := ha₁_ne y hy
    field_simp [hy_ne]
  have hquot_pt : (-a₁ x * (deriv u x / u x)) / a₁ x = -deriv u x / u x := by
    have hx_ne := ha₁_ne x hx
    field_simp [hx_ne]
  rw [factorizationCoeff_one_eq_iff_riccati ha₀_diff ha₁_diff (ha₁_ne x hx),
    riccati_iff_quotient_riccati ha₀_diff ha₁_diff (ha₁_ne x hx),
    hquot_ev.deriv_eq, hquot_pt,
    quotient_riccati_coleHopf_iff_linear_ode hu hx (hu_ne x hx),
    linear_ode_iff_sturmLiouville ha₁ hu hx (ha₁_ne x hx)]

/-- Constant-scaling invariance of the Cole–Hopf coefficient `a_0(x) = -a_1(x) (u'(x) / u(x))`:
replacing `u` by `c * u` for `c ≠ 0` leaves `a_0(x)` unchanged when `u` is differentiable at `x`
and `u(x) ≠ 0`. -/
theorem coleHopf_const_mul
    {a₁ u : ℝ → ℝ} {c x : ℝ} (hc : c ≠ 0) (hu : DifferentiableAt ℝ u x) (hu_ne : u x ≠ 0) :
    -a₁ x * (deriv (fun y ↦ c * u y) x / (c * u x)) = -a₁ x * (deriv u x / u x) := by
  rw [deriv_const_mul c hu]
  field_simp [hc, hu_ne]

end RiccatiSturmLiouville

/-! ### 2. Hardy improving potentials -/

section HardyImproving

/-- A real-valued function `P` is a *Hardy improving potential* on `openPosInterval R = (0, R)` if
`P` is `C¹` and nonnegative on `(0, R)` and there exist `c > 0` and a strictly positive `C²`
solution `y` on `(0, R)` to `y''(r) + r⁻¹ y'(r) + c P(r) y(r) = 0`. -/
def IsHardyImprovingPotential (P : ℝ → ℝ) (R : ℝ≥0∞) : Prop :=
  ContDiffOn ℝ 1 P (openPosInterval R) ∧
    (∀ r ∈ openPosInterval R, 0 ≤ P r) ∧
    ∃ c > 0, ∃ y : ℝ → ℝ,
      ContDiffOn ℝ 2 y (openPosInterval R) ∧
      (∀ r ∈ openPosInterval R, 0 < y r) ∧
      ∀ r ∈ openPosInterval R, iteratedDeriv 2 y r + r⁻¹ * deriv y r + c * P r * y r = 0

/-- Explicit unfolding of `IsHardyImprovingPotential`. -/
theorem isHardyImprovingPotential_def (P : ℝ → ℝ) (R : ℝ≥0∞) :
    IsHardyImprovingPotential P R =
      (ContDiffOn ℝ 1 P (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 ≤ P r) ∧
        ∃ c > 0, ∃ y : ℝ → ℝ,
          ContDiffOn ℝ 2 y (openPosInterval R) ∧
          (∀ r ∈ openPosInterval R, 0 < y r) ∧
          ∀ r ∈ openPosInterval R, iteratedDeriv 2 y r + r⁻¹ * deriv y r + c * P r * y r = 0) :=
  rfl

/-- Logical equivalence characterization of `IsHardyImprovingPotential`. -/
@[simp, grind =]
theorem isHardyImprovingPotential_iff {P : ℝ → ℝ} {R : ℝ≥0∞} :
    IsHardyImprovingPotential P R ↔
      ContDiffOn ℝ 1 P (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 ≤ P r) ∧
        ∃ c > 0, ∃ y : ℝ → ℝ,
          ContDiffOn ℝ 2 y (openPosInterval R) ∧
          (∀ r ∈ openPosInterval R, 0 < y r) ∧
          ∀ r ∈ openPosInterval R, iteratedDeriv 2 y r + r⁻¹ * deriv y r + c * P r * y r = 0 :=
  Iff.rfl

/-- Integrating-factor equivalence on `(0, R)`: for `y ∈ C^2((0, R))` and `r ∈ (0, R)`,
`y''(r) + r⁻¹ y'(r) + c P(r) y(r) = 0` holds if and only if
`-(s ↦ s y'(s))'(r) - c r P(r) y(r) = 0`. -/
theorem hardyImproving_ode_iff_sturmLiouville
    {P y : ℝ → ℝ} {R : ℝ≥0∞} {c r : ℝ}
    (hy : ContDiffOn ℝ 2 y (openPosInterval R))
    (hr : r ∈ openPosInterval R) :
    iteratedDeriv 2 y r + r⁻¹ * deriv y r + c * P r * y r = 0 ↔
      -deriv (fun s ↦ s * deriv y s) r - c * r * P r * y r = 0 := by
  have hopen := isOpen_openPosInterval R
  have hdy := differentiableAt_deriv_of_contDiffOn_two hopen hy hr
  have hprod : deriv (fun s ↦ s * deriv y s) r = deriv y r + r * iteratedDeriv 2 y r := by
    rw [← deriv_deriv_eq_iteratedDeriv_two]
    have hd := ((hasDerivAt_id r).fun_mul hdy.hasDerivAt).deriv
    simpa using hd
  rw [hprod]
  have hr_ne : r ≠ 0 := (pos_of_mem_openPosInterval hr).ne'
  field_simp [hr_ne]
  constructor <;> intro h <;> linarith

/-- Every Hardy improving potential `P` on `(0, R)` yields a Bessel pair `(r, c r P(r))` on
`(0, R)` for some `c > 0`. -/
theorem IsHardyImprovingPotential.exists_isBesselPairOn
    {P : ℝ → ℝ} {R : ℝ≥0∞} (hP : IsHardyImprovingPotential P R) :
    ∃ c > 0, IsBesselPairOn (fun r ↦ r) (fun r ↦ c * r * P r) R := by
  rcases hP with ⟨hP_cd, -, c, hc, y, hy, hy_pos, hy_ode⟩
  have hopen := isOpen_openPosInterval R
  refine ⟨c, hc, ?_⟩
  rw [isBesselPairOn_iff]
  refine ⟨y, ?_⟩
  rw [hasBesselSolutionOn_iff]
  have hdy : ContDiffOn ℝ 1 (deriv y) (openPosInterval R) := hy.deriv_of_isOpen hopen (by norm_num)
  refine ⟨contDiffOn_id, (contDiffOn_const.mul contDiffOn_id).mul hP_cd, hy.of_le one_le_two,
    hy_pos, differentiableOn_id.mul (hdy.differentiableOn one_ne_zero), fun r hr ↦ ?_⟩
  have hst := (hardyImproving_ode_iff_sturmLiouville (P := P) (c := c) hy hr).mp (hy_ode r hr)
  linarith

private lemma integral_openPosInterval_sturmLiouville_of_pos
    {R : ℝ≥0∞} (hR : 0 < R) {A g u : ℝ → ℝ}
    (hA_cont : ContinuousOn A (openPosInterval R))
    (hA_nonneg : ∀ x ∈ openPosInterval R, 0 ≤ A x)
    (hg_cont : ContinuousOn g (openPosInterval R))
    (hu : ContDiffOn ℝ 1 u (openPosInterval R))
    (hu_ne : ∀ x ∈ openPosInterval R, u x ≠ 0)
    (hdiff : DifferentiableOn ℝ (fun x ↦ A x * deriv u x) (openPosInterval R))
    (hode : ∀ x ∈ openPosInterval R, -deriv (fun y ↦ A y * deriv u y) x - g x * u x = 0)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ openPosInterval R) :
    IntegrableOn (fun x ↦ g x * ‖f x‖ ^ 2) (openPosInterval R) ∧
      IntegrableOn (fun x ↦ A x * ‖deriv f x‖ ^ 2) (openPosInterval R) ∧
      ∫ x in openPosInterval R, g x * ‖f x‖ ^ 2 ≤
        ∫ x in openPosInterval R, A x * ‖deriv f x‖ ^ 2 := by
  obtain ⟨b, hb_pos, hb_eq⟩ := exists_erealOpenInterval_eq_openPosInterval hR
  let a₁ : ℝ → ℝ := fun x ↦ Real.sqrt (A x)
  have ha₁_cont : ContinuousOn a₁ (erealOpenInterval 0 b) := by
    rw [hb_eq]; exact Real.continuous_sqrt.comp_continuousOn hA_cont
  have hsq : ∀ x ∈ erealOpenInterval 0 b, a₁ x ^ 2 = A x := fun x hx ↦
    Real.sq_sqrt (hA_nonneg x (hb_eq ▸ hx))
  have hprod_eq : Set.EqOn (fun x ↦ a₁ x ^ 2 * deriv u x) (fun x ↦ A x * deriv u x)
      (erealOpenInterval 0 b) := fun x hx ↦ by
    change a₁ x ^ 2 * deriv u x = A x * deriv u x
    rw [hsq x hx]
  have hdiff' : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x) (erealOpenInterval 0 b) := by
    refine DifferentiableOn.congr ?_ hprod_eq
    rwa [hb_eq]
  have hode' : ∀ x ∈ erealOpenInterval 0 b,
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - g x * u x = 0 := by
    intro x hx
    have hev : (fun y ↦ a₁ y ^ 2 * deriv u y) =ᶠ[𝓝 x] fun y ↦ A y * deriv u y :=
      hprod_eq.eventuallyEq_of_mem ((isOpen_erealOpenInterval 0 b).mem_nhds hx)
    rw [hev.deriv_eq]
    exact hode x (hb_eq ▸ hx)
  have hg_cont' : ContinuousOn g (erealOpenInterval 0 b) := by rwa [hb_eq]
  have hu' : ContDiffOn ℝ 1 u (erealOpenInterval 0 b) := by rwa [hb_eq]
  have hu_ne' : ∀ x ∈ erealOpenInterval 0 b, u x ≠ 0 := by rwa [hb_eq]
  have ht' : tsupport f ⊆ erealOpenInterval 0 b := by rwa [hb_eq]
  obtain ⟨hint_g, hint_a₁, hineq⟩ :=
    integral_first_order_of_sturmLiouville hb_pos ha₁_cont hg_cont' hu' hu_ne' hdiff' hode'
      hf hsupp ht'
  have hrhs_congr : Set.EqOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2)
      (fun x ↦ A x * ‖deriv f x‖ ^ 2) (erealOpenInterval 0 b) := fun x hx ↦ by
    change a₁ x ^ 2 * ‖deriv f x‖ ^ 2 = A x * ‖deriv f x‖ ^ 2
    rw [hsq x hx]
  have hint_A : IntegrableOn (fun x ↦ A x * ‖deriv f x‖ ^ 2) (erealOpenInterval 0 b) :=
    hint_a₁.congr_fun hrhs_congr (measurableSet_erealOpenInterval 0 b)
  rw [setIntegral_congr_fun (measurableSet_erealOpenInterval 0 b) hrhs_congr] at hineq
  rw [hb_eq] at hint_g hint_A hineq
  exact ⟨hint_g, hint_A, hineq⟩

/-- Weighted first-order integral inequality associated with a Hardy improving potential `P` on
`(0, R)`: there exists `c > 0` such that for every smooth compactly supported `f : ℝ → 𝕜` with
`tsupport f ⊆ (0, R)`, both integrals are finite and
`c * ∫_{(0, R)} x P(x) ‖f(x)‖^2 dx ≤ ∫_{(0, R)} x ‖f'(x)‖^2 dx`. -/
theorem exists_integral_weighted_le_of_isHardyImprovingPotential
    {P : ℝ → ℝ} {R : ℝ≥0∞} (hP : IsHardyImprovingPotential P R) :
    ∃ c > 0, ∀ {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜},
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ openPosInterval R →
      IntegrableOn (fun x ↦ x * P x * ‖f x‖ ^ 2) (openPosInterval R) ∧
        IntegrableOn (fun x ↦ x * ‖deriv f x‖ ^ 2) (openPosInterval R) ∧
        c * ∫ x in openPosInterval R, x * P x * ‖f x‖ ^ 2 ≤
          ∫ x in openPosInterval R, x * ‖deriv f x‖ ^ 2 := by
  rcases hP with ⟨hP_cd, -, c, hc, y, hy, hy_pos, hy_ode⟩
  refine ⟨c, hc, fun {𝕜} _ {f} hf hsupp ht ↦ ?_⟩
  rcases eq_or_ne R 0 with rfl | hR_ne
  · simp [openPosInterval_zero, integrableOn_empty]
  · have hR_pos : 0 < R := pos_iff_ne_zero.mpr hR_ne
    have hopen := isOpen_openPosInterval R
    have hdy : ContDiffOn ℝ 1 (deriv y) (openPosInterval R) :=
      hy.deriv_of_isOpen hopen (by norm_num)
    have hdiff : DifferentiableOn ℝ (fun x ↦ x * deriv y x) (openPosInterval R) :=
      differentiableOn_id.mul (hdy.differentiableOn one_ne_zero)
    have hode : ∀ x ∈ openPosInterval R,
        -deriv (fun s ↦ s * deriv y s) x - (c * x * P x) * y x = 0 := fun x hx ↦
      (hardyImproving_ode_iff_sturmLiouville (P := P) (c := c) hy hx).mp (hy_ode x hx)
    obtain ⟨hint_cg, hint_x, hineq⟩ :=
      integral_openPosInterval_sturmLiouville_of_pos (A := fun x ↦ x)
        (g := fun x ↦ c * x * P x) hR_pos continuousOn_id
        (fun x hx ↦ (pos_of_mem_openPosInterval hx).le)
        ((continuousOn_const.mul continuousOn_id).mul hP_cd.continuousOn)
        (hy.of_le one_le_two) (fun x hx ↦ (hy_pos x hx).ne') hdiff hode hf hsupp ht
    have hmul_eq : (fun x ↦ x * P x * ‖f x‖ ^ 2) =
        fun x ↦ c⁻¹ * ((c * x * P x) * ‖f x‖ ^ 2) := by
      ext x; field_simp [hc.ne']
    have hint_g : IntegrableOn (fun x ↦ x * P x * ‖f x‖ ^ 2) (openPosInterval R) := by
      rw [hmul_eq]; exact hint_cg.const_mul c⁻¹
    have hint_scale : ∫ x in openPosInterval R, (c * x * P x) * ‖f x‖ ^ 2 =
        c * ∫ x in openPosInterval R, x * P x * ‖f x‖ ^ 2 := by
      have hfn : (fun x ↦ (c * x * P x) * ‖f x‖ ^ 2) =
          fun x ↦ c * (x * P x * ‖f x‖ ^ 2) := by ext x; ring
      rw [hfn, integral_const_mul]
    rw [hint_scale] at hineq
    exact ⟨hint_g, hint_x, hineq⟩

/-- Weighted first-order integral inequality for bundled test functions
`f ∈ 𝓓(⟨openPosInterval R, isOpen_openPosInterval R⟩, ℂ)` from `IsHardyImprovingPotential P R`. -/
theorem exists_integral_weighted_le_testFunction_of_isHardyImprovingPotential
    {P : ℝ → ℝ} {R : ℝ≥0∞} (hP : IsHardyImprovingPotential P R) :
    ∃ c > 0, ∀ f : 𝓓(⟨openPosInterval R, isOpen_openPosInterval R⟩, ℂ),
      IntegrableOn (fun x ↦ x * P x * ‖(f : ℝ → ℂ) x‖ ^ 2) (openPosInterval R) ∧
        IntegrableOn (fun x ↦ x * ‖deriv (f : ℝ → ℂ) x‖ ^ 2) (openPosInterval R) ∧
        c * ∫ x in openPosInterval R, x * P x * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
          ∫ x in openPosInterval R, x * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_integral_weighted_le_of_isHardyImprovingPotential hP
  exact ⟨c, hc, fun f ↦ h f.contDiff f.hasCompactSupport f.tsupport_subset⟩

private lemma liouville_second_deriv_identity
    {P y : ℝ → ℝ} {R : ℝ≥0∞} {c x : ℝ}
    (hy : ContDiffOn ℝ 2 y (openPosInterval R))
    (hx : x ∈ openPosInterval R) :
    -iteratedDeriv 2 (fun s ↦ s ^ (1 / 2 : ℝ) * y s) x -
        ((2 * x)⁻¹ ^ 2 + c * P x) * (x ^ (1 / 2 : ℝ) * y x) =
      -x ^ (1 / 2 : ℝ) * (iteratedDeriv 2 y x + x⁻¹ * deriv y x + c * P x * y x) := by
  have hopen := isOpen_openPosInterval R
  have hx_pos := pos_of_mem_openPosInterval hx
  have hdu_eq : Set.EqOn (deriv (fun s ↦ s ^ (1 / 2 : ℝ) * y s))
      (fun s ↦ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) * y s + s ^ (1 / 2 : ℝ) * deriv y s)
      (openPosInterval R) := by
    intro s hs
    have hy_at := (differentiableAt_of_contDiffOn_one hopen (hy.of_le one_le_two) hs).hasDerivAt
    have hr_at := Real.hasDerivAt_rpow_const (x := s) (p := (1 / 2 : ℝ))
      (Or.inl (pos_of_mem_openPosInterval hs).ne')
    have hd := (hr_at.fun_mul hy_at).deriv
    change deriv (fun s ↦ s ^ (1 / 2 : ℝ) * y s) s = _
    rw [hd, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hdu_ev : deriv (fun s ↦ s ^ (1 / 2 : ℝ) * y s) =ᶠ[𝓝 x]
      fun s ↦ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) * y s + s ^ (1 / 2 : ℝ) * deriv y s :=
    hdu_eq.eventuallyEq_of_mem (hopen.mem_nhds hx)
  have hy_at := (differentiableAt_of_contDiffOn_one hopen (hy.of_le one_le_two) hx).hasDerivAt
  have hdy_at := (differentiableAt_deriv_of_contDiffOn_two hopen hy hx).hasDerivAt
  have hr_neg := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx_pos.ne')
  have hr_pos := Real.hasDerivAt_rpow_const (x := x) (p := (1 / 2 : ℝ)) (Or.inl hx_pos.ne')
  have hd2 :=
    (((hr_neg.const_mul (1 / 2 : ℝ)).fun_mul hy_at).fun_add (hr_pos.fun_mul hdy_at)).deriv
  rw [← deriv_deriv_eq_iteratedDeriv_two, hdu_ev.deriv_eq, hd2,
    deriv_deriv_eq_iteratedDeriv_two,
    show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hr1 : x ^ (-(1 / 2 : ℝ)) = x⁻¹ * x ^ (1 / 2 : ℝ) := by
    rw [show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hx_pos]
    norm_num
  have hr3 : x ^ (-(3 / 2 : ℝ)) = x⁻¹ ^ 2 * x ^ (1 / 2 : ℝ) := by
    have hinv2 : x⁻¹ ^ 2 = x ^ (-2 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx_pos.le]
      norm_num
    rw [hinv2, ← Real.rpow_add hx_pos]
    norm_num
  rw [hr3, hr1]
  have hx_ne : x ≠ 0 := hx_pos.ne'
  field_simp [hx_ne]
  ring

/-- Liouville-transform solution equivalence on `(0, R)`: a function `y` is `C²`, strictly
positive, and solves `y''(r) + r⁻¹ y'(r) + c P(r) y(r) = 0` on `(0, R)` if and only if
`u(x) = x^{1/2} y(x)` is `C²`, strictly positive, and solves
`-u''(x) - ((2x)^{-2} + c P(x)) u(x) = 0` on `(0, R)`. -/
theorem hardyImproving_solution_iff_liouville
    {P y : ℝ → ℝ} {R : ℝ≥0∞} {c : ℝ} :
    (ContDiffOn ℝ 2 y (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 < y r) ∧
        ∀ r ∈ openPosInterval R, iteratedDeriv 2 y r + r⁻¹ * deriv y r + c * P r * y r = 0) ↔
      (ContDiffOn ℝ 2 (fun x ↦ x ^ (1 / 2 : ℝ) * y x) (openPosInterval R) ∧
        (∀ x ∈ openPosInterval R, 0 < x ^ (1 / 2 : ℝ) * y x) ∧
        ∀ x ∈ openPosInterval R,
          -iteratedDeriv 2 (fun s ↦ s ^ (1 / 2 : ℝ) * y s) x -
            ((2 * x)⁻¹ ^ 2 + c * P x) * (x ^ (1 / 2 : ℝ) * y x) = 0) := by
  constructor
  · rintro ⟨hy, hy_pos, hy_ode⟩
    refine ⟨(contDiffOn_rpow_openPosInterval R (1 / 2 : ℝ) 2).mul hy,
      fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (pos_of_mem_openPosInterval hx) _) (hy_pos x hx),
      fun x hx ↦ ?_⟩
    rw [liouville_second_deriv_identity hy hx, hy_ode x hx, mul_zero]
  · rintro ⟨hu, hu_pos, hu_ode⟩
    have hy : ContDiffOn ℝ 2 y (openPosInterval R) := by
      refine ((contDiffOn_rpow_openPosInterval R (-(1 / 2 : ℝ)) 2).mul hu).congr fun x hx ↦ ?_
      change y x = x ^ (-(1 / 2 : ℝ)) * (x ^ (1 / 2 : ℝ) * y x)
      rw [← mul_assoc, ← Real.rpow_add (pos_of_mem_openPosInterval hx),
        show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, one_mul]
    refine ⟨hy, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · exact pos_of_mul_pos_right (hu_pos r hr)
        (Real.rpow_pos_of_pos (pos_of_mem_openPosInterval hr) _).le
    · have hid := liouville_second_deriv_identity (P := P) (c := c) hy hr
      rw [hu_ode r hr] at hid
      have hr_ne : -r ^ (1 / 2 : ℝ) ≠ 0 :=
        neg_ne_zero.mpr (Real.rpow_pos_of_pos (pos_of_mem_openPosInterval hr) _).ne'
      exact (mul_eq_zero.mp hid.symm).resolve_left hr_ne

/-- Liouville-transform characterization of `IsHardyImprovingPotential`: `P` is a
Hardy improving potential on `(0, R)` if and only if `P` is `C¹` and nonnegative on `(0, R)` and
there exist `c > 0` and a strictly positive `C²` solution `u` on `(0, R)` to
`-u''(x) - ((2x)^{-2} + c P(x)) u(x) = 0`. -/
theorem isHardyImprovingPotential_iff_liouville {P : ℝ → ℝ} {R : ℝ≥0∞} :
    IsHardyImprovingPotential P R ↔
      ContDiffOn ℝ 1 P (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 ≤ P r) ∧
        ∃ c > 0, ∃ u : ℝ → ℝ,
          ContDiffOn ℝ 2 u (openPosInterval R) ∧
          (∀ x ∈ openPosInterval R, 0 < u x) ∧
          ∀ x ∈ openPosInterval R,
            -iteratedDeriv 2 u x - ((2 * x)⁻¹ ^ 2 + c * P x) * u x = 0 := by
  rw [isHardyImprovingPotential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun c ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun x ↦ x ^ (1 / 2 : ℝ) * y x, hardyImproving_solution_iff_liouville.mp hy⟩
  · rintro ⟨u, hu_cd, hu_pos, hu_ode⟩
    let y : ℝ → ℝ := fun r ↦ r ^ (-(1 / 2 : ℝ)) * u r
    have heq_pt : ∀ x ∈ openPosInterval R, x ^ (1 / 2 : ℝ) * y x = u x := fun x hx ↦ by
      dsimp only [y]
      rw [← mul_assoc, ← Real.rpow_add (pos_of_mem_openPosInterval hx),
        show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul]
    have heq : Set.EqOn (fun x ↦ x ^ (1 / 2 : ℝ) * y x) u (openPosInterval R) := heq_pt
    refine ⟨y, hardyImproving_solution_iff_liouville.mpr ⟨hu_cd.congr heq,
      fun x hx ↦ by rw [heq_pt x hx]; exact hu_pos x hx, fun x hx ↦ ?_⟩⟩
    have hev := heq.eventuallyEq_of_mem ((isOpen_openPosInterval R).mem_nhds hx)
    rw [hev.iteratedDeriv_eq 2, heq_pt x hx]
    exact hu_ode x hx

/-- Improved unweighted Hardy inequality from `IsHardyImprovingPotential P R`: there exists `c > 0`
such that for every smooth compactly supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, R)`, both
integrals are finite and
`∫_{(0, R)} ((2x)^{-2} + c P(x)) ‖f(x)‖^2 dx ≤ ∫_{(0, R)} ‖f'(x)‖^2 dx`. -/
theorem exists_integral_hardy_improve_le
    {P : ℝ → ℝ} {R : ℝ≥0∞} (hP : IsHardyImprovingPotential P R) :
    ∃ c > 0, ∀ {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜},
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ openPosInterval R →
      IntegrableOn (fun x ↦ ((2 * x)⁻¹ ^ 2 + c * P x) * ‖f x‖ ^ 2) (openPosInterval R) ∧
        IntegrableOn (fun x ↦ ‖deriv f x‖ ^ 2) (openPosInterval R) ∧
        ∫ x in openPosInterval R, ((2 * x)⁻¹ ^ 2 + c * P x) * ‖f x‖ ^ 2 ≤
          ∫ x in openPosInterval R, ‖deriv f x‖ ^ 2 := by
  obtain ⟨hP_cd, -, c, hc, u, hu_cd, hu_pos, hu_ode⟩ :=
    isHardyImprovingPotential_iff_liouville.mp hP
  refine ⟨c, hc, fun {𝕜} _ {f} hf hsupp ht ↦ ?_⟩
  rcases eq_or_ne R 0 with rfl | hR_ne
  · simp [openPosInterval_zero, integrableOn_empty]
  · have hR_pos : 0 < R := pos_iff_ne_zero.mpr hR_ne
    have hopen := isOpen_openPosInterval R
    have hg_cont : ContinuousOn (fun x ↦ (2 * x)⁻¹ ^ 2 + c * P x) (openPosInterval R) :=
      (((continuousOn_const.mul continuousOn_id).inv₀
        fun x hx ↦ mul_ne_zero two_ne_zero (pos_of_mem_openPosInterval hx).ne').pow 2).add
        (continuousOn_const.mul hP_cd.continuousOn)
    have hdu : ContDiffOn ℝ 1 (deriv u) (openPosInterval R) :=
      hu_cd.deriv_of_isOpen hopen (by norm_num)
    have hdiff : DifferentiableOn ℝ (fun x ↦ (1 : ℝ) * deriv u x) (openPosInterval R) := by
      simpa using hdu.differentiableOn one_ne_zero
    have hode : ∀ x ∈ openPosInterval R,
        -deriv (fun y ↦ (1 : ℝ) * deriv u y) x - ((2 * x)⁻¹ ^ 2 + c * P x) * u x = 0 := by
      intro x hx
      simpa [deriv_deriv_eq_iteratedDeriv_two] using hu_ode x hx
    obtain ⟨hint_g, hint_one, hineq⟩ :=
      integral_openPosInterval_sturmLiouville_of_pos (A := fun _ ↦ (1 : ℝ))
        (g := fun x ↦ (2 * x)⁻¹ ^ 2 + c * P x) hR_pos continuousOn_const
        (fun _ _ ↦ zero_le_one) hg_cont (hu_cd.of_le one_le_two) (fun x hx ↦ (hu_pos x hx).ne')
        hdiff hode hf hsupp ht
    refine ⟨hint_g, ?_, ?_⟩
    · simpa only [one_mul] using hint_one
    · simpa only [one_mul] using hineq

/-- Improved unweighted Hardy inequality for bundled test functions
`f ∈ 𝓓(⟨openPosInterval R, isOpen_openPosInterval R⟩, ℂ)` from `IsHardyImprovingPotential P R`. -/
theorem exists_integral_hardy_improve_le_testFunction
    {P : ℝ → ℝ} {R : ℝ≥0∞} (hP : IsHardyImprovingPotential P R) :
    ∃ c > 0, ∀ f : 𝓓(⟨openPosInterval R, isOpen_openPosInterval R⟩, ℂ),
      IntegrableOn (fun x ↦ ((2 * x)⁻¹ ^ 2 + c * P x) * ‖(f : ℝ → ℂ) x‖ ^ 2)
          (openPosInterval R) ∧
        IntegrableOn (fun x ↦ ‖deriv (f : ℝ → ℂ) x‖ ^ 2) (openPosInterval R) ∧
        ∫ x in openPosInterval R, ((2 * x)⁻¹ ^ 2 + c * P x) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
          ∫ x in openPosInterval R, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := exists_integral_hardy_improve_le hP
  exact ⟨c, hc, fun f ↦ h f.contDiff f.hasCompactSupport f.tsupport_subset⟩

/-- General perturbative Sturm–Liouville improvement on `erealOpenInterval a b` (`a < b`): if
`a_1, g_0, h` are continuous on `(a, b)` with `h ≥ 0` on `(a, b)` and
`-(a_1^2 u')' - (g_0 + h) u = 0` admits a nonvanishing `C¹` solution `u` with `a_1^2 u'`
differentiable on `(a, b)`, then for every smooth compactly supported `f : ℝ → 𝕜` with
`tsupport f ⊆ (a, b)`, all three integrals are finite and
`∫_{(a, b)} g_0 ‖f‖^2 ≤ ∫_{(a, b)} (g_0 + h) ‖f‖^2 ≤ ∫_{(a, b)} a_1^2 ‖f'‖^2`. -/
theorem integral_perturbative_sturmLiouville_le
    {a b : EReal} (hab : a < b) {a₁ g₀ h u : ℝ → ℝ}
    (ha₁ : ContinuousOn a₁ (erealOpenInterval a b))
    (hg₀ : ContinuousOn g₀ (erealOpenInterval a b))
    (hh : ContinuousOn h (erealOpenInterval a b))
    (hh_nonneg : ∀ x ∈ erealOpenInterval a b, 0 ≤ h x)
    (hu : ContDiffOn ℝ 1 u (erealOpenInterval a b))
    (hu_ne : ∀ x ∈ erealOpenInterval a b, u x ≠ 0)
    (hdiff : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x) (erealOpenInterval a b))
    (hode : ∀ x ∈ erealOpenInterval a b,
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - (g₀ x + h x) * u x = 0)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ g₀ x * ‖f x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ (g₀ x + h x) * ‖f x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ a₁ x ^ 2 * ‖deriv f x‖ ^ 2) (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b, g₀ x * ‖f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, (g₀ x + h x) * ‖f x‖ ^ 2 ∧
      ∫ x in erealOpenInterval a b, (g₀ x + h x) * ‖f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, a₁ x ^ 2 * ‖deriv f x‖ ^ 2 := by
  obtain ⟨hint_gh, hint_a₁, hineq⟩ :=
    integral_first_order_of_sturmLiouville hab ha₁ (hg₀.add hh) hu hu_ne hdiff hode hf hsupp ht
  obtain ⟨α, β, _, hIcc, _, hzero⟩ :=
    exists_Icc_subset_erealOpenInterval_of_tsupport hab hsupp ht
  have hint_g₀ : IntegrableOn (fun x ↦ g₀ x * ‖f x‖ ^ 2) (erealOpenInterval a b) := by
    have hcont : ContinuousOn (fun x ↦ g₀ x * ‖f x‖ ^ 2) (erealOpenInterval a b) :=
      hg₀.mul ((hf.continuous.norm.pow 2).continuousOn)
    exact (((hcont.mono hIcc).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self).of_forall_sdiff_eq_zero (measurableSet_erealOpenInterval a b)
      fun x hx ↦ by
        have hfx : f x = 0 := (hzero x fun hm ↦ hx.2 ⟨hm.1, hm.2.le⟩).eq_of_nhds
        simp [hfx]
  have hmono : ∫ x in erealOpenInterval a b, g₀ x * ‖f x‖ ^ 2 ≤
      ∫ x in erealOpenInterval a b, (g₀ x + h x) * ‖f x‖ ^ 2 := by
    refine setIntegral_mono_on hint_g₀ hint_gh (measurableSet_erealOpenInterval a b) fun x hx ↦ ?_
    nlinarith [hh_nonneg x hx, sq_nonneg ‖f x‖]
  exact ⟨hint_g₀, hint_gh, hint_a₁, hmono, hineq⟩

/-- Bundled test-function specialization of `integral_perturbative_sturmLiouville_le` on
`𝓓(erealOpens a b, ℂ)`. -/
theorem integral_perturbative_sturmLiouville_le_testFunction
    {a b : EReal} (hab : a < b) {a₁ g₀ h u : ℝ → ℝ}
    (ha₁ : ContinuousOn a₁ (erealOpenInterval a b))
    (hg₀ : ContinuousOn g₀ (erealOpenInterval a b))
    (hh : ContinuousOn h (erealOpenInterval a b))
    (hh_nonneg : ∀ x ∈ erealOpenInterval a b, 0 ≤ h x)
    (hu : ContDiffOn ℝ 1 u (erealOpenInterval a b))
    (hu_ne : ∀ x ∈ erealOpenInterval a b, u x ≠ 0)
    (hdiff : DifferentiableOn ℝ (fun x ↦ a₁ x ^ 2 * deriv u x) (erealOpenInterval a b))
    (hode : ∀ x ∈ erealOpenInterval a b,
      -deriv (fun y ↦ a₁ y ^ 2 * deriv u y) x - (g₀ x + h x) * u x = 0)
    (f : 𝓓(erealOpens a b, ℂ)) :
    IntegrableOn (fun x ↦ g₀ x * ‖(f : ℝ → ℂ) x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ (g₀ x + h x) * ‖(f : ℝ → ℂ) x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ a₁ x ^ 2 * ‖deriv (f : ℝ → ℂ) x‖ ^ 2) (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b, g₀ x * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, (g₀ x + h x) * ‖(f : ℝ → ℂ) x‖ ^ 2 ∧
      ∫ x in erealOpenInterval a b, (g₀ x + h x) * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, a₁ x ^ 2 * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  integral_perturbative_sturmLiouville_le hab ha₁ hg₀ hh hh_nonneg hu hu_ne hdiff hode
    f.contDiff f.hasCompactSupport f.tsupport_subset

/-- Positive benchmark witness for `IsHardyImprovingPotential`: the logarithmic
potential `P(r) = (r log(e / r))^{-2}` is a Hardy improving potential on `(0, 1)`, witnessed by
`c = 1 / 4` and `y(r) = (log(e / r))^{1/2}`. -/
theorem isHardyImprovingPotential_inv_mul_log_sq_one :
    IsHardyImprovingPotential (fun r ↦ (r * Real.log (Real.exp 1 / r)) ^ (-2 : ℝ))
      (ENNReal.ofReal 1) := by
  let U := openPosInterval (ENNReal.ofReal 1)
  have hU_eq : U = Set.Ioo 0 1 := openPosInterval_ofReal zero_le_one
  have hU_open : IsOpen U := isOpen_openPosInterval (ENNReal.ofReal 1)
  have hlog_pos : ∀ r ∈ U, 0 < Real.log (Real.exp 1 / r) := by
    intro r hr
    rw [hU_eq, Set.mem_Ioo] at hr
    have hlog_neg : Real.log r < 0 := Real.log_neg hr.1 hr.2
    rw [Real.log_div (Real.exp_pos 1).ne' hr.1.ne', Real.log_exp]
    linarith
  have hlog_cd : ∀ n : ℕ, ContDiffOn ℝ n (fun r ↦ Real.log (Real.exp 1 / r)) U := by
    intro n r hr
    have hr_pos := pos_of_mem_openPosInterval hr
    have hdiv_cd : ContDiffAt ℝ n (fun s ↦ Real.exp 1 / s) r :=
      contDiffAt_const.div contDiffAt_id hr_pos.ne'
    have hdiv_pos : Real.exp 1 / r ≠ 0 := div_ne_zero (Real.exp_pos 1).ne' hr_pos.ne'
    exact (Real.contDiffAt_log.mpr hdiv_pos).comp r hdiv_cd |>.contDiffWithinAt
  have hP_cd : ContDiffOn ℝ 1 (fun r ↦ (r * Real.log (Real.exp 1 / r)) ^ (-2 : ℝ)) U := by
    intro r hr
    have hprod_ne : r * Real.log (Real.exp 1 / r) ≠ 0 :=
      mul_ne_zero (pos_of_mem_openPosInterval hr).ne' (hlog_pos r hr).ne'
    have hprod_cd : ContDiffAt ℝ 1 (fun s ↦ s * Real.log (Real.exp 1 / s)) r :=
      contDiffAt_id.mul ((hlog_cd 1).contDiffAt (hU_open.mem_nhds hr))
    exact (Real.contDiffAt_rpow_const_of_ne hprod_ne).comp r hprod_cd |>.contDiffWithinAt
  have hP_nonneg : ∀ r ∈ U, 0 ≤ (r * Real.log (Real.exp 1 / r)) ^ (-2 : ℝ) := fun r hr ↦
    Real.rpow_nonneg (mul_pos (pos_of_mem_openPosInterval hr) (hlog_pos r hr)).le _
  let y : ℝ → ℝ := fun r ↦ Real.log (Real.exp 1 / r) ^ (1 / 2 : ℝ)
  have hy_cd : ContDiffOn ℝ 2 y U := by
    intro r hr
    exact (Real.contDiffAt_rpow_const_of_ne (hlog_pos r hr).ne').comp r
      ((hlog_cd 2).contDiffAt (hU_open.mem_nhds hr)) |>.contDiffWithinAt
  have hy_pos : ∀ r ∈ U, 0 < y r := fun r hr ↦ Real.rpow_pos_of_pos (hlog_pos r hr) _
  have hlog_deriv : ∀ r ∈ U, HasDerivAt (fun s ↦ Real.log (Real.exp 1 / s)) (-r⁻¹) r := by
    intro r hr
    have hev : (fun s ↦ Real.log (Real.exp 1 / s)) =ᶠ[𝓝 r] fun s ↦ 1 - Real.log s := by
      filter_upwards [hU_open.mem_nhds hr] with s hs
      rw [Real.log_div (Real.exp_pos 1).ne' (pos_of_mem_openPosInterval hs).ne', Real.log_exp]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert (hasDerivAt_const r (1 : ℝ)).fun_sub
      (Real.hasDerivAt_log (pos_of_mem_openPosInterval hr).ne') using 1
    ring
  have hprod_eq : Set.EqOn (fun s ↦ s * deriv y s)
      (fun s ↦ -(1 / 2 : ℝ) * Real.log (Real.exp 1 / s) ^ (-(1 / 2 : ℝ))) U := by
    intro s hs
    have hdy : HasDerivAt y
        ((1 / 2 : ℝ) * Real.log (Real.exp 1 / s) ^ ((1 / 2 : ℝ) - 1) * (-s⁻¹)) s :=
      HasDerivAt.comp s
        (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (hlog_pos s hs).ne'))
        (hlog_deriv s hs)
    change s * deriv y s = _
    rw [hdy.deriv, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    have hs_ne : s ≠ 0 := (pos_of_mem_openPosInterval hs).ne'
    field_simp [hs_ne]
  rw [isHardyImprovingPotential_iff]
  refine ⟨hP_cd, hP_nonneg, 1 / 4, by norm_num, y, hy_cd, hy_pos, fun r hr ↦ ?_⟩
  have hr_pos := pos_of_mem_openPosInterval hr
  rw [hardyImproving_ode_iff_sturmLiouville
    (P := fun s ↦ (s * Real.log (Real.exp 1 / s)) ^ (-2 : ℝ)) (c := 1 / 4) hy_cd hr]
  have hev := hprod_eq.eventuallyEq_of_mem (hU_open.mem_nhds hr)
  rw [hev.deriv_eq]
  have hd2 : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.log (Real.exp 1 / s) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (-(1 / 2 : ℝ) * Real.log (Real.exp 1 / r) ^ (-(1 / 2 : ℝ) - 1) * (-r⁻¹)))
      r :=
    (HasDerivAt.comp r
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hlog_pos r hr).ne'))
      (hlog_deriv r hr)).const_mul (-(1 / 2 : ℝ))
  rw [hd2.deriv, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  have hL_pos : 0 < Real.log (Real.exp 1 / r) := hlog_pos r hr
  have hP_val : (r * Real.log (Real.exp 1 / r)) ^ (-2 : ℝ) =
      r⁻¹ ^ 2 * Real.log (Real.exp 1 / r) ^ (-2 : ℝ) := by
    rw [Real.mul_rpow hr_pos.le hL_pos.le]
    have hr2 : r ^ (-2 : ℝ) = r⁻¹ ^ 2 := by
      rw [inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr_pos.le]
      norm_num
    rw [hr2]
  have hL_mul : Real.log (Real.exp 1 / r) ^ (-2 : ℝ) * y r =
      Real.log (Real.exp 1 / r) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [y]
    rw [← Real.rpow_add hL_pos]
    norm_num
  rw [hP_val]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  calc
    -(-(1 / 2 : ℝ) * (-(1 / 2 : ℝ) * Real.log (Real.exp 1 / r) ^ (-(3 / 2 : ℝ)) * -r⁻¹)) -
        1 / 4 * r * (r⁻¹ ^ 2 * Real.log (Real.exp 1 / r) ^ (-2 : ℝ)) * y r
      = (1 / 4 : ℝ) * r⁻¹ * Real.log (Real.exp 1 / r) ^ (-(3 / 2 : ℝ)) -
          1 / 4 * (r * r⁻¹ ^ 2) * (Real.log (Real.exp 1 / r) ^ (-2 : ℝ) * y r) := by ring
    _ = (1 / 4 : ℝ) * r⁻¹ * Real.log (Real.exp 1 / r) ^ (-(3 / 2 : ℝ)) -
          1 / 4 * r⁻¹ * Real.log (Real.exp 1 / r) ^ (-(3 / 2 : ℝ)) := by
        rw [hL_mul]
        have hrr : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hr_ne]
        rw [hrr]
    _ = 0 := by ring

/-- Negative benchmark witness for `IsHardyImprovingPotential`: the constant
potential `P(r) = 1` is not a Hardy improving potential on `(0, ∞)` (`R = ⊤`), by Sturm comparison
for `-u'' - ((2x)^{-2} + c) u = 0` on `[π / √c, 2π / √c] ⊆ (0, ∞)`. -/
theorem not_isHardyImprovingPotential_one_top :
    ¬ IsHardyImprovingPotential (fun _ ↦ 1) ⊤ := by
  intro h
  obtain ⟨-, -, c, hc, u, hu_cd, hu_pos, hu_ode⟩ := isHardyImprovingPotential_iff_liouville.mp h
  rw [openPosInterval_top] at hu_cd hu_pos hu_ode
  let k : ℝ := Real.sqrt c
  have hk : 0 < k := Real.sqrt_pos.mpr hc
  have hk_ne : k ≠ 0 := hk.ne'
  have hk2 : k ^ 2 = c := Real.sq_sqrt hc.le
  let a : ℝ := Real.pi / k
  let b : ℝ := 2 * Real.pi / k
  have ha_pos : 0 < a := div_pos Real.pi_pos hk
  have hb_pos : 0 < b := div_pos (by positivity) hk
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hk.le
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  let W : ℝ → ℝ := fun x ↦ -deriv u x * Real.sin (k * x) + u x * (k * Real.cos (k * x))
  let Ψ : ℝ → ℝ := fun x ↦ (2 * x)⁻¹ ^ 2 * u x * (-Real.sin (k * x))
  have hW_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt W (-Ψ x) x := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hx0 : x ∈ Set.Ioi (0 : ℝ) := hsub hx
    have hu_at := (differentiableAt_of_contDiffOn_one isOpen_Ioi (hu_cd.of_le one_le_two)
      hx0).hasDerivAt
    have hdu_at := (differentiableAt_deriv_of_contDiffOn_two isOpen_Ioi hu_cd hx0).hasDerivAt
    have hkx : HasDerivAt (fun t ↦ k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
    have hsin : HasDerivAt (fun t ↦ Real.sin (k * t)) (Real.cos (k * x) * k) x :=
      HasDerivAt.comp x (Real.hasDerivAt_sin (k * x)) hkx
    have hcos : HasDerivAt (fun t ↦ k * Real.cos (k * t)) (k * (-Real.sin (k * x) * k)) x :=
      (HasDerivAt.comp x (Real.hasDerivAt_cos (k * x)) hkx).const_mul k
    convert (hdu_at.fun_neg.fun_mul hsin).add (hu_at.fun_mul hcos) using 1
    dsimp only [Ψ]
    rw [deriv_deriv_eq_iteratedDeriv_two]
    have hode_x := hu_ode x hx0
    have hu2 : iteratedDeriv 2 u x = -(((2 * x)⁻¹ ^ 2 + k ^ 2) * u x) := by
      rw [hk2]; linarith
    rw [hu2]
    ring
  have hΨ_cont : ContinuousOn Ψ (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.mul ?_ ?_
    · exact ((((continuousOn_const.mul continuousOn_id).inv₀
        fun x hx ↦ mul_ne_zero two_ne_zero (hsub hx).ne').pow 2).mul
        (hu_cd.continuousOn.mono hsub))
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.continuousOn
  have hint_eq :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv hΨ_cont.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hint_eq
  have hΨ_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ Ψ x := by
    intro x hx
    have hx_pos : 0 < x := hsub hx
    have hkx_lo : Real.pi ≤ k * x := by
      have := (div_le_iff₀ hk).mp hx.1; linarith
    have hkx_hi : k * x ≤ 2 * Real.pi := by
      have := (le_div_iff₀ hk).mp hx.2; linarith
    have hsin_nonpos : 0 ≤ -Real.sin (k * x) := by
      have hshift : k * x = (k * x - Real.pi) + Real.pi := by ring
      rw [hshift, Real.sin_add_pi, neg_neg]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hu_pos x hx_pos).le) hsin_nonpos
  have hint_nonneg : 0 ≤ ∫ x in a..b, Ψ x :=
    intervalIntegral.integral_nonneg hab hΨ_nonneg
  have hWa : W a = -(k * u a) := by
    dsimp only [W, a]
    rw [mul_div_cancel₀ _ hk_ne, Real.sin_pi, Real.cos_pi]
    ring
  have hWb : W b = k * u b := by
    dsimp only [W, b]
    rw [mul_div_cancel₀ _ hk_ne, Real.sin_two_pi, Real.cos_two_pi]
    ring
  have hua_pos : 0 < k * u a := mul_pos hk (hu_pos a ha_pos)
  have hub_pos : 0 < k * u b := mul_pos hk (hu_pos b hb_pos)
  linarith

end HardyImproving

/-! ### 3. `k`-dimensional Bessel pairs -/

section DimBesselPair

/-- A pair `(V, W)` of real-valued functions is a *`k`-dimensional Bessel pair* on
`openPosInterval R = (0, R)` if `V, W ∈ C¹((0, R))`, `V` is strictly positive on `(0, R)`, and
there exist `c > 0` and a strictly positive `C²` solution `y` on `(0, R)` to
`y''(r) + ((k - 1) / r + V'(r) / V(r)) y'(r) + (c W(r) / V(r)) y(r) = 0`. -/
def IsDimBesselPair (k : ℝ) (V W : ℝ → ℝ) (R : ℝ≥0∞) : Prop :=
  ContDiffOn ℝ 1 V (openPosInterval R) ∧
    ContDiffOn ℝ 1 W (openPosInterval R) ∧
    (∀ r ∈ openPosInterval R, 0 < V r) ∧
    ∃ c > 0, ∃ y : ℝ → ℝ,
      ContDiffOn ℝ 2 y (openPosInterval R) ∧
      (∀ r ∈ openPosInterval R, 0 < y r) ∧
      ∀ r ∈ openPosInterval R,
        iteratedDeriv 2 y r + ((k - 1) / r + deriv V r / V r) * deriv y r +
          (c * W r / V r) * y r = 0

/-- Explicit unfolding of `IsDimBesselPair`. -/
theorem isDimBesselPair_def (k : ℝ) (V W : ℝ → ℝ) (R : ℝ≥0∞) :
    IsDimBesselPair k V W R =
      (ContDiffOn ℝ 1 V (openPosInterval R) ∧
        ContDiffOn ℝ 1 W (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 < V r) ∧
        ∃ c > 0, ∃ y : ℝ → ℝ,
          ContDiffOn ℝ 2 y (openPosInterval R) ∧
          (∀ r ∈ openPosInterval R, 0 < y r) ∧
          ∀ r ∈ openPosInterval R,
            iteratedDeriv 2 y r + ((k - 1) / r + deriv V r / V r) * deriv y r +
              (c * W r / V r) * y r = 0) :=
  rfl

/-- Logical equivalence characterization of `IsDimBesselPair`. -/
@[simp, grind =]
theorem isDimBesselPair_iff {k : ℝ} {V W : ℝ → ℝ} {R : ℝ≥0∞} :
    IsDimBesselPair k V W R ↔
      ContDiffOn ℝ 1 V (openPosInterval R) ∧
        ContDiffOn ℝ 1 W (openPosInterval R) ∧
        (∀ r ∈ openPosInterval R, 0 < V r) ∧
        ∃ c > 0, ∃ y : ℝ → ℝ,
          ContDiffOn ℝ 2 y (openPosInterval R) ∧
          (∀ r ∈ openPosInterval R, 0 < y r) ∧
          ∀ r ∈ openPosInterval R,
            iteratedDeriv 2 y r + ((k - 1) / r + deriv V r / V r) * deriv y r +
              (c * W r / V r) * y r = 0 :=
  Iff.rfl

/-- Every Hardy improving potential `P` on `(0, R)` forms a `2`-dimensional Bessel pair `(1, P)`
on `(0, R)`. -/
theorem IsHardyImprovingPotential.isDimBesselPair_two
    {P : ℝ → ℝ} {R : ℝ≥0∞} (hP : IsHardyImprovingPotential P R) :
    IsDimBesselPair 2 (fun _ ↦ 1) P R := by
  rcases hP with ⟨hP_cd, -, c, hc, y, hy, hy_pos, hy_ode⟩
  rw [isDimBesselPair_iff]
  refine ⟨contDiffOn_const, hP_cd, fun _ _ ↦ zero_lt_one, c, hc, y, hy, hy_pos, fun r hr ↦ ?_⟩
  have h1 : ((2 - 1 : ℝ) / r + deriv (fun _ : ℝ ↦ (1 : ℝ)) r / 1) = r⁻¹ := by
    rw [deriv_const]; ring
  rw [h1, div_one]
  exact hy_ode r hr

/-- Integrating-factor equivalence for `k`-dimensional Bessel pairs on `(0, R)`: when `V ∈ C¹`,
`V > 0` on `(0, R)`, `y ∈ C²((0, R))`, and `r ∈ (0, R)`,
`y''(r) + ((k - 1) / r + V'(r) / V(r)) y'(r) + (c W(r) / V(r)) y(r) = 0` holds if and only if
`-(s ↦ s^{k - 1} V(s) y'(s))'(r) - c r^{k - 1} W(r) y(r) = 0`. -/
theorem dimBesselPair_ode_iff_sturmLiouville
    {k c r : ℝ} {V W y : ℝ → ℝ} {R : ℝ≥0∞}
    (hV : ContDiffOn ℝ 1 V (openPosInterval R))
    (hV_pos : ∀ s ∈ openPosInterval R, 0 < V s)
    (hy : ContDiffOn ℝ 2 y (openPosInterval R))
    (hr : r ∈ openPosInterval R) :
    iteratedDeriv 2 y r + ((k - 1) / r + deriv V r / V r) * deriv y r +
        (c * W r / V r) * y r = 0 ↔
      -deriv (fun s ↦ s ^ (k - 1) * V s * deriv y s) r - c * r ^ (k - 1) * W r * y r = 0 := by
  have hopen := isOpen_openPosInterval R
  have hr_pos := pos_of_mem_openPosInterval hr
  have hVr_pos := hV_pos r hr
  have hrk_pos : 0 < r ^ (k - 1) := Real.rpow_pos_of_pos hr_pos (k - 1)
  have hpow_at := Real.hasDerivAt_rpow_const (x := r) (p := k - 1) (Or.inl hr_pos.ne')
  have hV_at := (differentiableAt_of_contDiffOn_one hopen hV hr).hasDerivAt
  have hdy_at := (differentiableAt_deriv_of_contDiffOn_two hopen hy hr).hasDerivAt
  have hderiv := ((hpow_at.fun_mul hV_at).fun_mul hdy_at).deriv
  have hr_sub : r ^ (k - 1 - 1) = r ^ (k - 1) / r := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one]
  have hid : -deriv (fun s ↦ s ^ (k - 1) * V s * deriv y s) r - c * r ^ (k - 1) * W r * y r =
      -(r ^ (k - 1) * V r) *
        (iteratedDeriv 2 y r + ((k - 1) / r + deriv V r / V r) * deriv y r +
          (c * W r / V r) * y r) := by
    rw [hderiv, deriv_deriv_eq_iteratedDeriv_two, hr_sub]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hV_ne : V r ≠ 0 := hVr_pos.ne'
    field_simp [hr_ne, hV_ne]
    ring
  rw [hid]
  have hfac_ne : -(r ^ (k - 1) * V r) ≠ 0 :=
    neg_ne_zero.mpr (mul_pos hrk_pos hVr_pos).ne'
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hfac_ne

/-- Bridge from `IsDimBesselPair` to `MeasureTheory.IsBesselPairOn`: if `(V, W)` is
a `k`-dimensional Bessel pair on `(0, R)`, there exists `c > 0` such that
`(r^{k - 1} V(r), c r^{k - 1} W(r))` is a Bessel pair on `(0, R)`. -/
theorem IsDimBesselPair.exists_isBesselPairOn
    {k : ℝ} {V W : ℝ → ℝ} {R : ℝ≥0∞} (h : IsDimBesselPair k V W R) :
    ∃ c > 0, IsBesselPairOn (fun r ↦ r ^ (k - 1) * V r) (fun r ↦ c * r ^ (k - 1) * W r) R := by
  rcases h with ⟨hV, hW, hV_pos, c, hc, y, hy, hy_pos, hy_ode⟩
  have hopen := isOpen_openPosInterval R
  have hrk_cd : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ (k - 1)) (openPosInterval R) :=
    contDiffOn_rpow_openPosInterval R (k - 1) 1
  have hdy : ContDiffOn ℝ 1 (deriv y) (openPosInterval R) :=
    hy.deriv_of_isOpen hopen (by norm_num)
  refine ⟨c, hc, ?_⟩
  rw [isBesselPairOn_iff]
  refine ⟨y, ?_⟩
  rw [hasBesselSolutionOn_iff]
  refine ⟨hrk_cd.mul hV, (contDiffOn_const.mul hrk_cd).mul hW, hy.of_le one_le_two, hy_pos,
    ((hrk_cd.mul hV).differentiableOn one_ne_zero).mul (hdy.differentiableOn one_ne_zero),
    fun r hr ↦ ?_⟩
  have hst :=
    (dimBesselPair_ode_iff_sturmLiouville (W := W) (c := c) hV hV_pos hy hr).mp (hy_ode r hr)
  linarith

/-- Weighted radial `L²` inequality for a `k`-dimensional Bessel pair `(V, W)` on `(0, R)` via
`integral_first_order_of_sturmLiouville`: there exists `c > 0` such that for every smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (0, R)`, both integrals are finite and
`c * ∫_{(0, R)} x^{k - 1} W(x) ‖f(x)‖^2 dx ≤ ∫_{(0, R)} x^{k - 1} V(x) ‖f'(x)‖^2 dx`. -/
theorem exists_integral_dimBesselPair_le
    {k : ℝ} {V W : ℝ → ℝ} {R : ℝ≥0∞} (h : IsDimBesselPair k V W R) :
    ∃ c > 0, ∀ {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜},
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ openPosInterval R →
      IntegrableOn (fun x ↦ x ^ (k - 1) * W x * ‖f x‖ ^ 2) (openPosInterval R) ∧
        IntegrableOn (fun x ↦ x ^ (k - 1) * V x * ‖deriv f x‖ ^ 2) (openPosInterval R) ∧
        c * ∫ x in openPosInterval R, x ^ (k - 1) * W x * ‖f x‖ ^ 2 ≤
          ∫ x in openPosInterval R, x ^ (k - 1) * V x * ‖deriv f x‖ ^ 2 := by
  rcases h with ⟨hV, hW, hV_pos, c, hc, y, hy, hy_pos, hy_ode⟩
  refine ⟨c, hc, fun {𝕜} _ {f} hf hsupp ht ↦ ?_⟩
  rcases eq_or_ne R 0 with rfl | hR_ne
  · simp [openPosInterval_zero, integrableOn_empty]
  · have hR_pos : 0 < R := pos_iff_ne_zero.mpr hR_ne
    have hopen := isOpen_openPosInterval R
    have hrk_cd : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ (k - 1)) (openPosInterval R) :=
      contDiffOn_rpow_openPosInterval R (k - 1) 1
    have hdy : ContDiffOn ℝ 1 (deriv y) (openPosInterval R) :=
      hy.deriv_of_isOpen hopen (by norm_num)
    have hA_cont : ContinuousOn (fun x ↦ x ^ (k - 1) * V x) (openPosInterval R) :=
      hrk_cd.continuousOn.mul hV.continuousOn
    have hA_nonneg : ∀ x ∈ openPosInterval R, 0 ≤ x ^ (k - 1) * V x := fun x hx ↦
      mul_nonneg (Real.rpow_pos_of_pos (pos_of_mem_openPosInterval hx) _).le (hV_pos x hx).le
    have hg_cont : ContinuousOn (fun x ↦ c * x ^ (k - 1) * W x) (openPosInterval R) :=
      (continuousOn_const.mul hrk_cd.continuousOn).mul hW.continuousOn
    have hdiff : DifferentiableOn ℝ (fun x ↦ x ^ (k - 1) * V x * deriv y x) (openPosInterval R) :=
      ((hrk_cd.mul hV).differentiableOn one_ne_zero).mul (hdy.differentiableOn one_ne_zero)
    have hode : ∀ x ∈ openPosInterval R,
        -deriv (fun s ↦ s ^ (k - 1) * V s * deriv y s) x -
          (c * x ^ (k - 1) * W x) * y x = 0 := fun x hx ↦
      (dimBesselPair_ode_iff_sturmLiouville (W := W) (c := c) hV hV_pos hy hx).mp (hy_ode x hx)
    obtain ⟨hint_cg, hint_V, hineq⟩ :=
      integral_openPosInterval_sturmLiouville_of_pos hR_pos hA_cont hA_nonneg hg_cont
        (hy.of_le one_le_two) (fun x hx ↦ (hy_pos x hx).ne') hdiff hode hf hsupp ht
    have hmul_eq : (fun x ↦ x ^ (k - 1) * W x * ‖f x‖ ^ 2) =
        fun x ↦ c⁻¹ * ((c * x ^ (k - 1) * W x) * ‖f x‖ ^ 2) := by
      ext x; field_simp [hc.ne']
    have hint_W : IntegrableOn (fun x ↦ x ^ (k - 1) * W x * ‖f x‖ ^ 2) (openPosInterval R) := by
      rw [hmul_eq]; exact hint_cg.const_mul c⁻¹
    have hint_scale : ∫ x in openPosInterval R, (c * x ^ (k - 1) * W x) * ‖f x‖ ^ 2 =
        c * ∫ x in openPosInterval R, x ^ (k - 1) * W x * ‖f x‖ ^ 2 := by
      have hfn : (fun x ↦ (c * x ^ (k - 1) * W x) * ‖f x‖ ^ 2) =
          fun x ↦ c * (x ^ (k - 1) * W x * ‖f x‖ ^ 2) := by ext x; ring
      rw [hfn, integral_const_mul]
    rw [hint_scale] at hineq
    exact ⟨hint_W, hint_V, hineq⟩

/-- Bundled test-function specialization of `exists_integral_dimBesselPair_le` on
`𝓓(⟨openPosInterval R, isOpen_openPosInterval R⟩, ℂ)`. -/
theorem exists_integral_dimBesselPair_le_testFunction
    {k : ℝ} {V W : ℝ → ℝ} {R : ℝ≥0∞} (h : IsDimBesselPair k V W R) :
    ∃ c > 0, ∀ f : 𝓓(⟨openPosInterval R, isOpen_openPosInterval R⟩, ℂ),
      IntegrableOn (fun x ↦ x ^ (k - 1) * W x * ‖(f : ℝ → ℂ) x‖ ^ 2) (openPosInterval R) ∧
        IntegrableOn (fun x ↦ x ^ (k - 1) * V x * ‖deriv (f : ℝ → ℂ) x‖ ^ 2)
          (openPosInterval R) ∧
        c * ∫ x in openPosInterval R, x ^ (k - 1) * W x * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
          ∫ x in openPosInterval R, x ^ (k - 1) * V x * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 := by
  obtain ⟨c, hc, hle⟩ := exists_integral_dimBesselPair_le h
  exact ⟨c, hc, fun f ↦ hle f.contDiff f.hasCompactSupport f.tsupport_subset⟩

end DimBesselPair

/-! ### 4. Alternative antiderivative-weight method -/

section AntiderivWeight

/-- The antiderivative highest-order weight
`a_1(x) = (1 / a_0(x)) * (C + ∫_{x_0}^x (a_0(t)^2 + g(t)) dt)` solving the first-order linear
differential equation `(a_0 a_1)' = a_0^2 + g` for a prescribed nonvanishing `a_0` and target
weight `g`. -/
noncomputable def antiderivWeight (a₀ g : ℝ → ℝ) (x₀ C x : ℝ) : ℝ :=
  (1 / a₀ x) * (C + ∫ t in x₀..x, (a₀ t ^ 2 + g t))

/-- Function-level unfolding of `antiderivWeight`. -/
theorem antiderivWeight_def (a₀ g : ℝ → ℝ) (x₀ C : ℝ) :
    antiderivWeight a₀ g x₀ C =
      fun x ↦ (1 / a₀ x) * (C + ∫ t in x₀..x, (a₀ t ^ 2 + g t)) :=
  rfl

/-- Pointwise evaluation formula for `antiderivWeight`. -/
@[simp, grind =]
theorem antiderivWeight_apply (a₀ g : ℝ → ℝ) (x₀ C x : ℝ) :
    antiderivWeight a₀ g x₀ C x = (1 / a₀ x) * (C + ∫ t in x₀..x, (a₀ t ^ 2 + g t)) :=
  rfl

/-- Regularity and derivative identities for `antiderivWeight` on
`erealOpenInterval a b`: if `x_0 ∈ (a, b)` and `a_0, g` are continuous on `(a, b)` with `a_0`
nonvanishing on `(a, b)`, then `antiderivWeight a₀ g x₀ C` is continuous on `(a, b)`, the product
`a_0 * antiderivWeight a₀ g x₀ C` is `C¹` on `(a, b)`, `(a_0 * antiderivWeight a₀ g x₀ C)'(x) =
a_0(x)^2 + g(x)`, and `-a_0(x)^2 + (a_0 * antiderivWeight a₀ g x₀ C)'(x) = g(x)` on `(a, b)`. -/
theorem contDiffOn_mul_antiderivWeight_and_deriv
    {a b : EReal} {a₀ g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ erealOpenInterval a b) (C : ℝ)
    (ha₀ : ContinuousOn a₀ (erealOpenInterval a b))
    (hg : ContinuousOn g (erealOpenInterval a b))
    (ha₀_ne : ∀ x ∈ erealOpenInterval a b, a₀ x ≠ 0) :
    ContinuousOn (antiderivWeight a₀ g x₀ C) (erealOpenInterval a b) ∧
      ContDiffOn ℝ 1 (fun x ↦ a₀ x * antiderivWeight a₀ g x₀ C x) (erealOpenInterval a b) ∧
      (∀ x ∈ erealOpenInterval a b,
        deriv (fun y ↦ a₀ y * antiderivWeight a₀ g x₀ C y) x = a₀ x ^ 2 + g x) ∧
      ∀ x ∈ erealOpenInterval a b,
        -a₀ x ^ 2 + deriv (fun y ↦ a₀ y * antiderivWeight a₀ g x₀ C y) x = g x := by
  have hU := isOpen_erealOpenInterval a b
  let F : ℝ → ℝ := fun t ↦ a₀ t ^ 2 + g t
  have hF_cont : ContinuousOn F (erealOpenInterval a b) := (ha₀.pow 2).add hg
  let G : ℝ → ℝ := fun x ↦ C + ∫ t in x₀..x, F t
  have hG_hasDeriv : ∀ x ∈ erealOpenInterval a b, HasDerivAt G (F x) x := by
    intro x hx
    have huIcc := uIcc_subset_erealOpenInterval hx₀ hx
    have hint : IntervalIntegrable F volume x₀ x := (hF_cont.mono huIcc).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter F (𝓝 x) volume :=
      hF_cont.stronglyMeasurableAtFilter hU x hx
    have hcont_at : ContinuousAt F x := hF_cont.continuousAt (hU.mem_nhds hx)
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at).const_add C
  have hprod_eq : Set.EqOn (fun x ↦ a₀ x * antiderivWeight a₀ g x₀ C x) G
      (erealOpenInterval a b) := fun x hx ↦ by
    change a₀ x * ((1 / a₀ x) * G x) = G x
    have hne := ha₀_ne x hx
    field_simp [hne]
  have hprod_hasDeriv : ∀ x ∈ erealOpenInterval a b,
      HasDerivAt (fun y ↦ a₀ y * antiderivWeight a₀ g x₀ C y) (F x) x := fun x hx ↦
    (hG_hasDeriv x hx).congr_of_eventuallyEq (hprod_eq.eventuallyEq_of_mem (hU.mem_nhds hx))
  have hderiv_eq : ∀ x ∈ erealOpenInterval a b,
      deriv (fun y ↦ a₀ y * antiderivWeight a₀ g x₀ C y) x = a₀ x ^ 2 + g x :=
    fun x hx ↦ (hprod_hasDeriv x hx).deriv
  have hprod_diff : DifferentiableOn ℝ (fun x ↦ a₀ x * antiderivWeight a₀ g x₀ C x)
      (erealOpenInterval a b) :=
    fun x hx ↦ (hprod_hasDeriv x hx).differentiableAt.differentiableWithinAt
  have hprod_cd : ContDiffOn ℝ 1 (fun x ↦ a₀ x * antiderivWeight a₀ g x₀ C x)
      (erealOpenInterval a b) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨hprod_diff, by simp, contDiffOn_zero.mpr (hF_cont.congr hderiv_eq)⟩
  have hG_cont : ContinuousOn G (erealOpenInterval a b) :=
    fun x hx ↦ (hG_hasDeriv x hx).continuousAt.continuousWithinAt
  have hant_cont : ContinuousOn (antiderivWeight a₀ g x₀ C) (erealOpenInterval a b) :=
    ((continuousOn_const.div ha₀ ha₀_ne).mul hG_cont).congr fun x _ ↦ rfl
  exact ⟨hant_cont, hprod_cd, hderiv_eq, fun x hx ↦ by rw [hderiv_eq x hx]; ring⟩

/-- Parameterized family of first-order integral inequalities from the antiderivative weight
`antiderivWeight a₀ g x₀ C` on `erealOpenInterval a b`: if `x_0 ∈ (a, b)` and `a_0, g` are
continuous on `(a, b)` with `a_0` nonvanishing on `(a, b)`, then for every smooth compactly
supported `f : ℝ → 𝕜` with `tsupport f ⊆ (a, b)`, both integrals are finite and
`∫_{(a, b)} g(x) ‖f(x)‖^2 dx ≤ ∫_{(a, b)} (antiderivWeight a₀ g x₀ C x)^2 ‖f'(x)‖^2 dx`. -/
theorem integral_antiderivWeight_le
    {a b : EReal} {a₀ g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ erealOpenInterval a b) (C : ℝ)
    (ha₀ : ContinuousOn a₀ (erealOpenInterval a b))
    (hg : ContinuousOn g (erealOpenInterval a b))
    (ha₀_ne : ∀ x ∈ erealOpenInterval a b, a₀ x ≠ 0)
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (ht : tsupport f ⊆ erealOpenInterval a b) :
    IntegrableOn (fun x ↦ g x * ‖f x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ antiderivWeight a₀ g x₀ C x ^ 2 * ‖deriv f x‖ ^ 2)
        (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b, g x * ‖f x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b, antiderivWeight a₀ g x₀ C x ^ 2 * ‖deriv f x‖ ^ 2 := by
  have hab : a < b := by
    rw [mem_erealOpenInterval_iff] at hx₀
    exact hx₀.1.trans hx₀.2
  obtain ⟨hant_cont, hprod_cd, -, hcoeff_eq⟩ :=
    contDiffOn_mul_antiderivWeight_and_deriv hx₀ C ha₀ hg ha₀_ne
  obtain ⟨hint_lhs, hint_rhs, hineq⟩ :=
    integral_first_order_factorization_le hab ha₀ hant_cont hprod_cd hf hsupp ht
  have hcongr : Set.EqOn
      (fun x ↦ (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * antiderivWeight a₀ g x₀ C y) x) * ‖f x‖ ^ 2)
      (fun x ↦ g x * ‖f x‖ ^ 2) (erealOpenInterval a b) := fun x hx ↦ by
    change (-a₀ x ^ 2 + deriv (fun y ↦ a₀ y * antiderivWeight a₀ g x₀ C y) x) * ‖f x‖ ^ 2 =
      g x * ‖f x‖ ^ 2
    rw [hcoeff_eq x hx]
  refine ⟨hint_lhs.congr_fun hcongr (measurableSet_erealOpenInterval a b), hint_rhs, ?_⟩
  rwa [setIntegral_congr_fun (measurableSet_erealOpenInterval a b) hcongr] at hineq

/-- Bundled test-function specialization of `integral_antiderivWeight_le` on
`𝓓(erealOpens a b, ℂ)`. -/
theorem integral_antiderivWeight_le_testFunction
    {a b : EReal} {a₀ g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ erealOpenInterval a b) (C : ℝ)
    (ha₀ : ContinuousOn a₀ (erealOpenInterval a b))
    (hg : ContinuousOn g (erealOpenInterval a b))
    (ha₀_ne : ∀ x ∈ erealOpenInterval a b, a₀ x ≠ 0)
    (f : 𝓓(erealOpens a b, ℂ)) :
    IntegrableOn (fun x ↦ g x * ‖(f : ℝ → ℂ) x‖ ^ 2) (erealOpenInterval a b) ∧
      IntegrableOn (fun x ↦ antiderivWeight a₀ g x₀ C x ^ 2 * ‖deriv (f : ℝ → ℂ) x‖ ^ 2)
        (erealOpenInterval a b) ∧
      ∫ x in erealOpenInterval a b, g x * ‖(f : ℝ → ℂ) x‖ ^ 2 ≤
        ∫ x in erealOpenInterval a b,
          antiderivWeight a₀ g x₀ C x ^ 2 * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
  integral_antiderivWeight_le hx₀ C ha₀ hg ha₀_ne
    f.contDiff f.hasCompactSupport f.tsupport_subset

end AntiderivWeight

end Papers.arxiv_2509_14513

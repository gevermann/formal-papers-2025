module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.CopulaDensity
public import Papers.arxiv_2510_06177.OrderLimits
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parametric Archimedean Families, Polynomial Reductions, and Exact PD Copula Cases

This module formalizes three parts of Pearse and Bondell's power-divergence copula theory:

1. **Parametric families of finite Archimedean copulas** (`IsParametricArchimedeanFamily`,
   `parametricArchimedeanCopula`): formalizes Definition 2.3 for an arbitrary parameter type
   `Θ : Type*`, instantiates it on the finite-generator power-divergence subfamily
   `{lam : ℝ // -1 < lam}`, and records the strict Laplace extension `{lam : ℝ // lam ≤ -1}` via
   `pdPseudoInv` showing how `{pdCopula lam | lam : ℝ}` covers the entire real line.
2. **Polynomial root reductions** (`pdPosIntPoly`, `pdFracPoly`, `pdNegSuccPoly`): reduces the
   pseudopolynomial equation $P_\lambda(t, x) = 0$ to explicit polynomials of exact degree for
   positive integers $\lambda = n$ ($n \ge 1$), reciprocal rational parameters
   $\lambda = (1 - z) / z$ ($z \ge 2$, in the variable $w = x^{1/z}$), and negative integers
   $\lambda = -(z + 1)$ ($z \ge 1$).
3. **Exact closed-form cases for $\lambda \in \{-2, -1/2, 1\}$**: explicit pseudoinverses,
   copula formulas, zero-set characterizations, copula densities, mixed second partial derivatives,
   and the Erratum 2 counterexample repairing the missing factor `2` in the printed
   $\lambda = -1/2$ density formula.

## Main declarations

* `Papers.arxiv_2510_06177.IsParametricArchimedeanFamily`,
  `Papers.arxiv_2510_06177.parametricArchimedeanCopula`,
  `Papers.arxiv_2510_06177.isParametricArchimedeanFamily_pdGen_subtype`,
  `Papers.arxiv_2510_06177.parametricArchimedeanCopula_pdGen_eq`:
  parametric Archimedean copula families and instantiation on `-1 < λ`.
* `Papers.arxiv_2510_06177.pdPosIntPoly`, `Papers.arxiv_2510_06177.pdFracPoly`,
  `Papers.arxiv_2510_06177.pdNegSuccPoly`,
  `Papers.arxiv_2510_06177.natDegree_pdPosIntPoly`,
  `Papers.arxiv_2510_06177.natDegree_pdFracPoly`,
  `Papers.arxiv_2510_06177.natDegree_pdNegSuccPoly`,
  `Papers.arxiv_2510_06177.eval_pdPosIntPoly_pdPseudoInv`,
  `Papers.arxiv_2510_06177.eval_pdFracPoly_rpow_pdPseudoInv`,
  `Papers.arxiv_2510_06177.eval_pdNegSuccPoly_pdPseudoInv`:
  polynomial root reductions for $\lambda = n$, $\lambda = (1 - z)/z$, and $\lambda = -(z + 1)$.
* `Papers.arxiv_2510_06177.pdPseudoInv_neg_two`, `Papers.arxiv_2510_06177.pdCopula_neg_two`,
  `Papers.arxiv_2510_06177.pdCopulaDensity_neg_two`,
  `Papers.arxiv_2510_06177.deriv_deriv_pdCopula_cdf_neg_two`:
  exact closed forms for $\lambda = -2$.
* `Papers.arxiv_2510_06177.pdPseudoInv_neg_half`, `Papers.arxiv_2510_06177.pdCopula_neg_half`,
  `Papers.arxiv_2510_06177.pdCopulaDensity_neg_half`,
  `Papers.arxiv_2510_06177.deriv_deriv_pdCopula_cdf_neg_half`,
  `Papers.arxiv_2510_06177.pdCopulaDensityPaperNegHalf`,
  `Papers.arxiv_2510_06177.erratum_pdCopulaDensity_neg_half`:
  exact closed forms for $\lambda = -1/2$ and Erratum 2 refutation/repair.
* `Papers.arxiv_2510_06177.pdPseudoInv_one`, `Papers.arxiv_2510_06177.pdCopula_one`,
  `Papers.arxiv_2510_06177.pdCopulaDensity_one`,
  `Papers.arxiv_2510_06177.deriv_deriv_pdCopula_cdf_one`:
  exact closed forms for $\lambda = 1$.

## Source correspondence

* Section 2.2 (`\label{def:bivariate_archimedean_parametric_family}`) in
  `PearseBondell_ArchCopula_Arxiv.tex`:
  `IsParametricArchimedeanFamily`, `parametricArchimedeanCopula`,
  `isParametricArchimedeanFamily_pdGen_subtype`, `parametricArchimedeanCopula_pdGen_eq`.
* Section 3.2 (`\label{sec:defn_pd_copulas}`, `\eqref{eqn:zeros_of_pseudopolynomial}`):
  `pdPosIntPoly`, `pdFracPoly`, `pdNegSuccPoly` and their degree and root characterizations.
* Section 4.1 (`\label{sec:exact}`) and Supplement S3 (Equations (S1)–(S5),
  `\eqref{eqn:Cn2}`–`\eqref{eqn:c1}`): exact closed-form pseudoinverses, copulas, zero sets, and
  densities for $\lambda \in \{-2, -1/2, 1\}$.

## Formalization notes

* **Erratum 2** (Supplement S3, Equation (S3) `\eqref{eqn:c05}`): In the printed density formula
  for $\lambda = -1/2$, the denominator is printed as
  $(2 - 2(\sqrt{u_1} + \sqrt{u_2}) + u_1 + u_2)^{3/2}$ instead of
  $2(2 - 2(\sqrt{u_1} + \sqrt{u_2}) + u_1 + u_2)^{3/2}$, omitting the factor of `2`. Formalized
  in `pdCopulaDensityPaperNegHalf`, refuted at $(u_1, u_2) = (1/4, 1/4)$ in
  `erratum_pdCopulaDensity_neg_half`, and repaired in `pdCopulaDensity_neg_half` and
  `deriv_deriv_pdCopula_cdf_neg_half`.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set

namespace Papers.arxiv_2510_06177

/-! ### 1. Parametric Families of Archimedean Copulas (Definition 2.3) -/

/-- A parametric family of bivariate finite Archimedean copula generators indexed by a parameter
space `Θ : Type*`: every parameter `θ : Θ` yields a valid `IsFiniteArchimedeanGenerator`. -/
def IsParametricArchimedeanFamily {Θ : Type*} (ψ : Θ → ℝ → ℝ) : Prop :=
  ∀ θ : Θ, IsFiniteArchimedeanGenerator (ψ θ)

/-- Characterization of `IsParametricArchimedeanFamily` as pointwise
`IsFiniteArchimedeanGenerator`. -/
@[simp, grind =] theorem isParametricArchimedeanFamily_iff {Θ : Type*} (ψ : Θ → ℝ → ℝ) :
    IsParametricArchimedeanFamily ψ ↔ ∀ θ : Θ, IsFiniteArchimedeanGenerator (ψ θ) :=
  Iff.rfl

/-- Projection from `IsParametricArchimedeanFamily` to a fixed parameter `θ : Θ`. -/
theorem IsParametricArchimedeanFamily.isFiniteArchimedeanGenerator {Θ : Type*} {ψ : Θ → ℝ → ℝ}
    (hψ : IsParametricArchimedeanFamily ψ) (θ : Θ) : IsFiniteArchimedeanGenerator (ψ θ) :=
  hψ θ

/-- The bivariate Archimedean copula associated to parameter `θ : Θ` of a parametric generator
family `ψ`. -/
def parametricArchimedeanCopula {Θ : Type*} (ψ : Θ → ℝ → ℝ)
    (hψ : IsParametricArchimedeanFamily ψ) (θ : Θ) : Copula :=
  Copula.ofFiniteArchimedean (ψ θ) (hψ.isFiniteArchimedeanGenerator θ)

/-- Definitional unfolding of `parametricArchimedeanCopula`. -/
theorem parametricArchimedeanCopula_def {Θ : Type*} (ψ : Θ → ℝ → ℝ)
    (hψ : IsParametricArchimedeanFamily ψ) (θ : Θ) :
    parametricArchimedeanCopula ψ hψ θ =
      Copula.ofFiniteArchimedean (ψ θ) (hψ.isFiniteArchimedeanGenerator θ) :=
  (rfl)

/-- Pointwise evaluation of `parametricArchimedeanCopula` via `archimedeanOp`. -/
@[simp, grind =] theorem parametricArchimedeanCopula_apply {Θ : Type*} (ψ : Θ → ℝ → ℝ)
    (hψ : IsParametricArchimedeanFamily ψ) (θ : Θ) (u₁ u₂ : unitInterval) :
    parametricArchimedeanCopula ψ hψ θ u₁ u₂ = archimedeanOp (ψ θ) u₁ u₂ := by
  rw [parametricArchimedeanCopula_def, Copula.ofFiniteArchimedean_apply]

/-- The power-divergence generators `pdGen lam` indexed over `lam : {lam : ℝ // -1 < lam}` form
a parametric family of finite Archimedean generators. Note that for `lam ≤ -1`, the strict
pseudoinverses `pdPseudoInv lam` satisfy `IsStrictLaplaceGenerator`, so `{pdCopula lam | lam : ℝ}`
extends this parametric family to all real parameters `lam : ℝ`. -/
theorem isParametricArchimedeanFamily_pdGen_subtype :
    IsParametricArchimedeanFamily (fun lam : {lam : ℝ // -1 < lam} ↦ pdGen lam.1) :=
  fun lam ↦ isFiniteArchimedeanGenerator_pdGen lam.2

/-- For every `lam : {lam : ℝ // -1 < lam}`, `parametricArchimedeanCopula` applied to `pdGen`
recovers `pdCopula lam.1`. -/
theorem parametricArchimedeanCopula_pdGen_eq (lam : {lam : ℝ // -1 < lam}) :
    parametricArchimedeanCopula (fun lam : {lam : ℝ // -1 < lam} ↦ pdGen lam.1)
      isParametricArchimedeanFamily_pdGen_subtype lam = pdCopula lam.1 := by
  ext u₁ u₂
  rw [parametricArchimedeanCopula_apply, pdCopula_eq_archimedeanOp lam.2]

/-- Complementary strict-generator extension on `{lam : ℝ // lam ≤ -1}`: for `lam ≤ -1`,
`pdCopula lam.1` is generated by the strict Laplace generator `pdPseudoInv lam.1`. -/
theorem pdCopula_of_le_neg_one_eq (lam : {lam : ℝ // lam ≤ -1}) :
    pdCopula lam.1 =
      Copula.ofStrictLaplace (pdPseudoInv lam.1) (isStrictLaplaceGenerator_pdPseudoInv lam.2) :=
  pdCopula_eq_ofStrictLaplace lam.2

/-! ### 2. Polynomial Root Reductions (Section 3.2) -/

/-- Polynomial reduction of `pdPseudoPoly (n : ℝ) t x` for positive integer parameters
`λ = n`: $X^{n + 1} - (n + 1) X + (n - n(n + 1) t) \in \mathbb{R}[X]$. -/
def pdPosIntPoly (n : ℕ) (t : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ (n + 1) - Polynomial.C ((n : ℝ) + 1) * Polynomial.X +
    Polynomial.C ((n : ℝ) - (n : ℝ) * ((n : ℝ) + 1) * t)

/-- Definitional unfolding of `pdPosIntPoly`. -/
theorem pdPosIntPoly_def (n : ℕ) (t : ℝ) :
    pdPosIntPoly n t =
      Polynomial.X ^ (n + 1) - Polynomial.C ((n : ℝ) + 1) * Polynomial.X +
        Polynomial.C ((n : ℝ) - (n : ℝ) * ((n : ℝ) + 1) * t) :=
  (rfl)

/-- For every positive integer `n`, the polynomial `pdPosIntPoly n t` has `natDegree` equal to
`n + 1`. -/
theorem natDegree_pdPosIntPoly {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (pdPosIntPoly n t).natDegree = n + 1 := by
  have hc_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [pdPosIntPoly_def, Polynomial.natDegree_add_C,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow (n + 1)
  · rw [Polynomial.natDegree_C_mul_X _ hc_ne, Polynomial.natDegree_X_pow]
    exact Nat.succ_lt_succ hn

/-- For every positive integer `n`, `pdPosIntPoly n t` is nonzero. -/
theorem pdPosIntPoly_ne_zero {n : ℕ} (hn : 0 < n) (t : ℝ) : pdPosIntPoly n t ≠ 0 := by
  refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
  rw [natDegree_pdPosIntPoly hn t]
  exact Nat.succ_pos n

/-- For every positive integer `n`, `(pdPosIntPoly n t).degree = ((n + 1 : ℕ) : WithBot ℕ)`. -/
theorem degree_pdPosIntPoly {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (pdPosIntPoly n t).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (pdPosIntPoly_ne_zero hn t), natDegree_pdPosIntPoly hn t]

/-- Exact identification `pdPseudoPoly (n : ℝ) t x = (pdPosIntPoly n t).eval x` for all `n : ℕ`
and `t, x : ℝ`. -/
theorem pdPseudoPoly_nat_eq_eval (n : ℕ) (t x : ℝ) :
    pdPseudoPoly (n : ℝ) t x = (pdPosIntPoly n t).eval x := by
  rw [pdPseudoPoly_def, pdPosIntPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X,
    Polynomial.eval_X_pow, Polynomial.eval_C]
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

/-- For every positive integer `n` and `0 ≤ t < 1 / (n + 1)`, `pdPseudoInv (n : ℝ) t` is a root
of `pdPosIntPoly n t`. -/
theorem eval_pdPosIntPoly_pdPseudoInv {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (hlt : t < 1 / ((n : ℝ) + 1)) :
    (pdPosIntPoly n t).eval (pdPseudoInv (n : ℝ) t) = 0 := by
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (n : ℝ) ≠ -1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt1 : (-1 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt_ereal : (t : EReal) < pdGenZero (n : ℝ) := by
    rw [pdGenZero_of_lt hlt1, EReal.coe_lt_coe_iff]
    exact hlt
  rw [← pdPseudoPoly_nat_eq_eval]
  exact pdPseudoPoly_pdPseudoInv_eq_zero h0 h1 ht hlt_ereal

/-- Uniqueness in `[0, 1]`: for `0 < n` and `0 ≤ t < 1 / (n + 1)`, `pdPseudoInv (n : ℝ) t` is the
unique root of `pdPosIntPoly n t` in `Set.Icc 0 1`. -/
theorem pdPseudoInv_nat_eq_of_mem_Icc {n : ℕ} (hn : 0 < n) {t x : ℝ} (ht : 0 ≤ t)
    (hlt : t < 1 / ((n : ℝ) + 1)) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hroot : (pdPosIntPoly n t).eval x = 0) :
    pdPseudoInv (n : ℝ) t = x := by
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (n : ℝ) ≠ -1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt1 : (-1 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt_ereal : (t : EReal) < pdGenZero (n : ℝ) := by
    rw [pdGenZero_of_lt hlt1, EReal.coe_lt_coe_iff]
    exact hlt
  have huniq := existsUnique_pdPseudoPoly_eq_zero h0 h1 ht hlt_ereal
  refine huniq.unique ⟨pdPseudoInv_mem_Icc ht, pdPseudoPoly_pdPseudoInv_eq_zero h0 h1 ht hlt_ereal⟩
    ⟨hx, ?_⟩
  rwa [pdPseudoPoly_nat_eq_eval]

/-- Polynomial reduction for reciprocal parameters `λ = (1 - z) / z` (`2 ≤ z`) in the
transformed variable `w = x^{1/z}`: $X - z^{-1} X^z + (1 - z)(1 - t / z) / z \in \mathbb{R}[X]$.
-/
def pdFracPoly (z : ℕ) (t : ℝ) : Polynomial ℝ :=
  Polynomial.X - Polynomial.C ((z : ℝ)⁻¹) * Polynomial.X ^ z +
    Polynomial.C (((1 - (z : ℝ)) * (1 - t / (z : ℝ))) / (z : ℝ))

/-- Definitional unfolding of `pdFracPoly`. -/
theorem pdFracPoly_def (z : ℕ) (t : ℝ) :
    pdFracPoly z t =
      Polynomial.X - Polynomial.C ((z : ℝ)⁻¹) * Polynomial.X ^ z +
        Polynomial.C (((1 - (z : ℝ)) * (1 - t / (z : ℝ))) / (z : ℝ)) :=
  (rfl)

/-- For `2 ≤ z`, the polynomial `pdFracPoly z t` has `natDegree` equal to `z`. -/
theorem natDegree_pdFracPoly {z : ℕ} (hz : 2 ≤ z) (t : ℝ) :
    (pdFracPoly z t).natDegree = z := by
  have hz_pos : 0 < z := lt_of_lt_of_le (by decide : 0 < 2) hz
  have hz_ne : (z : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hz_pos.ne')
  rw [pdFracPoly_def, Polynomial.natDegree_add_C,
    Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X_pow z _ hz_ne
  · rw [Polynomial.natDegree_X, Polynomial.natDegree_C_mul_X_pow z _ hz_ne]
    exact lt_of_lt_of_le (by decide : 1 < 2) hz

/-- For `2 ≤ z`, `pdFracPoly z t` is nonzero. -/
theorem pdFracPoly_ne_zero {z : ℕ} (hz : 2 ≤ z) (t : ℝ) : pdFracPoly z t ≠ 0 := by
  refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
  rw [natDegree_pdFracPoly hz t]
  exact lt_of_lt_of_le (by decide : 0 < 2) hz

/-- For `2 ≤ z`, `(pdFracPoly z t).degree = (z : WithBot ℕ)`. -/
theorem degree_pdFracPoly {z : ℕ} (hz : 2 ≤ z) (t : ℝ) :
    (pdFracPoly z t).degree = (z : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (pdFracPoly_ne_zero hz t), natDegree_pdFracPoly hz t]

/-- Boundary value `pdGenZero ((1 - (z : ℝ)) / z) = ((z : ℝ) : EReal)` for `2 ≤ z`. -/
theorem pdGenZero_one_sub_div {z : ℕ} (hz : 2 ≤ z) :
    pdGenZero ((1 - (z : ℝ)) / z) = ((z : ℝ) : EReal) := by
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hz)
  have hgt : -1 < (1 - (z : ℝ)) / z := by
    rw [lt_div_iff₀ hz_pos]
    linarith
  rw [pdGenZero_of_lt hgt]
  congr 1
  field_simp [hz_pos.ne']
  ring

/-- Polynomial evaluation identity for `λ = (1 - z) / z` (`2 ≤ z`) and `0 ≤ x`: setting
`w = x ^ (1 / (z : ℝ))`, `pdPseudoPoly ((1 - (z : ℝ)) / z) t x = (pdFracPoly z t).eval w`. -/
theorem pdPseudoPoly_one_sub_div_eq {z : ℕ} (hz : 2 ≤ z) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    pdPseudoPoly ((1 - (z : ℝ)) / z) t x = (pdFracPoly z t).eval (x ^ (1 / (z : ℝ))) := by
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hz)
  have hz_ne : (z : ℝ) ≠ 0 := hz_pos.ne'
  have hadd : (1 - (z : ℝ)) / z + 1 = 1 / z := by
    field_simp [hz_ne]
    ring
  have hwz : (x ^ (1 / (z : ℝ))) ^ z = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hz_ne, Real.rpow_one]
  rw [pdPseudoPoly_def, pdFracPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X,
    Polynomial.eval_X_pow, Polynomial.eval_C]
  rw [hadd, hwz]
  field_simp [hz_ne]
  ring

/-- For `2 ≤ z` and `0 ≤ t < 1 / (z : ℝ)⁻¹` (equivalently `0 ≤ t < z`),
`(pdPseudoInv ((1 - (z : ℝ)) / z) t) ^ (1 / (z : ℝ))` is a root of `pdFracPoly z t`. -/
theorem eval_pdFracPoly_rpow_pdPseudoInv {z : ℕ} (hz : 2 ≤ z) {t : ℝ} (ht : 0 ≤ t)
    (hlt : t < 1 / ((z : ℝ)⁻¹)) :
    (pdFracPoly z t).eval ((pdPseudoInv ((1 - (z : ℝ)) / z) t) ^ (1 / (z : ℝ))) = 0 := by
  have hz_ge2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hz_ne : (z : ℝ) ≠ 0 := by linarith
  have h0 : (1 - (z : ℝ)) / z ≠ 0 := div_ne_zero (by linarith) hz_ne
  have h1 : (1 - (z : ℝ)) / z ≠ -1 := fun heq ↦ by
    rw [div_eq_iff hz_ne] at heq; linarith
  have hlt_ereal : (t : EReal) < pdGenZero ((1 - (z : ℝ)) / z) := by
    rw [pdGenZero_one_sub_div hz, EReal.coe_lt_coe_iff]
    simpa [one_div] using hlt
  have hx_nn : 0 ≤ pdPseudoInv ((1 - (z : ℝ)) / z) t := (pdPseudoInv_mem_Icc ht).1
  rw [← pdPseudoPoly_one_sub_div_eq hz t hx_nn]
  exact pdPseudoPoly_pdPseudoInv_eq_zero h0 h1 ht hlt_ereal

/-- Uniqueness in `[0, 1]`: for `2 ≤ z` and `0 ≤ t < 1 / (z : ℝ)⁻¹`, any root `w ∈ [0, 1]` of
`pdFracPoly z t` satisfies `pdPseudoInv ((1 - (z : ℝ)) / z) t = w ^ z`. -/
theorem pdPseudoInv_one_sub_div_eq_pow_of_mem_Icc {z : ℕ} (hz : 2 ≤ z) {t w : ℝ} (ht : 0 ≤ t)
    (hlt : t < 1 / ((z : ℝ)⁻¹)) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hroot : (pdFracPoly z t).eval w = 0) :
    pdPseudoInv ((1 - (z : ℝ)) / z) t = w ^ z := by
  have hz_ge2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hz_ne : (z : ℝ) ≠ 0 := by linarith
  have h0 : (1 - (z : ℝ)) / z ≠ 0 := div_ne_zero (by linarith) hz_ne
  have h1 : (1 - (z : ℝ)) / z ≠ -1 := fun heq ↦ by
    rw [div_eq_iff hz_ne] at heq; linarith
  have hlt_ereal : (t : EReal) < pdGenZero ((1 - (z : ℝ)) / z) := by
    rw [pdGenZero_one_sub_div hz, EReal.coe_lt_coe_iff]
    simpa [one_div] using hlt
  have hx_mem : w ^ z ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hw.1 z, pow_le_one₀ hw.1 hw.2⟩
  have hpow_rpow : (w ^ z) ^ (1 / (z : ℝ)) = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.1, mul_one_div_cancel hz_ne, Real.rpow_one]
  have huniq := existsUnique_pdPseudoPoly_eq_zero h0 h1 ht hlt_ereal
  refine huniq.unique ⟨pdPseudoInv_mem_Icc ht, pdPseudoPoly_pdPseudoInv_eq_zero h0 h1 ht hlt_ereal⟩
    ⟨hx_mem, ?_⟩
  rw [pdPseudoPoly_one_sub_div_eq hz t hx_mem.1, hpow_rpow]
  exact hroot

/-- Polynomial reduction for negative integer parameters `λ = -(z + 1)` (`1 ≤ z`):
$z X^{z + 1} - (z + 1)(z t + 1) X^z + 1 \in \mathbb{R}[X]$. -/
def pdNegSuccPoly (z : ℕ) (t : ℝ) : Polynomial ℝ :=
  Polynomial.C (z : ℝ) * Polynomial.X ^ (z + 1) -
    Polynomial.C (((z : ℝ) + 1) * ((z : ℝ) * t + 1)) * Polynomial.X ^ z + 1

/-- Definitional unfolding of `pdNegSuccPoly`. -/
theorem pdNegSuccPoly_def (z : ℕ) (t : ℝ) :
    pdNegSuccPoly z t =
      Polynomial.C (z : ℝ) * Polynomial.X ^ (z + 1) -
        Polynomial.C (((z : ℝ) + 1) * ((z : ℝ) * t + 1)) * Polynomial.X ^ z + 1 :=
  (rfl)

/-- For `1 ≤ z`, the polynomial `pdNegSuccPoly z t` has `natDegree` equal to `z + 1`. -/
theorem natDegree_pdNegSuccPoly {z : ℕ} (hz : 1 ≤ z) (t : ℝ) :
    (pdNegSuccPoly z t).natDegree = z + 1 := by
  have hz_ne : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [pdNegSuccPoly_def, Polynomial.natDegree_add_one,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X_pow (z + 1) _ hz_ne
  · rw [Polynomial.natDegree_C_mul_X_pow (z + 1) _ hz_ne]
    calc
      (Polynomial.C (((z : ℝ) + 1) * ((z : ℝ) * t + 1)) * Polynomial.X ^ z).natDegree
          ≤ (Polynomial.X ^ z : Polynomial ℝ).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ z := Polynomial.natDegree_X_pow_le z
      _ < z + 1 := Nat.lt_succ_self z

/-- For `1 ≤ z`, `pdNegSuccPoly z t` is nonzero. -/
theorem pdNegSuccPoly_ne_zero {z : ℕ} (hz : 1 ≤ z) (t : ℝ) : pdNegSuccPoly z t ≠ 0 := by
  refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
  rw [natDegree_pdNegSuccPoly hz t]
  exact Nat.succ_pos z

/-- For `1 ≤ z`, `(pdNegSuccPoly z t).degree = ((z + 1 : ℕ) : WithBot ℕ)`. -/
theorem degree_pdNegSuccPoly {z : ℕ} (hz : 1 ≤ z) (t : ℝ) :
    (pdNegSuccPoly z t).degree = ((z + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (pdNegSuccPoly_ne_zero hz t), natDegree_pdNegSuccPoly hz t]

/-- Polynomial reduction identity for `λ = -(z + 1)` and `0 < x`:
`x ^ z * pdPseudoPoly (-((z : ℝ) + 1)) t x = (pdNegSuccPoly z t).eval x`. -/
theorem pdPseudoPoly_neg_succ_eq (z : ℕ) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ z * pdPseudoPoly (-((z : ℝ) + 1)) t x = (pdNegSuccPoly z t).eval x := by
  have hpow_ne : x ^ z ≠ 0 := pow_ne_zero z hx.ne'
  have hneg : x ^ (-((z : ℝ) + 1) + 1) = (x ^ z)⁻¹ := by
    rw [show -((z : ℝ) + 1) + 1 = -(z : ℝ) by ring, Real.rpow_neg_natCast, zpow_neg,
      zpow_natCast]
  rw [pdPseudoPoly_def, pdNegSuccPoly_def, hneg]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
    Polynomial.eval_one]
  field_simp [hpow_ne]
  ring

/-- For `1 ≤ z` and all `t ≥ 0`, `pdPseudoInv (-((z : ℝ) + 1)) t` is a root of
`pdNegSuccPoly z t`. -/
theorem eval_pdNegSuccPoly_pdPseudoInv {z : ℕ} (hz : 1 ≤ z) {t : ℝ} (ht : 0 ≤ t) :
    (pdNegSuccPoly z t).eval (pdPseudoInv (-((z : ℝ) + 1)) t) = 0 := by
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hle : -((z : ℝ) + 1) ≤ -1 := by linarith
  have hlt : -((z : ℝ) + 1) < -1 := by linarith
  have h0 : -((z : ℝ) + 1) ≠ 0 := by linarith
  have hlt_ereal : (t : EReal) < pdGenZero (-((z : ℝ) + 1)) := by
    rw [pdGenZero_of_le hle]
    exact EReal.coe_lt_top t
  have hx_pos : 0 < pdPseudoInv (-((z : ℝ) + 1)) t := (pdPseudoInv_mem_Ioc ht hlt_ereal).1
  rw [← pdPseudoPoly_neg_succ_eq z t hx_pos,
    pdPseudoPoly_pdPseudoInv_eq_zero h0 hlt.ne ht hlt_ereal, mul_zero]

/-- Uniqueness in `[0, 1]`: for `1 ≤ z` and `t ≥ 0`, `pdPseudoInv (-((z : ℝ) + 1)) t` is the
unique root of `pdNegSuccPoly z t` in `Set.Icc 0 1`. -/
theorem pdPseudoInv_neg_succ_eq_of_mem_Icc {z : ℕ} (hz : 1 ≤ z) {t x : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hroot : (pdNegSuccPoly z t).eval x = 0) :
    pdPseudoInv (-((z : ℝ) + 1)) t = x := by
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hle : -((z : ℝ) + 1) ≤ -1 := by linarith
  have hlt : -((z : ℝ) + 1) < -1 := by linarith
  have h0 : -((z : ℝ) + 1) ≠ 0 := by linarith
  have hlt_ereal : (t : EReal) < pdGenZero (-((z : ℝ) + 1)) := by
    rw [pdGenZero_of_le hle]
    exact EReal.coe_lt_top t
  have hx_pos : 0 < x := by
    refine lt_of_le_of_ne hx.1 fun h0x ↦ ?_
    have hz_pos : 0 < z := Nat.pos_of_ne_zero (by omega)
    rw [← h0x, pdNegSuccPoly_def] at hroot
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C_mul,
      Polynomial.eval_X_pow, Polynomial.eval_one, zero_pow hz_pos.ne',
      zero_pow (Nat.succ_ne_zero z), mul_zero, sub_zero, zero_add] at hroot
    norm_num at hroot
  have hpow_ne : x ^ z ≠ 0 := pow_ne_zero z hx_pos.ne'
  have hpoly0 : pdPseudoPoly (-((z : ℝ) + 1)) t x = 0 := by
    have hmul : x ^ z * pdPseudoPoly (-((z : ℝ) + 1)) t x = 0 := by
      rw [pdPseudoPoly_neg_succ_eq z t hx_pos, hroot]
    exact (mul_eq_zero.mp hmul).resolve_left hpow_ne
  have huniq := existsUnique_pdPseudoPoly_eq_zero h0 hlt.ne ht hlt_ereal
  exact huniq.unique
    ⟨pdPseudoInv_mem_Icc ht, pdPseudoPoly_pdPseudoInv_eq_zero h0 hlt.ne ht hlt_ereal⟩
    ⟨hx, hpoly0⟩

/-! ### 3. Exact Closed Form for `λ = -2` (Supplement S3, Equation (S1)) -/

/-- Explicit evaluation `pdGen (-2) x = 0.5 * (x⁻¹ + x - 2)` for all `x : ℝ`. -/
theorem pdGen_neg_two (x : ℝ) :
    pdGen (-2) x = 0.5 * (x⁻¹ + x - 2) := by
  rw [pdGen_of_ne (by norm_num) (by norm_num)]
  have hpow : x ^ ((-2 : ℝ) + 1) = x⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow]
  ring

private lemma pdGen_neg_two_add (u₁ u₂ : ℝ) :
    pdGen (-2) u₁ + pdGen (-2) u₂ = 0.5 * (u₁⁻¹ + u₁ + u₂⁻¹ + u₂ - 4) := by
  rw [pdGen_neg_two u₁, pdGen_neg_two u₂]
  ring

/-- Closed-form strict inverse at $\lambda = -2$:
$\phi_{-2}^{-1}(t) = 1 + t - \sqrt{t^2 + 2 t}$ for all $t \ge 0$. -/
theorem pdPseudoInv_neg_two {t : ℝ} (ht : 0 ≤ t) :
    pdPseudoInv (-2) t = 1 + t - Real.sqrt (t ^ 2 + 2 * t) := by
  set r : ℝ := Real.sqrt (t ^ 2 + 2 * t)
  set x : ℝ := 1 + t - r
  have hrad_nn : 0 ≤ t ^ 2 + 2 * t := by nlinarith
  have hr_sq : r ^ 2 = t ^ 2 + 2 * t := Real.sq_sqrt hrad_nn
  have hr_lt : r < 1 + t := by
    by_contra hge
    push Not at hge
    nlinarith [hr_sq]
  have ht_le_r : t ≤ r := by
    by_contra hlt
    push Not at hlt
    nlinarith [hr_sq, Real.sqrt_nonneg (t ^ 2 + 2 * t)]
  have hx_pos : 0 < x := by linarith
  have hx_le : x ≤ 1 := by linarith
  have hprod : x * (1 + t + r) = 1 := by
    dsimp [x]
    nlinarith [hr_sq]
  have hx_inv : x⁻¹ = 1 + t + r := inv_eq_of_mul_eq_one_right hprod
  have hgen : pdGen (-2) x = t := by
    rw [pdGen_neg_two x, hx_inv]
    dsimp [x]
    ring
  rw [← hgen]
  exact pdPseudoInv_pdGen ⟨hx_pos, hx_le⟩

/-- Closed-form evaluation of `pdCopula (-2)` on `(0, 1] × (0, 1]`. -/
theorem pdCopula_neg_two_of_pos {u₁ u₂ : unitInterval} (hu₁ : 0 < (u₁ : ℝ))
    (hu₂ : 0 < (u₂ : ℝ)) :
    let S := (u₁ : ℝ)⁻¹ + u₁ + (u₂ : ℝ)⁻¹ + u₂ - 4
    pdCopula (-2) u₁ u₂ = 1 + 0.5 * S - Real.sqrt (0.25 * S ^ 2 + S) := by
  intro S
  have ht_eq : pdGen (-2) u₁ + pdGen (-2) u₂ = 0.5 * S :=
    pdGen_neg_two_add u₁ u₂
  have ht_nn : 0 ≤ 0.5 * S := by
    rw [← ht_eq]
    exact add_nonneg (pdGen_nonneg (-2) hu₁) (pdGen_nonneg (-2) hu₂)
  rw [pdCopula_apply_of_pos (-2) hu₁ hu₂, ht_eq, pdPseudoInv_neg_two ht_nn]
  have hsq : (0.5 * S) ^ 2 + 2 * (0.5 * S) = 0.25 * S ^ 2 + S := by ring
  rw [hsq]

/-- Full closed-form evaluation of `pdCopula (-2)` on `unitInterval × unitInterval`, vanishing on
the zero coordinate axes and matching the quadratic-radical expression on `(0, 1] × (0, 1]`. -/
theorem pdCopula_neg_two (u₁ u₂ : unitInterval) :
    pdCopula (-2) u₁ u₂ =
      if (u₁ : ℝ) = 0 ∨ (u₂ : ℝ) = 0 then 0
      else
        let S := (u₁ : ℝ)⁻¹ + u₁ + (u₂ : ℝ)⁻¹ + u₂ - 4
        1 + 0.5 * S - Real.sqrt (0.25 * S ^ 2 + S) := by
  rw [pdCopula_apply]
  split_ifs with hzero
  · rfl
  · push Not at hzero
    have hu₁ : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 (Ne.symm hzero.1)
    have hu₂ : 0 < (u₂ : ℝ) := lt_of_le_of_ne u₂.2.1 (Ne.symm hzero.2)
    rw [← pdCopula_apply_of_pos (-2) hu₁ hu₂]
    exact pdCopula_neg_two_of_pos hu₁ hu₂

/-- Zero-set characterization for `pdCopula (-2)`: equals `unitAxesReal`. -/
theorem copulaZeroSet_pdCopula_neg_two :
    copulaZeroSet (pdCopula (-2)) = unitAxesReal :=
  copulaZeroSet_pdCopula_of_le (by norm_num)

/-- Closed-form copula density `pdCopulaDensity (-2)` on `(0, 1)²` in terms of
$c = 1 + S / 2 - \sqrt{S^2 / 4 + S}$ where $S = u_1^{-1} + u_1 + u_2^{-1} + u_2 - 4$. -/
theorem pdCopulaDensity_neg_two {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    let S := u₁⁻¹ + u₁ + u₂⁻¹ + u₂ - 4
    let c := 1 + 0.5 * S - Real.sqrt (0.25 * S ^ 2 + S)
    pdCopulaDensity (-2) u₁ u₂ =
      2 * c⁻¹ ^ 3 * (u₁⁻¹ ^ 2 - 1) * (u₂⁻¹ ^ 2 - 1) / (c⁻¹ ^ 2 - 1) ^ 3 := by
  intro S c
  have hlt : (pdGen (-2) u₁ + pdGen (-2) u₂ : EReal) < pdGenZero (-2) := by
    rw [pdGenZero_of_le (by norm_num)]
    exact EReal.coe_lt_top _
  have ht_eq : pdGen (-2) u₁ + pdGen (-2) u₂ = 0.5 * S :=
    pdGen_neg_two_add u₁ u₂
  have ht_nn : 0 ≤ 0.5 * S := by
    rw [← ht_eq]
    exact add_nonneg (pdGen_nonneg (-2) hu₁.1) (pdGen_nonneg (-2) hu₂.1)
  have hc_eq : pdPseudoInv (-2) (pdGen (-2) u₁ + pdGen (-2) u₂) = c := by
    rw [ht_eq, pdPseudoInv_neg_two ht_nn]
    have hsq : (0.5 * S) ^ 2 + 2 * (0.5 * S) = 0.25 * S ^ 2 + S := by ring
    rw [hsq]
  rw [pdCopulaDensity_def]
  simp only [hu₁, hu₂, hlt, and_self, ↓reduceIte, show (-2 : ℝ) ≠ 0 by norm_num,
    show (-2 : ℝ) ≠ -1 by norm_num, hc_eq]
  have hc_pow3 : c ^ ((-2 : ℝ) - 1) = c⁻¹ ^ 3 := by
    rw [show (-2 : ℝ) - 1 = -(3 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
      inv_pow]
  have hc_pow2 : c ^ (-2 : ℝ) = c⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
      inv_pow]
  have hu₁_pow2 : u₁ ^ (-2 : ℝ) = u₁⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
      inv_pow]
  have hu₂_pow2 : u₂ ^ (-2 : ℝ) = u₂⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
      inv_pow]
  rw [hc_pow3, hc_pow2, hu₁_pow2, hu₂_pow2]
  ring

/-- Simplified positive rational expression for `pdCopulaDensity (-2)` on `(0, 1)²`. -/
theorem pdCopulaDensity_neg_two_eq_div {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    let S := u₁⁻¹ + u₁ + u₂⁻¹ + u₂ - 4
    let c := 1 + 0.5 * S - Real.sqrt (0.25 * S ^ 2 + S)
    pdCopulaDensity (-2) u₁ u₂ =
      2 * c ^ 3 * (1 - u₁ ^ 2) * (1 - u₂ ^ 2) / (u₁ ^ 2 * u₂ ^ 2 * (1 - c ^ 2) ^ 3) := by
  intro S c
  have hlt : (pdGen (-2) u₁ + pdGen (-2) u₂ : EReal) < pdGenZero (-2) := by
    rw [pdGenZero_of_le (by norm_num)]
    exact EReal.coe_lt_top _
  have ht_eq : pdGen (-2) u₁ + pdGen (-2) u₂ = 0.5 * S :=
    pdGen_neg_two_add u₁ u₂
  have ht_nn : 0 ≤ 0.5 * S := by
    rw [← ht_eq]
    exact add_nonneg (pdGen_nonneg (-2) hu₁.1) (pdGen_nonneg (-2) hu₂.1)
  have hc_eq : pdPseudoInv (-2) (pdGen (-2) u₁ + pdGen (-2) u₂) = c := by
    rw [ht_eq, pdPseudoInv_neg_two ht_nn]
    have hsq : (0.5 * S) ^ 2 + 2 * (0.5 * S) = 0.25 * S ^ 2 + S := by ring
    rw [hsq]
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← hc_eq]
    exact pdPseudoInv_mem_Ioo
      (add_pos (pdGen_pos_of_mem_Ioo hu₁) (pdGen_pos_of_mem_Ioo hu₂)) hlt
  have hc_ne : c ≠ 0 := hc_mem.1.ne'
  have hc2_ne : 1 - c ^ 2 ≠ 0 := by nlinarith [hc_mem.1, hc_mem.2]
  have hc_inv_ne : c⁻¹ ^ 2 - 1 ≠ 0 := by
    intro heq
    have hmul : (c⁻¹ ^ 2 - 1) * c ^ 2 = 1 - c ^ 2 := by field_simp [hc_ne]
    rw [heq, zero_mul] at hmul
    exact hc2_ne hmul.symm
  rw [pdCopulaDensity_neg_two hu₁ hu₂]
  change 2 * c⁻¹ ^ 3 * (u₁⁻¹ ^ 2 - 1) * (u₂⁻¹ ^ 2 - 1) / (c⁻¹ ^ 2 - 1) ^ 3 =
    2 * c ^ 3 * (1 - u₁ ^ 2) * (1 - u₂ ^ 2) / (u₁ ^ 2 * u₂ ^ 2 * (1 - c ^ 2) ^ 3)
  field_simp [hc_ne, hu₁.1.ne', hu₂.1.ne', hc_inv_ne, hc2_ne]

/-- Mixed second partial derivative of `(pdCopula (-2)).cdf` on `(0, 1)²`. -/
theorem deriv_deriv_pdCopula_cdf_neg_two {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1) :
    let S := u₁⁻¹ + u₁ + u₂⁻¹ + u₂ - 4
    let c := 1 + 0.5 * S - Real.sqrt (0.25 * S ^ 2 + S)
    deriv (fun u ↦ deriv (fun v ↦ (pdCopula (-2)).cdf u v) u₂) u₁ =
      2 * c⁻¹ ^ 3 * (u₁⁻¹ ^ 2 - 1) * (u₂⁻¹ ^ 2 - 1) / (c⁻¹ ^ 2 - 1) ^ 3 := by
  have hlt : (pdGen (-2) u₁ + pdGen (-2) u₂ : EReal) < pdGenZero (-2) := by
    rw [pdGenZero_of_le (by norm_num)]
    exact EReal.coe_lt_top _
  rw [deriv_deriv_pdCopula_cdf (-2) hu₁ hu₂ hlt]
  exact pdCopulaDensity_neg_two hu₁ hu₂

/-! ### 4. Exact Closed Form for `λ = -1/2` and Erratum 2 (Supplement S3, Equations (S2)–(S3)) -/

/-- Explicit evaluation `pdGen (-1 / 2) x = 2 * (1 - Real.sqrt x) ^ 2` for `0 ≤ x`. -/
theorem pdGen_neg_half {x : ℝ} (hx : 0 ≤ x) :
    pdGen (-1 / 2) x = 2 * (1 - Real.sqrt x) ^ 2 := by
  rw [pdGen_of_ne (by norm_num) (by norm_num)]
  have hpow : x ^ ((-1 / 2 : ℝ) + 1) = Real.sqrt x := by
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hpow]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  calc (Real.sqrt x - x + (-1 / 2) * (1 - x)) / ((-1 / 2) * (-1 / 2 + 1))
      = 2 * (1 - Real.sqrt x) ^ 2 - 2 * (Real.sqrt x ^ 2 - x) := by ring
    _ = 2 * (1 - Real.sqrt x) ^ 2 := by rw [hsq]; ring

private lemma pdGen_neg_half_add {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    pdGen (-1 / 2) u₁ + pdGen (-1 / 2) u₂ =
      2 * (2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂)) := by
  rw [pdGen_neg_half hu₁, pdGen_neg_half hu₂]
  have hs₁ : Real.sqrt u₁ ^ 2 = u₁ := Real.sq_sqrt hu₁
  have hs₂ : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt hu₂
  linarith

private lemma pdGen_add_lt_pdGenZero_neg_half {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hT : 2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂) < 1) :
    (pdGen (-1 / 2) u₁ + pdGen (-1 / 2) u₂ : EReal) < pdGenZero (-1 / 2) := by
  have hlam : (-1 : ℝ) < -1 / 2 := by norm_num
  rw [pdGenZero_of_lt hlam, ← EReal.coe_add, EReal.coe_lt_coe_iff,
    pdGen_neg_half_add hu₁ hu₂]
  norm_num
  linarith

/-- Closed-form pseudoinverse at $\lambda = -1/2$:
$\phi_{-1/2}^{[-1]}(t) = 1 + t/2 - 2\sqrt{t/2}$ for $0 \le t < 2$, and $0$ for $t \ge 2$. -/
theorem pdPseudoInv_neg_half {t : ℝ} (ht : 0 ≤ t) :
    pdPseudoInv (-1 / 2) t = if t < 2 then 1 + t / 2 - 2 * Real.sqrt (t / 2) else 0 := by
  have hlam : (-1 : ℝ) < -1 / 2 := by norm_num
  split_ifs with hlt
  · set x : ℝ := 1 + t / 2 - 2 * Real.sqrt (t / 2)
    have hhalf_nn : 0 ≤ t / 2 := by positivity
    have hhalf_lt : t / 2 < 1 := by linarith
    have hsqrt_lt : Real.sqrt (t / 2) < 1 :=
      Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hhalf_lt)
    have hsqrt_sq : Real.sqrt (t / 2) ^ 2 = t / 2 := Real.sq_sqrt hhalf_nn
    have hx_eq : x = (1 - Real.sqrt (t / 2)) ^ 2 := by
      dsimp [x]
      linarith
    have hx_nn : 0 ≤ x := by rw [hx_eq]; exact sq_nonneg _
    have hx_le : x ≤ 1 := by
      rw [hx_eq]
      have h1 : 0 ≤ 1 - Real.sqrt (t / 2) := by linarith
      have h2 : 1 - Real.sqrt (t / 2) ≤ 1 := by linarith [Real.sqrt_nonneg (t / 2)]
      nlinarith
    have hsqrt_x : Real.sqrt x = 1 - Real.sqrt (t / 2) := by
      rw [hx_eq, Real.sqrt_sq (by linarith)]
    have hgen : pdGen (-1 / 2) x = t := by
      rw [pdGen_neg_half hx_nn, hsqrt_x]
      have hid : 2 * (1 - (1 - Real.sqrt (t / 2))) ^ 2 = 2 * Real.sqrt (t / 2) ^ 2 := by ring
      rw [hid, hsqrt_sq]
      ring
    rw [← hgen]
    exact pdPseudoInv_pdGen_of_lt hlam ⟨hx_nn, hx_le⟩
  · push Not at hlt
    exact pdPseudoInv_eq_zero_of_ge hlam (by linarith)

/-- Squared form `pdPseudoInv (-1 / 2) t = (1 - Real.sqrt (t / 2)) ^ 2` for `0 ≤ t < 2`. -/
theorem pdPseudoInv_neg_half_eq_sq {t : ℝ} (ht : 0 ≤ t) (hlt : t < 2) :
    pdPseudoInv (-1 / 2) t = (1 - Real.sqrt (t / 2)) ^ 2 := by
  rw [pdPseudoInv_neg_half ht, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, sub_sq, one_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- Closed-form evaluation of `pdCopula (-1 / 2)` on `unitInterval × unitInterval`. -/
theorem pdCopula_neg_half (u₁ u₂ : unitInterval) :
    let T := 2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂)
    pdCopula (-1 / 2) u₁ u₂ =
      if T < 1 then 3 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂) - 2 * Real.sqrt T
      else 0 := by
  intro T
  have hlam : (-1 : ℝ) < -1 / 2 := by norm_num
  have hT_nn : 0 ≤ T := by
    have hs₁ : Real.sqrt u₁ ^ 2 = u₁ := Real.sq_sqrt u₁.2.1
    have hs₂ : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt u₂.2.1
    have hid : T = (1 - Real.sqrt u₁) ^ 2 + (1 - Real.sqrt u₂) ^ 2 := by
      dsimp [T]; linarith
    rw [hid]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum : 2 * (2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂)) = 2 * T := rfl
  rw [pdCopula_apply_of_lt hlam, pdGen_neg_half_add u₁.2.1 u₂.2.1, hsum,
    pdPseudoInv_neg_half (by positivity)]
  split_ifs with h1 h2
  · rw [show (2 * T) / 2 = T by ring]
    dsimp [T]
    ring
  · exfalso; linarith
  · exfalso; linarith
  · rfl

/-- Zero-set characterization for `pdCopula (-1 / 2)` on `[0, 1]²`. -/
theorem mem_copulaZeroSet_pdCopula_neg_half_iff {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    (u₁, u₂) ∈ copulaZeroSet (pdCopula (-1 / 2)) ↔
      1 ≤ 2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂) := by
  have hlam : (-1 : ℝ) < -1 / 2 := by norm_num
  rw [mem_copulaZeroSet_pdCopula_of_lt_iff hlam hu₁ hu₂,
    pdGen_neg_half_add hu₁.1 hu₂.1]
  have hval : (1 : ℝ) / (-1 / 2 + 1) = 2 := by norm_num
  rw [hval]
  constructor <;> intro h <;> linarith

/-- On the interior active domain $u_1, u_2 \in (0, 1)$ with
$T(u_1, u_2) := 2 - 2(\sqrt{u_1} + \sqrt{u_2}) + u_1 + u_2 < 1$, `pdCopulaDensity (-1 / 2) u₁ u₂`
equals $(1 - (\sqrt{u_1})^{-1})(1 - (\sqrt{u_2})^{-1}) / (2 T(u_1, u_2)^{3/2})$. -/
theorem pdCopulaDensity_neg_half {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hT : 2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂) < 1) :
    pdCopulaDensity (-1 / 2) u₁ u₂ =
      ((1 - (Real.sqrt u₁)⁻¹) * (1 - (Real.sqrt u₂)⁻¹)) /
        (2 * (2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + u₁ + u₂) ^ ((3 : ℝ) / 2)) := by
  set T : ℝ := 2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂)
  have hs₁ : Real.sqrt u₁ ^ 2 = u₁ := Real.sq_sqrt hu₁.1.le
  have hs₂ : Real.sqrt u₂ ^ 2 = u₂ := Real.sq_sqrt hu₂.1.le
  have hT_eq : T = (1 - Real.sqrt u₁) ^ 2 + (1 - Real.sqrt u₂) ^ 2 := by
    dsimp [T]; linarith
  have hsqrt₁_lt : Real.sqrt u₁ < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu₁.2)
  have hT_pos : 0 < T := by
    rw [hT_eq]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)
  have hT_lt : T < 1 := hT
  have hsum : pdGen (-1 / 2) u₁ + pdGen (-1 / 2) u₂ = 2 * T :=
    pdGen_neg_half_add hu₁.1.le hu₂.1.le
  have hlt : (pdGen (-1 / 2) u₁ + pdGen (-1 / 2) u₂ : EReal) < pdGenZero (-1 / 2) :=
    pdGen_add_lt_pdGenZero_neg_half hu₁.1.le hu₂.1.le hT
  set r : ℝ := 1 - Real.sqrt T
  have hr_pos : 0 < r := by
    have hsqrtT_lt : Real.sqrt T < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hT_lt)
    dsimp [r]; linarith
  have hc_eq : pdPseudoInv (-1 / 2) (pdGen (-1 / 2) u₁ + pdGen (-1 / 2) u₂) = r ^ 2 := by
    rw [hsum, pdPseudoInv_neg_half_eq_sq (by positivity) (by linarith),
      show (2 * T) / 2 = T by ring]
  have hc_rpow_half : (r ^ 2) ^ (-1 / 2 : ℝ) = r⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hc_rpow_sub : (r ^ 2) ^ ((-1 / 2 : ℝ) - 1) = r⁻¹ ^ 3 := by
    rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      show ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -(3 : ℕ) by norm_num,
      Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow]
  have hu₁_rpow : u₁ ^ (-1 / 2 : ℝ) = (Real.sqrt u₁)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu₁.1.le, ← Real.sqrt_eq_rpow]
  have hu₂_rpow : u₂ ^ (-1 / 2 : ℝ) = (Real.sqrt u₂)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu₂.1.le, ← Real.sqrt_eq_rpow]
  have hsqrtT_pow3 : Real.sqrt T ^ 3 = T ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
    norm_num
  have hr_sub_ne : r⁻¹ - 1 ≠ 0 := by
    intro heq
    have hmul : (r⁻¹ - 1) * r = 1 - r := by field_simp [hr_pos.ne']
    rw [heq, zero_mul] at hmul
    have h1r : 1 - r = Real.sqrt T := by dsimp [r]; ring
    rw [h1r] at hmul
    linarith [Real.sqrt_pos.mpr hT_pos]
  have hT_pow_ne : T ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
  rw [pdCopulaDensity_def]
  simp only [hu₁, hu₂, hlt, and_self, ↓reduceIte, show (-1 / 2 : ℝ) ≠ 0 by norm_num,
    show (-1 / 2 : ℝ) ≠ -1 by norm_num, hc_eq, hc_rpow_half, hc_rpow_sub, hu₁_rpow, hu₂_rpow]
  rw [show 2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + u₁ + u₂ = T by dsimp [T]; ring]
  have hden : (r⁻¹ - 1) ^ 3 * r ^ 3 = T ^ ((3 : ℝ) / 2) := by
    calc (r⁻¹ - 1) ^ 3 * r ^ 3 = ((r⁻¹ - 1) * r) ^ 3 := by ring
      _ = (1 - r) ^ 3 := by congr 1; field_simp [hr_pos.ne']
      _ = Real.sqrt T ^ 3 := by dsimp [r]; ring_nf
      _ = T ^ ((3 : ℝ) / 2) := hsqrtT_pow3
  have hlhs_eq :
      -((-1 / 2 : ℝ) * r⁻¹ ^ 3 * ((Real.sqrt u₁)⁻¹ - 1) * ((Real.sqrt u₂)⁻¹ - 1)) /
        (r⁻¹ - 1) ^ 3 =
      (((1 - (Real.sqrt u₁)⁻¹) * (1 - (Real.sqrt u₂)⁻¹)) / 2) / ((r⁻¹ - 1) ^ 3 * r ^ 3) := by
    field_simp [hr_pos.ne', hr_sub_ne]
    ring
  rw [hlhs_eq, hden]
  field_simp [hT_pow_ne]

/-- Exact mixed second partial derivative of `(pdCopula (-1 / 2)).cdf` on the interior active
domain. -/
theorem deriv_deriv_pdCopula_cdf_neg_half {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hT : 2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + (u₁ + u₂) < 1) :
    deriv (fun u ↦ deriv (fun v ↦ (pdCopula (-1 / 2)).cdf u v) u₂) u₁ =
      ((1 - (Real.sqrt u₁)⁻¹) * (1 - (Real.sqrt u₂)⁻¹)) /
        (2 * (2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + u₁ + u₂) ^ ((3 : ℝ) / 2)) := by
  have hlt := pdGen_add_lt_pdGenZero_neg_half hu₁.1.le hu₂.1.le hT
  rw [deriv_deriv_pdCopula_cdf (-1 / 2) hu₁ hu₂ hlt]
  exact pdCopulaDensity_neg_half hu₁ hu₂ hT

/-- Candidate $\lambda = -1/2$ copula density expression omitting the denominator factor `2`. -/
def pdCopulaDensityPaperNegHalf (u₁ u₂ : ℝ) : ℝ :=
  ((1 - (Real.sqrt u₁)⁻¹) * (1 - (Real.sqrt u₂)⁻¹)) /
    ((2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + u₁ + u₂) ^ ((3 : ℝ) / 2))

/-- Definitional unfolding of `pdCopulaDensityPaperNegHalf`. -/
theorem pdCopulaDensityPaperNegHalf_def (u₁ u₂ : ℝ) :
    pdCopulaDensityPaperNegHalf u₁ u₂ =
      ((1 - (Real.sqrt u₁)⁻¹) * (1 - (Real.sqrt u₂)⁻¹)) /
        ((2 - 2 * (Real.sqrt u₁ + Real.sqrt u₂) + u₁ + u₂) ^ ((3 : ℝ) / 2)) :=
  (rfl)

/-- At $(u_1, u_2) = (1/4, 1/4)$ (in the interior active domain of $C_{-1/2}$),
`pdCopulaDensityPaperNegHalf (1 / 4) (1 / 4)` disagrees with the mixed second partial derivative of
`(pdCopula (-1 / 2)).cdf` by a factor of `2`. -/
theorem erratum_pdCopulaDensity_neg_half :
    pdCopulaDensityPaperNegHalf (1 / 4) (1 / 4) ≠
      deriv (fun u ↦ deriv (fun v ↦ (pdCopula (-1 / 2)).cdf u v) (1 / 4)) (1 / 4) := by
  have h14 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsqrt14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hT_val : 2 - 2 * (Real.sqrt (1 / 4) + Real.sqrt (1 / 4)) + (1 / 4 + 1 / 4) = 1 / 2 := by
    rw [hsqrt14]
    norm_num
  have hT_lt : 2 - 2 * (Real.sqrt (1 / 4) + Real.sqrt (1 / 4)) + (1 / 4 + 1 / 4) < 1 := by
    rw [hT_val]
    norm_num
  rw [deriv_deriv_pdCopula_cdf_neg_half h14 h14 hT_lt, pdCopulaDensityPaperNegHalf_def]
  rw [show 2 - 2 * (Real.sqrt (1 / 4) + Real.sqrt (1 / 4)) + 1 / 4 + 1 / 4 =
      2 - 2 * (Real.sqrt (1 / 4) + Real.sqrt (1 / 4)) + (1 / 4 + 1 / 4) by ring,
    hT_val, hsqrt14]
  have hnum : (1 - (1 / 2 : ℝ)⁻¹) * (1 - (1 / 2 : ℝ)⁻¹) = 1 := by norm_num
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [hnum]
  intro heq
  field_simp [hpow_pos.ne'] at heq
  norm_num at heq

/-! ### 5. Exact Closed Form for `λ = 1` (Supplement S3, Equations (S4)–(S5)) -/

/-- Explicit evaluation `pdGen 1 x = (1 - x) ^ 2 / 2` for all `x : ℝ`. -/
theorem pdGen_one_param (x : ℝ) : pdGen 1 x = (1 - x) ^ 2 / 2 := by
  rw [pdGen_of_ne (by norm_num) (by norm_num)]
  have hpow : x ^ ((1 : ℝ) + 1) = x ^ 2 := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  ring

private lemma pdGen_one_add (u₁ u₂ : ℝ) :
    pdGen 1 u₁ + pdGen 1 u₂ = (u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2) / 2 := by
  rw [pdGen_one_param, pdGen_one_param]
  ring

private lemma pdGen_add_lt_pdGenZero_one {u₁ u₂ : ℝ}
    (hS : u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2 < 1) :
    (pdGen 1 u₁ + pdGen 1 u₂ : EReal) < pdGenZero 1 := by
  have hlam : (-1 : ℝ) < 1 := by norm_num
  rw [pdGenZero_of_lt hlam, ← EReal.coe_add, EReal.coe_lt_coe_iff, pdGen_one_add]
  norm_num
  linarith

/-- Closed-form pseudoinverse at $\lambda = 1$:
$\phi_1^{[-1]}(t) = 1 - \sqrt{2 t}$ for $0 \le t < 1/2$, and $0$ for $t \ge 1/2$. -/
theorem pdPseudoInv_one {t : ℝ} (ht : 0 ≤ t) :
    pdPseudoInv 1 t = if t < 1 / 2 then 1 - Real.sqrt (2 * t) else 0 := by
  have hlam : (-1 : ℝ) < 1 := by norm_num
  split_ifs with hlt
  · set x : ℝ := 1 - Real.sqrt (2 * t)
    have h2t_nn : 0 ≤ 2 * t := by positivity
    have h2t_lt : 2 * t < 1 := by linarith
    have hsqrt_lt : Real.sqrt (2 * t) < 1 :=
      Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using h2t_lt)
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [Real.sqrt_nonneg (2 * t)]⟩
    have hgen : pdGen 1 x = t := by
      rw [pdGen_one_param]
      have hid : (1 - x) ^ 2 = Real.sqrt (2 * t) ^ 2 := by dsimp [x]; ring_nf
      rw [hid, Real.sq_sqrt h2t_nn]
      ring
    rw [← hgen]
    exact pdPseudoInv_pdGen_of_lt hlam hx_mem
  · push Not at hlt
    exact pdPseudoInv_eq_zero_of_ge hlam (by linarith)

/-- Closed-form evaluation of `pdCopula 1` on `unitInterval × unitInterval`:
$C_1(u_1, u_2) = \max(1 - \sqrt{u_1^2 - 2 u_1 + u_2^2 - 2 u_2 + 2}, 0)$. -/
theorem pdCopula_one (u₁ u₂ : unitInterval) :
    pdCopula 1 u₁ u₂ =
      max (1 - Real.sqrt ((u₁ : ℝ) ^ 2 - 2 * u₁ + (u₂ : ℝ) ^ 2 - 2 * u₂ + 2)) 0 := by
  set S : ℝ := (u₁ : ℝ) ^ 2 - 2 * u₁ + (u₂ : ℝ) ^ 2 - 2 * u₂ + 2
  have hlam : (-1 : ℝ) < 1 := by norm_num
  have hS_nn : 0 ≤ S := by
    have hid : S = (1 - (u₁ : ℝ)) ^ 2 + (1 - (u₂ : ℝ)) ^ 2 := by dsimp [S]; ring
    rw [hid]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [pdCopula_apply_of_lt hlam, pdGen_one_add, pdPseudoInv_one (by positivity),
    show 2 * (S / 2) = S by ring]
  split_ifs with hlt
  · have hlt_real : S < 1 := by linarith
    have hsqrt_lt : Real.sqrt S < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hlt_real)
    exact (max_eq_left (by linarith)).symm
  · push Not at hlt
    have hge_real : 1 ≤ S := by linarith
    have hsqrt_ge : 1 ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (by linarith)
    exact (max_eq_right (by linarith)).symm

/-- Zero-set characterization for `pdCopula 1` on `[0, 1]²`. -/
theorem mem_copulaZeroSet_pdCopula_one_iff {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    (u₁, u₂) ∈ copulaZeroSet (pdCopula 1) ↔ 1 ≤ u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2 := by
  have hlam : (-1 : ℝ) < 1 := by norm_num
  rw [mem_copulaZeroSet_pdCopula_of_lt_iff hlam hu₁ hu₂, pdGen_one_add]
  constructor <;> intro h <;> linarith

/-- Zero-curve characterization for `pdCopula 1` on `[0, 1]²`:
`u₁^2 - 2 u₁ + u₂^2 - 2 u₂ + 2 = 1`. -/
theorem mem_pdZeroCurve_one_iff {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1) :
    (u₁, u₂) ∈ pdZeroCurve 1 ↔ u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2 = 1 := by
  rw [pdZeroCurve_def, Set.mem_ofPred_eq]
  simp only [hu₁, hu₂, true_and, show (-1 : ℝ) < 1 by norm_num, ↓reduceIte, pdGen_one_param]
  constructor <;> intro h <;> linarith

/-- Closed-form copula density `pdCopulaDensity 1` on the interior active domain
$u_1, u_2 \in (0, 1)$ with $u_1^2 - 2 u_1 + u_2^2 - 2 u_2 + 2 < 1$. -/
theorem pdCopulaDensity_one {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hS : u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2 < 1) :
    pdCopulaDensity 1 u₁ u₂ =
      (u₁ - 1) * (u₂ - 1) / (u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2) ^ ((3 : ℝ) / 2) := by
  set S : ℝ := u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2
  have hS_eq : S = (1 - u₁) ^ 2 + (1 - u₂) ^ 2 := by dsimp [S]; ring
  have hS_pos : 0 < S := by
    rw [hS_eq]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith [hu₁.2])) (sq_nonneg _)
  have hlt : (pdGen 1 u₁ + pdGen 1 u₂ : EReal) < pdGenZero 1 := pdGen_add_lt_pdGenZero_one hS
  have hc_eq : pdPseudoInv 1 (pdGen 1 u₁ + pdGen 1 u₂) = 1 - Real.sqrt S := by
    rw [pdGen_one_add, pdPseudoInv_one (by positivity), show 2 * (S / 2) = S by ring,
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hS] : S / 2 < 1 / 2) h]
  have hsqrtS_pow3 : Real.sqrt S ^ 3 = S ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
    norm_num
  rw [pdCopulaDensity_def]
  simp only [hu₁, hu₂, hlt, and_self, ↓reduceIte, one_ne_zero, show (1 : ℝ) ≠ -1 by norm_num,
    hc_eq, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
  rw [show (1 - Real.sqrt S - 1) ^ 3 = -(Real.sqrt S ^ 3) by ring, hsqrtS_pow3]
  ring

/-- Exact mixed second partial derivative of `(pdCopula 1).cdf` on the interior active domain
$u_1, u_2 \in (0, 1)$ with $u_1^2 - 2 u_1 + u_2^2 - 2 u_2 + 2 < 1$. -/
theorem deriv_deriv_pdCopula_cdf_one {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hS : u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2 < 1) :
    deriv (fun u ↦ deriv (fun v ↦ (pdCopula 1).cdf u v) u₂) u₁ =
      (u₁ - 1) * (u₂ - 1) / (u₁ ^ 2 - 2 * u₁ + u₂ ^ 2 - 2 * u₂ + 2) ^ ((3 : ℝ) / 2) := by
  have hlt : (pdGen 1 u₁ + pdGen 1 u₂ : EReal) < pdGenZero 1 := pdGen_add_lt_pdGenZero_one hS
  rw [deriv_deriv_pdCopula_cdf 1 hu₁ hu₂ hlt]
  exact pdCopulaDensity_one hu₁ hu₂ hS

/-- Concordance comparison across the three closed-form cases:
$C_1 \le C_{-1/2} \le C_{-2}$. -/
theorem pdCopula_one_le_neg_half_le_neg_two :
    pdCopula 1 ≤ pdCopula (-1 / 2) ∧ pdCopula (-1 / 2) ≤ pdCopula (-2) :=
  ⟨thm_ordering (by norm_num), thm_ordering (by norm_num)⟩

end Papers.arxiv_2510_06177

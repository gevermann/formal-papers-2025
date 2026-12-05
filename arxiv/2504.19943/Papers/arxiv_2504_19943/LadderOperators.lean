module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator

/-!
# Harmonic-Oscillator Ladder Operators on Smooth and Schwartz Spaces

This module formalizes the differential realization of the harmonic-oscillator creation and
annihilation operators `a⁺ = (-∂ₓ + x) / √2` and `a⁻ = (∂ₓ + x) / √2` on smooth functions
`SmoothMap Ω ℂ`, Schwartz functions `𝓢(ℝ, ℂ)`, and `L²(ℝ; ℂ)` (Section 2.1 of
`arXiv:2504.19943v2`).

## Main declarations

* `coordSmooth`, `posSmoothCLM`, `derivSmoothCLM`: coordinate multiplication and `∂ₓ` operators on
  `SmoothMap Ω ℂ`.
* `annihSmoothCLM`, `creatSmoothCLM`, `numberSmoothCLM`, `antiNumberSmoothCLM`: `a⁻`, `a⁺`,
  `N = a⁺ ∘ a⁻`, and `a⁻ ∘ a⁺` on `SmoothMap Ω ℂ`, with the canonical commutation relation
  `annihSmoothCLM_comp_creatSmoothCLM_sub` (`[a⁻, a⁺] = 1`).
* `posSchwartzCLM`, `derivSchwartzCLM`, `annihSchwartzCLM`, `creatSchwartzCLM`,
  `numberSchwartzCLM`, `antiNumberSchwartzCLM`: the corresponding continuous linear operators on
  `𝓢(ℝ, ℂ)`, intertwined with `SchwartzMap.toSmoothMapTopCLM ℂ`, together with true `L²(ℝ)`
  formal adjointness `inner_toLp_annihSchwartzCLM`.

## Source correspondence

* Section 2.1 (`25_JC_13august_arxiv_V2.tex`, lines 249–268):
  * Eqs (2.6)–(2.7): `annihSmoothCLM`, `creatSmoothCLM`,
    `annihSmoothCLM_comp_creatSmoothCLM_sub`, `annihSchwartzCLM_comp_creatSchwartzCLM_sub`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Complex MeasureTheory SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_19943

/-! ### 1. Differential and Ladder Operators on `SmoothMap Ω ℂ` -/

section SmoothOperators

variable (Ω : Opens ℝ)

/-- The real coordinate inclusion `x ↦ (x : ℂ)` as a smooth map on `Ω`. -/
def coordSmooth : SmoothMap Ω ℂ :=
  SmoothMap.ofContDiff Complex.ofRealCLM Complex.ofRealCLM.contDiff

theorem coordSmooth_def :
    coordSmooth Ω = SmoothMap.ofContDiff Complex.ofRealCLM Complex.ofRealCLM.contDiff :=
  rfl

@[simp, grind =]
theorem coordSmooth_apply (x : Ω) : coordSmooth Ω x = (x.1 : ℂ) :=
  rfl

/-- Position multiplication operator `f ↦ (x ↦ x * f x)` on `SmoothMap Ω ℂ`. -/
def posSmoothCLM : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ :=
  SmoothMap.mulLeftCLM (coordSmooth Ω)

theorem posSmoothCLM_def : posSmoothCLM Ω = SmoothMap.mulLeftCLM (coordSmooth Ω) :=
  rfl

@[simp, grind =]
theorem posSmoothCLM_apply (f : SmoothMap Ω ℂ) (x : Ω) :
    posSmoothCLM Ω f x = (x.1 : ℂ) * f x := by
  simp [posSmoothCLM_def]

/-- First-order spatial differentiation `∂ₓ` on `SmoothMap Ω ℂ`. -/
def derivSmoothCLM : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ :=
  SmoothMap.lineDerivCLM ℂ (1 : ℝ)

theorem derivSmoothCLM_def : derivSmoothCLM Ω = SmoothMap.lineDerivCLM ℂ (1 : ℝ) :=
  rfl

@[simp, grind =]
theorem derivSmoothCLM_apply (f : SmoothMap Ω ℂ) (x : Ω) :
    derivSmoothCLM Ω f x = fderiv ℝ f.extend x.1 1 :=
  SmoothMap.lineDerivCLM_apply_eq_fderiv ℂ 1 f x

/-- Pointwise evaluation of `derivSmoothCLM` in terms of the one-dimensional `deriv`. -/
theorem derivSmoothCLM_apply_eq_deriv (f : SmoothMap Ω ℂ) (x : Ω) :
    derivSmoothCLM Ω f x = deriv f.extend x.1 := by
  rw [derivSmoothCLM_apply, fderiv_apply_one_eq_deriv]

/-- Evaluating `derivSmoothCLM` on `SmoothMap.ofContDiffOn g hg` recovers `deriv g x`. -/
theorem derivSmoothCLM_ofContDiffOn (g : ℝ → ℂ) (hg : ContDiffOn ℝ ∞ g Ω) (x : Ω) :
    derivSmoothCLM Ω (SmoothMap.ofContDiffOn g hg) x = deriv g x.1 := by
  rw [derivSmoothCLM_def, SmoothMap.lineDerivCLM_ofContDiffOn_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- Evaluating `derivSmoothCLM` on `SmoothMap.ofContDiff g hg` recovers `deriv g x`. -/
theorem derivSmoothCLM_ofContDiff (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (x : Ω) :
    derivSmoothCLM Ω (SmoothMap.ofContDiff g hg) x = deriv g x.1 :=
  derivSmoothCLM_ofContDiffOn Ω g hg.contDiffOn x

/-- The derivative of the coordinate map `coordSmooth Ω` is the constant map `1`. -/
@[simp]
theorem derivSmoothCLM_coordSmooth : derivSmoothCLM Ω (coordSmooth Ω) = 1 := by
  ext x
  rw [coordSmooth_def, derivSmoothCLM_ofContDiff,
    (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).deriv]
  simp

/-- Harmonic-oscillator annihilation operator `a⁻ = (∂ₓ + x) / √2` on `SmoothMap Ω ℂ`. -/
def annihSmoothCLM : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (derivSmoothCLM Ω + posSmoothCLM Ω)

theorem annihSmoothCLM_def :
    annihSmoothCLM Ω = ((Real.sqrt 2 : ℂ)⁻¹) • (derivSmoothCLM Ω + posSmoothCLM Ω) :=
  rfl

@[simp, grind =]
theorem annihSmoothCLM_apply (f : SmoothMap Ω ℂ) (x : Ω) :
    annihSmoothCLM Ω f x =
      ((Real.sqrt 2 : ℂ)⁻¹) * (deriv f.extend x.1 + (x.1 : ℂ) * f x) := by
  simp only [annihSmoothCLM_def, smul_apply, add_apply, posSmoothCLM_apply,
    derivSmoothCLM_apply_eq_deriv, smul_eq_mul]

/-- Harmonic-oscillator creation operator `a⁺ = (-∂ₓ + x) / √2` on `SmoothMap Ω ℂ`. -/
def creatSmoothCLM : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (-derivSmoothCLM Ω + posSmoothCLM Ω)

theorem creatSmoothCLM_def :
    creatSmoothCLM Ω = ((Real.sqrt 2 : ℂ)⁻¹) • (-derivSmoothCLM Ω + posSmoothCLM Ω) :=
  rfl

@[simp, grind =]
theorem creatSmoothCLM_apply (f : SmoothMap Ω ℂ) (x : Ω) :
    creatSmoothCLM Ω f x =
      ((Real.sqrt 2 : ℂ)⁻¹) * (-deriv f.extend x.1 + (x.1 : ℂ) * f x) := by
  simp only [creatSmoothCLM_def, smul_apply, add_apply, neg_apply, posSmoothCLM_apply,
    derivSmoothCLM_apply_eq_deriv, smul_eq_mul]

/-- The harmonic-oscillator number operator `N = a⁺ ∘ a⁻` on `SmoothMap Ω ℂ`. -/
def numberSmoothCLM : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ :=
  (creatSmoothCLM Ω).comp (annihSmoothCLM Ω)

theorem numberSmoothCLM_def :
    numberSmoothCLM Ω = (creatSmoothCLM Ω).comp (annihSmoothCLM Ω) :=
  rfl

/-- The anti-ordered ladder product `a⁻ ∘ a⁺` on `SmoothMap Ω ℂ`. -/
def antiNumberSmoothCLM : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ :=
  (annihSmoothCLM Ω).comp (creatSmoothCLM Ω)

theorem antiNumberSmoothCLM_def :
    antiNumberSmoothCLM Ω = (annihSmoothCLM Ω).comp (creatSmoothCLM Ω) :=
  rfl

/-- Heisenberg commutation relation `[∂ₓ, x] = 1` on `SmoothMap Ω ℂ`. -/
@[simp]
theorem derivSmoothCLM_comp_posSmoothCLM_sub :
    (derivSmoothCLM Ω).comp (posSmoothCLM Ω) - (posSmoothCLM Ω).comp (derivSmoothCLM Ω) =
      ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ) := by
  ext f x
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, posSmoothCLM_def,
    derivSmoothCLM_def, SmoothMap.lineDerivCLM_mulLeftCLM,
    ← derivSmoothCLM_def, derivSmoothCLM_coordSmooth]
  simp

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, ← pow_two, hs, inv_eq_one_div]

/-- Canonical commutation relation `[a⁻, a⁺] = 1` on `SmoothMap Ω ℂ`. -/
@[simp]
theorem annihSmoothCLM_comp_creatSmoothCLM_sub :
    (annihSmoothCLM Ω).comp (creatSmoothCLM Ω) - (creatSmoothCLM Ω).comp (annihSmoothCLM Ω) =
      ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ) := by
  let D := derivSmoothCLM Ω
  let X := posSmoothCLM Ω
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hcomm : D * X - X * D = 1 := derivSmoothCLM_comp_posSmoothCLM_sub Ω
  have hA : annihSmoothCLM Ω = c • (D + X) := rfl
  have hC : creatSmoothCLM Ω = c • (-D + X) := rfl
  have hc : c * c = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
  change (annihSmoothCLM Ω) * (creatSmoothCLM Ω) - (creatSmoothCLM Ω) * (annihSmoothCLM Ω) = 1
  rw [hA, hC]
  calc
    (c • (D + X)) * (c • (-D + X)) - (c • (-D + X)) * (c • (D + X))
        = (c * c * 2) • (D * X - X * D) := by
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, add_mul, mul_add, neg_mul,
            mul_neg]
          module
    _ = 1 := by rw [hcomm, hc]; norm_num

/-- Identity `a⁻ ∘ a⁺ = a⁺ ∘ a⁻ + 1` on `SmoothMap Ω ℂ`. -/
theorem antiNumberSmoothCLM_eq_numberSmoothCLM_add_one :
    antiNumberSmoothCLM Ω = numberSmoothCLM Ω + ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ) := by
  rw [antiNumberSmoothCLM_def, numberSmoothCLM_def]
  exact sub_eq_iff_eq_add'.mp (annihSmoothCLM_comp_creatSmoothCLM_sub Ω)

/-- Explicit second-order differential action of `N = a⁺ ∘ a⁻` on `SmoothMap Ω ℂ`:
`N f = (-f'' + x² f - f) / 2`. -/
@[simp]
theorem numberSmoothCLM_apply (f : SmoothMap Ω ℂ) (x : Ω) :
    numberSmoothCLM Ω f x =
      (-(derivSmoothCLM Ω (derivSmoothCLM Ω f) x) + ((x.1 : ℂ) ^ 2 - 1) * f x) / 2 := by
  let D := derivSmoothCLM Ω
  let X := posSmoothCLM Ω
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hDX : D * X = X * D + 1 :=
    sub_eq_iff_eq_add'.mp (derivSmoothCLM_comp_posSmoothCLM_sub Ω)
  have hc : c * c = (1 / 2 : ℂ) := inv_sqrt_two_mul_self
  have hN : numberSmoothCLM Ω = (1 / 2 : ℂ) • (-(D * D) + X * X - 1) := by
    change (creatSmoothCLM Ω) * (annihSmoothCLM Ω) = (1 / 2 : ℂ) • (-(D * D) + X * X - 1)
    have hA : annihSmoothCLM Ω = c • (D + X) := rfl
    have hC : creatSmoothCLM Ω = c • (-D + X) := rfl
    rw [hA, hC]
    calc
      (c • (-D + X)) * (c • (D + X))
          = (c * c) • (-(D * D) - D * X + X * D + X * X) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, add_mul, mul_add, neg_mul]
            module
      _ = (1 / 2 : ℂ) • (-(D * D) + X * X - 1) := by
            rw [hc, hDX]
            module
  rw [hN]
  change ((1 / 2 : ℂ) * (-(D (D f) x) + X (X f) x - f x)) = _
  simp only [X, posSmoothCLM_apply]
  ring

/-- Explicit second-order differential action of `a⁻ ∘ a⁺` on `SmoothMap Ω ℂ`:
`(a⁻ ∘ a⁺) f = (-f'' + x² f + f) / 2`. -/
@[simp]
theorem antiNumberSmoothCLM_apply (f : SmoothMap Ω ℂ) (x : Ω) :
    antiNumberSmoothCLM Ω f x =
      (-(derivSmoothCLM Ω (derivSmoothCLM Ω f) x) + ((x.1 : ℂ) ^ 2 + 1) * f x) / 2 := by
  rw [antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, add_apply, add_apply,
    ContinuousLinearMap.id_apply, numberSmoothCLM_apply]
  ring

end SmoothOperators

/-! ### 2. Complex Schwartz Operators and `L²(ℝ)` Formal Adjointness -/

section SchwartzOperators

private theorem hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) := by
  have h : (fun x : ℝ ↦ (x : ℂ)) = ⇑Complex.ofRealCLM := by ext x; simp
  rw [h]
  exact Complex.ofRealCLM.hasTemperateGrowth

/-- Position multiplication operator `f ↦ (x ↦ x * f x)` on `𝓢(ℝ, ℂ)`. -/
def posSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

theorem posSchwartzCLM_def :
    posSchwartzCLM = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) :=
  rfl

@[simp, grind =]
theorem posSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    posSchwartzCLM f x = (x : ℂ) * f x := by
  rw [posSchwartzCLM_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
    smul_eq_mul]

/-- First-order spatial differentiation `∂ₓ` on `𝓢(ℝ, ℂ)`. -/
def derivSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ

theorem derivSchwartzCLM_def : derivSchwartzCLM = SchwartzMap.derivCLM ℂ ℂ :=
  rfl

@[simp, grind =]
theorem derivSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    derivSchwartzCLM f x = deriv f x :=
  rfl

/-- Harmonic-oscillator annihilation operator `a⁻ = (∂ₓ + x) / √2` on `𝓢(ℝ, ℂ)`. -/
def annihSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (derivSchwartzCLM + posSchwartzCLM)

theorem annihSchwartzCLM_def :
    annihSchwartzCLM = ((Real.sqrt 2 : ℂ)⁻¹) • (derivSchwartzCLM + posSchwartzCLM) :=
  rfl

@[simp, grind =]
theorem annihSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    annihSchwartzCLM f x = ((Real.sqrt 2 : ℂ)⁻¹) * (deriv f x + (x : ℂ) * f x) := by
  simp only [annihSchwartzCLM_def, smul_apply, add_apply, derivSchwartzCLM_apply,
    posSchwartzCLM_apply, smul_eq_mul]

/-- Harmonic-oscillator creation operator `a⁺ = (-∂ₓ + x) / √2` on `𝓢(ℝ, ℂ)`. -/
def creatSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (-derivSchwartzCLM + posSchwartzCLM)

theorem creatSchwartzCLM_def :
    creatSchwartzCLM = ((Real.sqrt 2 : ℂ)⁻¹) • (-derivSchwartzCLM + posSchwartzCLM) :=
  rfl

@[simp, grind =]
theorem creatSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    creatSchwartzCLM f x = ((Real.sqrt 2 : ℂ)⁻¹) * (-deriv f x + (x : ℂ) * f x) := by
  simp only [creatSchwartzCLM_def, smul_apply, add_apply, neg_apply, derivSchwartzCLM_apply,
    posSchwartzCLM_apply, smul_eq_mul]

/-- The number operator `N = a⁺ ∘ a⁻` on `𝓢(ℝ, ℂ)`. -/
def numberSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  creatSchwartzCLM.comp annihSchwartzCLM

theorem numberSchwartzCLM_def : numberSchwartzCLM = creatSchwartzCLM.comp annihSchwartzCLM :=
  rfl

/-- The anti-ordered ladder product `a⁻ ∘ a⁺` on `𝓢(ℝ, ℂ)`. -/
def antiNumberSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  annihSchwartzCLM.comp creatSchwartzCLM

theorem antiNumberSchwartzCLM_def :
    antiNumberSchwartzCLM = annihSchwartzCLM.comp creatSchwartzCLM :=
  rfl

@[simp]
theorem toSmoothMapTopCLM_posSchwartzCLM (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.toSmoothMapTopCLM ℂ (posSchwartzCLM f) =
      posSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) := by
  ext x; simp

@[simp]
theorem toSmoothMapTopCLM_derivSchwartzCLM (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.toSmoothMapTopCLM ℂ (derivSchwartzCLM f) =
      derivSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) := by
  have hline : derivSchwartzCLM f = LineDeriv.lineDerivOp (1 : ℝ) f := by
    ext x
    rw [derivSchwartzCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  rw [hline, SchwartzMap.toSmoothMapTopCLM_lineDerivOp]
  rfl

@[simp]
theorem toSmoothMapTopCLM_annihSchwartzCLM (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.toSmoothMapTopCLM ℂ (annihSchwartzCLM f) =
      annihSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) := by
  rw [annihSchwartzCLM_def, annihSmoothCLM_def]
  simp only [smul_apply, add_apply, map_smul, map_add,
    toSmoothMapTopCLM_derivSchwartzCLM, toSmoothMapTopCLM_posSchwartzCLM]

@[simp]
theorem toSmoothMapTopCLM_creatSchwartzCLM (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.toSmoothMapTopCLM ℂ (creatSchwartzCLM f) =
      creatSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) := by
  rw [creatSchwartzCLM_def, creatSmoothCLM_def]
  simp only [smul_apply, add_apply, neg_apply, map_smul, map_add, map_neg,
    toSmoothMapTopCLM_derivSchwartzCLM, toSmoothMapTopCLM_posSchwartzCLM]

@[simp]
theorem toSmoothMapTopCLM_numberSchwartzCLM (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.toSmoothMapTopCLM ℂ (numberSchwartzCLM f) =
      numberSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) := by
  simp [numberSchwartzCLM_def, numberSmoothCLM_def]

@[simp]
theorem toSmoothMapTopCLM_antiNumberSchwartzCLM (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.toSmoothMapTopCLM ℂ (antiNumberSchwartzCLM f) =
      antiNumberSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) := by
  simp [antiNumberSchwartzCLM_def, antiNumberSmoothCLM_def]

/-- Canonical commutation relation `[a⁻, a⁺] = 1` on `𝓢(ℝ, ℂ)`. -/
@[simp]
theorem annihSchwartzCLM_comp_creatSchwartzCLM_sub :
    annihSchwartzCLM.comp creatSchwartzCLM - creatSchwartzCLM.comp annihSchwartzCLM =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext1 f
  refine SchwartzMap.toSmoothMapTopCLM_injective ℂ ?_
  have h := congrArg (fun L : SmoothMap ⊤ ℂ →L[ℂ] SmoothMap ⊤ ℂ ↦
    L (SchwartzMap.toSmoothMapTopCLM ℂ f)) (annihSmoothCLM_comp_creatSmoothCLM_sub ⊤)
  simpa only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
    toSmoothMapTopCLM_annihSchwartzCLM, toSmoothMapTopCLM_creatSchwartzCLM] using h

/-- Identity `a⁻ ∘ a⁺ = a⁺ ∘ a⁻ + 1` on `𝓢(ℝ, ℂ)`. -/
theorem antiNumberSchwartzCLM_eq_numberSchwartzCLM_add_one :
    antiNumberSchwartzCLM = numberSchwartzCLM + ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [antiNumberSchwartzCLM_def, numberSchwartzCLM_def]
  exact sub_eq_iff_eq_add'.mp annihSchwartzCLM_comp_creatSchwartzCLM_sub

@[simp]
theorem numberSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    numberSchwartzCLM f x = (-deriv (deriv f) x + ((x : ℂ) ^ 2 - 1) * f x) / 2 := by
  have h := congrArg (fun u : SmoothMap ⊤ ℂ ↦ u ⟨x, Set.mem_univ x⟩)
    (toSmoothMapTopCLM_numberSchwartzCLM f)
  rw [SchwartzMap.toSmoothMapTopCLM_apply, numberSmoothCLM_apply] at h
  have hd : derivSmoothCLM ⊤ (derivSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f))
      ⟨x, Set.mem_univ x⟩ = deriv (deriv f) x := by
    rw [← toSmoothMapTopCLM_derivSchwartzCLM, ← toSmoothMapTopCLM_derivSchwartzCLM,
      SchwartzMap.toSmoothMapTopCLM_apply, derivSchwartzCLM_apply]
    rfl
  rwa [hd, SchwartzMap.toSmoothMapTopCLM_apply] at h

@[simp]
theorem antiNumberSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    antiNumberSchwartzCLM f x = (-deriv (deriv f) x + ((x : ℂ) ^ 2 + 1) * f x) / 2 := by
  rw [antiNumberSchwartzCLM_eq_numberSchwartzCLM_add_one, add_apply,
    ContinuousLinearMap.id_apply, add_apply, numberSchwartzCLM_apply]
  ring

private def conjSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

private lemma conjSchwartz_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : conjSchwartz f x = conj (f x) :=
  rfl

private lemma deriv_conjSchwartz (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (conjSchwartz f) x = conj (deriv f x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (deriv f x) x := f.hasDerivAt x
  have h2 : HasFDerivAt (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  change deriv (fun t : ℝ ↦ Complex.conjCLE (f t)) x = _
  have hcomp : HasDerivAt (fun t : ℝ ↦ Complex.conjCLE (f t)) (Complex.conjCLE (deriv f x)) x :=
    h2.comp_hasDerivAt x h1
  simpa using hcomp.deriv

private lemma inner_toLp_eq_integral (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f) (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) =
      ∫ x : ℝ, conj (f x) * g x := by
  rw [MeasureTheory.L2.inner_def, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm]

/-- `L²(ℝ)` integration by parts for `derivSchwartzCLM`: `∂ₓ⁺ = -∂ₓ` on `𝓢(ℝ, ℂ)`. -/
theorem inner_toLp_derivSchwartzCLM (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f)
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume (derivSchwartzCLM g)) =
      -inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (derivSchwartzCLM f))
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) := by
  rw [inner_toLp_eq_integral, inner_toLp_eq_integral]
  have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (conjSchwartz f) g
  simp_rw [conjSchwartz_apply, deriv_conjSchwartz] at h
  exact h

/-- `L²(ℝ)` symmetry of the position operator `posSchwartzCLM` on `𝓢(ℝ, ℂ)`. -/
theorem inner_toLp_posSchwartzCLM (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f)
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume (posSchwartzCLM g)) =
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (posSchwartzCLM f))
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) := by
  rw [inner_toLp_eq_integral, inner_toLp_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [posSchwartzCLM_apply, map_mul, Complex.conj_ofReal]
  ring

/-- True `L²(ℝ)` formal adjointness: `⟨f, a⁻ g⟩ = ⟨a⁺ f, g⟩` on `𝓢(ℝ, ℂ)`. -/
theorem inner_toLp_annihSchwartzCLM (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f)
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume (annihSchwartzCLM g)) =
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (creatSchwartzCLM f))
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) := by
  rw [annihSchwartzCLM_def, creatSchwartzCLM_def]
  have hc : conj ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  simp only [smul_apply, add_apply, neg_apply, map_smul, map_add, map_neg, inner_smul_right,
    inner_add_right, inner_smul_left, inner_add_left, inner_neg_left, inner_toLp_derivSchwartzCLM,
    inner_toLp_posSchwartzCLM, hc]

/-- True `L²(ℝ)` formal adjointness: `⟨f, a⁺ g⟩ = ⟨a⁻ f, g⟩` on `𝓢(ℝ, ℂ)`. -/
theorem inner_toLp_creatSchwartzCLM (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f)
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume (creatSchwartzCLM g)) =
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (annihSchwartzCLM f))
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) := by
  have h := (congrArg conj (inner_toLp_annihSchwartzCLM g f)).symm
  simpa only [inner_conj_symm] using h

/-- `L²(ℝ)` symmetry of the number operator `N` on `𝓢(ℝ, ℂ)`. -/
theorem inner_toLp_numberSchwartzCLM (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f)
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume (numberSchwartzCLM g)) =
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (numberSchwartzCLM f))
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) := by
  simp only [numberSchwartzCLM_def, ContinuousLinearMap.comp_apply]
  rw [inner_toLp_creatSchwartzCLM, inner_toLp_annihSchwartzCLM]

/-- `L²(ℝ)` symmetry of `a⁻ ∘ a⁺` on `𝓢(ℝ, ℂ)`. -/
theorem inner_toLp_antiNumberSchwartzCLM (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume f)
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume (antiNumberSchwartzCLM g)) =
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (antiNumberSchwartzCLM f))
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) := by
  simp only [antiNumberSchwartzCLM_def, ContinuousLinearMap.comp_apply]
  rw [inner_toLp_annihSchwartzCLM, inner_toLp_creatSchwartzCLM]

end SchwartzOperators

end Papers.arxiv_2504_19943

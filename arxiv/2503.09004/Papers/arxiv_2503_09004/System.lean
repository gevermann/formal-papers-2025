module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Cubic Reversible Isochrone Systems (1.5)–(1.6), First Integral, and Integrating Factor

This module formalizes Section 1 of Jihua Yang and Qipeng Zhang (`arXiv:2503.09004`), setting up:

1. **Perturbed cubic reversible isochronous systems (1.5) and (1.6)** and the exact coordinate
   equivalence `x₁ = 2 x - 1` (`x = (x₁ + 1) / 2`) with unscaled `y` and `t`.
2. **First integral `H` and integrating factor `μ`** on `{x < 0}`, proving `∂_x H = μ Q₀`,
   `∂_y H = -μ P₀`, divergence-free integrating property `∂_x (μ P₀) + ∂_y (μ Q₀) = 0`, and
   the derivative of `H` along perturbed and unperturbed trajectories.

## Main declarations

* `fPoly`, `sys15Field`, `sys16Unperturbed`, `sys16Field`, `sys15_equiv_sys16`
* `firstIntegralH`, `integratingFactor`, `firstIntegralH_pos_of_ne_center`,
  `firstIntegralH_nonneg`, `hasDerivAt_firstIntegralH_fst`, `hasDerivAt_firstIntegralH_snd`,
  `div_integratingFactor_sys16_eq_zero`, `firstIntegralH_deriv_along_sys16`,
  `firstIntegralH_deriv_along_unperturbed`

## Source correspondence

* `main.tex`: Equations `(1.5)`–`(1.7)`.

## Formalization Notes

None for the definitions and identities in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09004

/-! ### 1. Systems (1.5) and (1.6) and Coordinate Equivalence -/

section Systems

/-- Perturbation polynomial `∑_{i=0}^n a_i x^i`. -/
def fPoly (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i * x ^ i

lemma fPoly_def (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    fPoly a n x = ∑ i ∈ Finset.range (n + 1), a i * x ^ i := by
  rw [fPoly]

/-- Vector field of the perturbed cubic reversible system `(1.5)`. -/
def sys15Field (f₁ : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.2 * (1 - p.1) * (1 - 2 * p.1),
    p.1 - 2 * p.1 ^ 2 + p.2 ^ 2 + 2 * p.1 ^ 3 + ε * f₁ p.1 * p.2)

lemma sys15Field_def (f₁ : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    sys15Field f₁ ε p =
      (-p.2 * (1 - p.1) * (1 - 2 * p.1),
        p.1 - 2 * p.1 ^ 2 + p.2 ^ 2 + 2 * p.1 ^ 3 + ε * f₁ p.1 * p.2) := by
  rw [sys15Field]

/-- Unperturbed vector field of system `(1.6)`. -/
def sys16Unperturbed (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2 - p.1 ^ 2 * p.2, p.2 ^ 2 + (p.1 ^ 3 + p.1 ^ 2 + p.1 + 1) / 4)

lemma sys16Unperturbed_def (p : ℝ × ℝ) :
    sys16Unperturbed p =
      (p.1 * p.2 - p.1 ^ 2 * p.2, p.2 ^ 2 + (p.1 ^ 3 + p.1 ^ 2 + p.1 + 1) / 4) := by
  rw [sys16Unperturbed]

/-- Vector field of the perturbed cubic reversible system `(1.6)`. -/
def sys16Field (f : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((sys16Unperturbed p).1, (sys16Unperturbed p).2 + ε * f p.1 * p.2)

@[simp]
lemma sys16Field_apply (f : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    sys16Field f ε p =
      (p.1 * p.2 - p.1 ^ 2 * p.2,
        p.2 ^ 2 + (p.1 ^ 3 + p.1 ^ 2 + p.1 + 1) / 4 + ε * f p.1 * p.2) := by
  rw [sys16Field, sys16Unperturbed_def]

/-- Exact coordinate transformation `x₁ = 2 x - 1` (`x = (x₁ + 1) / 2`) sending `(1.5)` to `(1.6)`
with unscaled `y` and `t`, where `f(x₁) = f₁((x₁ + 1) / 2)`. -/
theorem sys15_equiv_sys16 {f₁ : ℝ → ℝ} {ε : ℝ} {x y : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ (x s, y s)) (sys15Field f₁ ε (x t, y t)) t ↔
      HasDerivAt (fun s ↦ (2 * x s - 1, y s))
        (sys16Field (fun x₁ ↦ f₁ ((x₁ + 1) / 2)) ε (2 * x t - 1, y t)) t := by
  constructor
  · intro h
    have hx0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have hx := (hx0.const_mul 2).sub_const 1
    have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have hx' : 2 * (sys15Field f₁ ε (x t, y t)).1 =
        (sys16Field (fun x₁ ↦ f₁ ((x₁ + 1) / 2)) ε (2 * x t - 1, y t)).1 := by
      simp only [sys15Field_def, sys16Field_apply]; ring
    have hy' : (sys15Field f₁ ε (x t, y t)).2 =
        (sys16Field (fun x₁ ↦ f₁ ((x₁ + 1) / 2)) ε (2 * x t - 1, y t)).2 := by
      simp only [sys15Field_def, sys16Field_apply]
      have harg : (2 * x t - 1 + 1) / 2 = x t := by ring
      rw [harg]; ring
    exact (hx.congr_deriv hx').prodMk (hy.congr_deriv hy')
  · intro h
    have hx0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have hx1 : HasDerivAt (fun s ↦ (2 * x s - 1 + 1) / 2)
        ((sys16Field (fun x₁ ↦ f₁ ((x₁ + 1) / 2)) ε (2 * x t - 1, y t)).1 / 2) t :=
      (hx0.add_const 1).div_const 2
    have hx : HasDerivAt x
        ((sys16Field (fun x₁ ↦ f₁ ((x₁ + 1) / 2)) ε (2 * x t - 1, y t)).1 / 2) t :=
      hx1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by ring)
    have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have hx' : (sys16Field (fun x₁ ↦ f₁ ((x₁ + 1) / 2)) ε (2 * x t - 1, y t)).1 / 2 =
        (sys15Field f₁ ε (x t, y t)).1 := by
      simp only [sys15Field_def, sys16Field_apply]; ring
    have hy' : (sys16Field (fun x₁ ↦ f₁ ((x₁ + 1) / 2)) ε (2 * x t - 1, y t)).2 =
        (sys15Field f₁ ε (x t, y t)).2 := by
      simp only [sys15Field_def, sys16Field_apply]
      have harg : (2 * x t - 1 + 1) / 2 = x t := by ring
      rw [harg]; ring
    exact (hx.congr_deriv hx').prodMk (hy.congr_deriv hy')

end Systems

/-! ### 2. First Integral `H`, Integrating Factor `μ`, and Orbital Derivatives -/

section FirstIntegral

/-- First integral `H(x, y) = (1/16) x⁻² (x - 1)² ((x + 1)² + 4 y²)` of unperturbed `(1.6)`. -/
def firstIntegralH (x y : ℝ) : ℝ :=
  (1 / 16 : ℝ) * x ^ (-2 : ℤ) * (x - 1) ^ 2 * ((x + 1) ^ 2 + 4 * y ^ 2)

lemma firstIntegralH_def (x y : ℝ) :
    firstIntegralH x y =
      (1 / 16 : ℝ) * x ^ (-2 : ℤ) * (x - 1) ^ 2 * ((x + 1) ^ 2 + 4 * y ^ 2) := by
  rw [firstIntegralH]

/-- Integrating factor `μ(x) = (1/2) (x - 1) x⁻³` of unperturbed `(1.6)`. -/
def integratingFactor (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x - 1) * x ^ (-3 : ℤ)

lemma integratingFactor_def (x : ℝ) :
    integratingFactor x = (1 / 2 : ℝ) * (x - 1) * x ^ (-3 : ℤ) := by
  rw [integratingFactor]

@[simp]
lemma firstIntegralH_center : firstIntegralH (-1) 0 = 0 := by
  simp [firstIntegralH_def]

lemma firstIntegralH_eq_div {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    firstIntegralH x y = (x - 1) ^ 2 * ((x + 1) ^ 2 + 4 * y ^ 2) / (16 * x ^ 2) := by
  rw [firstIntegralH_def, zpow_neg, zpow_two]
  field_simp [hx]

/-- Positivity of `H` away from the center `(-1, 0)` on the left half-plane `{x < 0}`. -/
lemma firstIntegralH_pos_of_ne_center {x y : ℝ} (hx : x < 0) (hxy : (x, y) ≠ (-1, 0)) :
    0 < firstIntegralH x y := by
  rw [firstIntegralH_eq_div hx.ne]
  have hx1 : (x - 1) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
  have hsum : 0 < (x + 1) ^ 2 + 4 * y ^ 2 := by
    by_contra hle
    have hle' : (x + 1) ^ 2 + 4 * y ^ 2 ≤ 0 := not_lt.mp hle
    have hx_eq : x = -1 := by
      have : (x + 1) ^ 2 ≤ 0 := by linarith [sq_nonneg y]
      linarith [sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))]
    have hy_eq : y = 0 := by
      have : 4 * y ^ 2 ≤ 0 := by linarith [sq_nonneg (x + 1)]
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact hxy (Prod.ext hx_eq hy_eq)
  have hx2 : 0 < 16 * x ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx.ne)
  exact div_pos (mul_pos hx1 hsum) hx2

/-- Nonnegativity of `H` everywhere on `ℝ²`. -/
lemma firstIntegralH_nonneg (x y : ℝ) : 0 ≤ firstIntegralH x y := by
  rw [firstIntegralH_def, zpow_neg, zpow_two]
  have h1 : 0 ≤ (x * x)⁻¹ := inv_nonneg.mpr (mul_self_nonneg x)
  have h2 : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (x + 1) ^ 2 + 4 * y ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) h3

/-- Partial derivative `∂_x H = μ Q₀` for `x ≠ 0`. -/
lemma hasDerivAt_firstIntegralH_fst {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (fun t ↦ firstIntegralH t y)
      (integratingFactor x * (sys16Unperturbed (x, y)).2) x := by
  have heq : (fun t ↦ firstIntegralH t y) = fun t : ℝ ↦
      ((1 / 16 : ℝ) * t ^ (-2 : ℤ) * (t - 1) ^ 2) * ((t + 1) ^ 2 + 4 * y ^ 2) := by
    ext t; exact firstIntegralH_def t y
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 16 : ℝ) * t ^ (-2 : ℤ))
      ((1 / 16 : ℝ) * ((-2 : ℤ) * x ^ (-2 - 1 : ℤ))) x :=
    ((hasDerivAt_zpow (-2) x (Or.inl hx)).const_mul (1 / 16 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x :=
    ((hasDerivAt_id' x).sub_const 1).pow 2
  have h3 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 + 4 * y ^ 2) (2 * (x + 1) ^ 1 * 1) x :=
    (((hasDerivAt_id' x).add_const 1).pow 2).add_const (4 * y ^ 2)
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Pi.mul_apply, integratingFactor_def, sys16Unperturbed_def]
  have hz3 : x ^ (-2 - 1 : ℤ) = (x ^ 3)⁻¹ := by
    rw [show (-2 - 1 : ℤ) = -3 by norm_num, zpow_neg,
      show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  have hz2 : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, sq]
  have hz3' : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  rw [hz3, hz2, hz3']
  field_simp [hx]
  ring

/-- Partial derivative `∂_y H = -μ P₀` for `x ≠ 0`. -/
lemma hasDerivAt_firstIntegralH_snd {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (fun s ↦ firstIntegralH x s)
      (-integratingFactor x * (sys16Unperturbed (x, y)).1) y := by
  have heq : (fun s ↦ firstIntegralH x s) = fun s : ℝ ↦
      ((1 / 16 : ℝ) * x ^ (-2 : ℤ) * (x - 1) ^ 2) * ((x + 1) ^ 2 + 4 * s ^ 2) := by
    ext s; exact firstIntegralH_def x s
  rw [heq]
  have ha : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2) (4 * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_mul 4
  have hs : HasDerivAt (fun s : ℝ ↦ (x + 1) ^ 2 + 4 * s ^ 2) (4 * (2 * y)) y :=
    ((hasDerivAt_const y _).add ha).congr_deriv (by ring)
  refine (hs.const_mul _).congr_deriv ?_
  simp only [integratingFactor_def, sys16Unperturbed_def]
  rw [zpow_neg, zpow_neg, zpow_two, sq,
    show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  field_simp [hx]
  ring

/-- Divergence-free integrating-factor identity `∂_x (μ P₀) + ∂_y (μ Q₀) = 0` for `x ≠ 0`. -/
theorem div_integratingFactor_sys16_eq_zero {x y : ℝ} (hx : x ≠ 0) :
    deriv (fun t ↦ integratingFactor t * (sys16Unperturbed (t, y)).1) x +
      deriv (fun s ↦ integratingFactor x * (sys16Unperturbed (x, s)).2) y = 0 := by
  have hμ : HasDerivAt integratingFactor
      ((1 / 2 : ℝ) * x ^ (-3 : ℤ) + (1 / 2 : ℝ) * (x - 1) * (-3 : ℤ) * x ^ (-4 : ℤ)) x := by
    have hfn : integratingFactor = fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) * t ^ (-3 : ℤ) := by
      ext t; exact integratingFactor_def t
    rw [hfn]
    have ha : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1)) ((1 / 2 : ℝ) * 1) x :=
      ((hasDerivAt_id' x).sub_const 1).const_mul _
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ (-3 : ℤ)) ((-3 : ℤ) * x ^ (-3 - 1 : ℤ)) x :=
      hasDerivAt_zpow (-3) x (Or.inl hx)
    refine (ha.mul hb).congr_deriv ?_
    rw [show (-3 - 1 : ℤ) = -4 by norm_num]; ring
  have hP : HasDerivAt (fun t : ℝ ↦ (sys16Unperturbed (t, y)).1) (y - 2 * x * y) x := by
    have hfn : (fun t : ℝ ↦ (sys16Unperturbed (t, y)).1) = fun t ↦ t * y - t ^ 2 * y := by
      ext t; simp [sys16Unperturbed_def]
    rw [hfn]
    have ha : HasDerivAt (fun t : ℝ ↦ t * y) y x := by simpa using (hasDerivAt_id' x).mul_const y
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 * y) (2 * x * y) x := by
      simpa using (hasDerivAt_pow 2 x).mul_const y
    exact ha.sub hb
  have hx' := hμ.mul hP
  have hx_eq : (integratingFactor * fun t ↦ (sys16Unperturbed (t, y)).1) =
      fun t ↦ integratingFactor t * (sys16Unperturbed (t, y)).1 := rfl
  have hy' : HasDerivAt (fun s ↦ integratingFactor x * (sys16Unperturbed (x, s)).2)
      (integratingFactor x * (2 * y)) y := by
    have hfn : (fun s : ℝ ↦ integratingFactor x * (sys16Unperturbed (x, s)).2) =
        fun s ↦ integratingFactor x * (s ^ 2 + (x ^ 3 + x ^ 2 + x + 1) / 4) := by
      ext s; simp [sys16Unperturbed_def]
    rw [hfn]
    have hQ : HasDerivAt (fun s : ℝ ↦ s ^ 2 + (x ^ 3 + x ^ 2 + x + 1) / 4) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const ((x ^ 3 + x ^ 2 + x + 1) / 4)
    exact hQ.const_mul _
  rw [hx_eq] at hx'
  rw [hx'.deriv, hy'.deriv]
  simp only [integratingFactor_def, sys16Unperturbed_def]
  rw [zpow_neg, zpow_neg,
    show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast,
    show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
  field_simp [hx]
  ring

/-- Orbital derivative of `H` along any trajectory solving system `(1.6)_ε` on `{x ≠ 0}`:
`d/dt H(x(t), y(t)) = (1/2) ε (x - 1)² x⁻² f(x) y² = -ε μ(x) P₀(x, y) f(x) y`. -/
theorem firstIntegralH_deriv_along_sys16 {f : ℝ → ℝ} {ε : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hx_ne : (γ t).1 ≠ 0)
    (hγ : HasDerivAt γ (sys16Field f ε (γ t)) t) :
    HasDerivAt (fun s ↦ firstIntegralH (γ s).1 (γ s).2)
      ((1 / 2 : ℝ) * ε * ((γ t).1 - 1) ^ 2 * (γ t).1 ^ (-2 : ℤ) * f (γ t).1 * (γ t).2 ^ 2) t := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have heq : (fun s ↦ firstIntegralH (γ s).1 (γ s).2) = fun s ↦
      ((1 / 16 : ℝ) * (γ s).1 ^ (-2 : ℤ) * ((γ s).1 - 1) ^ 2) *
        (((γ s).1 + 1) ^ 2 + 4 * (γ s).2 ^ 2) := by
    ext s; exact firstIntegralH_def (γ s).1 (γ s).2
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ (1 / 16 : ℝ) * (γ s).1 ^ (-2 : ℤ))
      ((1 / 16 : ℝ) * ((-2 : ℤ) * (γ t).1 ^ (-2 - 1 : ℤ) * (sys16Field f ε (γ t)).1)) t :=
    ((hasDerivAt_zpow (-2) (γ t).1 (Or.inl hx_ne)).comp t hx).const_mul (1 / 16 : ℝ)
  have h2 : HasDerivAt (fun s ↦ ((γ s).1 - 1) ^ 2)
      (2 * ((γ t).1 - 1) ^ 1 * (sys16Field f ε (γ t)).1) t :=
    (hx.sub_const 1).pow 2
  have h3a : HasDerivAt (fun s ↦ ((γ s).1 + 1) ^ 2)
      (2 * ((γ t).1 + 1) ^ 1 * (sys16Field f ε (γ t)).1) t :=
    (hx.add_const 1).pow 2
  have h3b : HasDerivAt (fun s ↦ 4 * (γ s).2 ^ 2)
      (4 * (2 * (γ t).2 ^ 1 * (sys16Field f ε (γ t)).2)) t :=
    (hy.pow 2).const_mul 4
  have hprod := (h1.mul h2).mul (h3a.add h3b)
  have hfun : ((fun s ↦ 1 / 16 * (γ s).1 ^ (-2 : ℤ)) * fun s ↦ ((γ s).1 - 1) ^ 2) *
      ((fun s ↦ ((γ s).1 + 1) ^ 2) + fun s ↦ 4 * (γ s).2 ^ 2) =
      fun s ↦ (1 / 16 * (γ s).1 ^ (-2 : ℤ) * ((γ s).1 - 1) ^ 2) *
        (((γ s).1 + 1) ^ 2 + 4 * (γ s).2 ^ 2) := rfl
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, sys16Field_apply]
  have hz3 : (γ t).1 ^ (-2 - 1 : ℤ) = ((γ t).1 ^ 3)⁻¹ := by
    rw [show (-2 - 1 : ℤ) = -3 by norm_num, zpow_neg,
      show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
  have hz2 : (γ t).1 ^ (-2 : ℤ) = ((γ t).1 ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, sq]
  rw [hz3, hz2]
  field_simp [hx_ne]
  ring

/-- Along unperturbed `(1.6)` (`ε = 0`), `H` is constant along trajectories in `{x ≠ 0}`. -/
theorem firstIntegralH_deriv_along_unperturbed {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hx_ne : (γ t).1 ≠ 0)
    (hγ : HasDerivAt γ (sys16Unperturbed (γ t)) t) :
    HasDerivAt (fun s ↦ firstIntegralH (γ s).1 (γ s).2) 0 t := by
  have hγ' : HasDerivAt γ (sys16Field (fun _ ↦ 0) 0 (γ t)) t := by
    simpa [sys16Field_apply, sys16Unperturbed_def] using hγ
  simpa using firstIntegralH_deriv_along_sys16 hx_ne hγ'

end FirstIntegral

end Papers.arxiv_2503_09004

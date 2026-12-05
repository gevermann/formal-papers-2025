module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.KdVClassicalLax

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weak KdV Lax Pair, Distributional Reproduction, and Eigenspace Galilean Boost

This module formalizes the weak KdV Lax pair results from Section 4 of Adriazola, Zhu,
Kevrekidis, and Aceves (*Computer Assisted Discovery of Integrability via SILO: Sparse
Identification of Lax Operators*, `arXiv:2503.00645v1`), proved under standard Lean axioms.

## Main declarations

- `kdvWeakL`, `kdvWeakP`, `kdvWeak_commutator`: the operators `L = α u + β ∂_x^2` and
  `P = δ u_x + ε u ∂_x` and their pointwise commutator identity.
- `kdvWeak_integral_identity`, `kdvWeak_reproduces_pde`: distributional pairing on Schwartz space
  `𝓢(ℝ, ℝ)` and integration by parts reproducing `α u_t + β (δ - ε) u_{xxx} + α ε u u_x = 0`
  both almost everywhere and pointwise for `u(t, ·) ∈ H^4(ℝ)`.
- `kdvWeak_strong_on_eigenspace`, `kdvWeak_strong_on_eigenspace_galilean`: the strong-on-eigenspace
  identity when `2 δ + ε = 0` and `L φ = λ φ`, together with the Galilean boost
  `U(s, z) = u(s, z - (2 λ ε / α) s)` eliminating `-2 ε λ u_x`.
- `kdvWeak_strong_on_eigenspace_galilean_constField`: non-vacuity check on a nonzero constant
  field `u = 1` with exponential eigenfunction `φ = exp`.
- `kdvWeak_commutator_add_const`: invariance of `[L, P]` under adding `c • id` to `P`.
- `kdvWeak_reproduces_pde_cauchyProfile`: positive non-vacuity witness on `TauCeti.cauchyProfile`.

## Source correspondence

- `main.tex:580-605` (`thm:weakthm`, `eq:weak_kdv`, `eq:weak_lax_pair_proof`): weak KdV Lax pair
  and Schwartz-space integration by parts (noting the `δ - ε` vs `ε - δ` sign in `eq:weak_kdv`).
- `main.tex:608-612`: strong-on-eigenspace reduction when `2 δ + ε = 0` and `L φ = λ φ`, plus
  Galilean frame shift eliminating `-2 ε λ u_x`.
- `main.tex:618`: invariance of `[L, P]` under shifting `P` by a scalar multiple of the identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_00645

open MeasureTheory SchwartzMap

/-- The second-order operator `L w = α u w + β w_{xx}` of the weak KdV Lax pair. -/
def kdvWeakL (α β : ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  α * u x * w x + β * iteratedDeriv 2 w x

/-- Function-extensionality formula for `kdvWeakL`. -/
theorem kdvWeakL_def (α β : ℝ) (u w : ℝ → ℝ) :
    kdvWeakL α β u w = fun x ↦ α * u x * w x + β * iteratedDeriv 2 w x := by
  rfl

/-- Pointwise evaluation formula for `kdvWeakL`. -/
@[simp]
theorem kdvWeakL_apply (α β : ℝ) (u w : ℝ → ℝ) (x : ℝ) :
    kdvWeakL α β u w x = α * u x * w x + β * iteratedDeriv 2 w x := by
  rfl

/-- The first-order partner operator `P w = δ u_x w + ε u w_x` of the weak KdV Lax pair. -/
def kdvWeakP (δ ε : ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  δ * deriv u x * w x + ε * u x * deriv w x

/-- Function-extensionality formula for `kdvWeakP`. -/
theorem kdvWeakP_def (δ ε : ℝ) (u w : ℝ → ℝ) :
    kdvWeakP δ ε u w = fun x ↦ δ * deriv u x * w x + ε * u x * deriv w x := by
  rfl

/-- Pointwise evaluation formula for `kdvWeakP`. -/
@[simp]
theorem kdvWeakP_apply (δ ε : ℝ) (u w : ℝ → ℝ) (x : ℝ) :
    kdvWeakP δ ε u w x = δ * deriv u x * w x + ε * u x * deriv w x := by
  rfl

private lemma deriv_kdvWeakL {u w : ℝ → ℝ} (α β : ℝ)
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 3 w) (x : ℝ) :
    deriv (kdvWeakL α β u w) x =
      α * deriv u x * w x + α * u x * deriv w x + β * iteratedDeriv 3 w x := by
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 3) x
  have hw2 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 2 < 3) x
  have hd : deriv (fun y ↦ α * u y * w y + β * iteratedDeriv 2 w y) x =
      (α * deriv u x * w x + α * u x * deriv w x) + β * iteratedDeriv (2 + 1) w x :=
    (((hu0.const_mul α).mul hw0).add (hw2.const_mul β)).deriv
  calc
    deriv (kdvWeakL α β u w) x =
        deriv (fun y ↦ α * u y * w y + β * iteratedDeriv 2 w y) x := rfl
    _ = _ := hd

private lemma deriv_kdvWeakP {u w : ℝ → ℝ} (δ ε : ℝ)
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 3 w) :
    deriv (kdvWeakP δ ε u w) = fun x ↦
      δ * iteratedDeriv 2 u x * w x + (δ + ε) * deriv u x * deriv w x +
        ε * u x * iteratedDeriv 2 w x := by
  ext x
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu1 := hasDerivAt_deriv_of_contDiff_two hu (by decide : 1 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 3) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 3) x
  have hd : deriv (fun y ↦ δ * deriv u y * w y + ε * u y * deriv w y) x =
      (δ * iteratedDeriv 2 u x * w x + δ * deriv u x * deriv w x) +
        (ε * deriv u x * deriv w x + ε * u x * iteratedDeriv 2 w x) :=
    (((hu1.const_mul δ).mul hw0).add ((hu0.const_mul ε).mul hw1)).deriv
  calc
    deriv (kdvWeakP δ ε u w) x =
        deriv (fun y ↦ δ * deriv u y * w y + ε * u y * deriv w y) x := rfl
    _ = _ := hd
    _ = δ * iteratedDeriv 2 u x * w x + (δ + ε) * deriv u x * deriv w x +
          ε * u x * iteratedDeriv 2 w x := by ring

private lemma iteratedDeriv_two_kdvWeakP {u w : ℝ → ℝ} (δ ε : ℝ)
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 3 w) (x : ℝ) :
    iteratedDeriv 2 (kdvWeakP δ ε u w) x =
      δ * iteratedDeriv 3 u x * w x + (2 * δ + ε) * iteratedDeriv 2 u x * deriv w x +
        (δ + 2 * ε) * deriv u x * iteratedDeriv 2 w x + ε * u x * iteratedDeriv 3 w x := by
  rw [iteratedDeriv_two_eq, deriv_kdvWeakP δ ε hu hw]
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu1 := hasDerivAt_deriv_of_contDiff_two hu (by decide : 1 < 3) x
  have hu2 := hasDerivAt_iteratedDeriv_of_lt hu (by decide : 2 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 3) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 3) x
  have hw2 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 2 < 3) x
  have hd : deriv (fun y ↦ δ * iteratedDeriv 2 u y * w y +
      (δ + ε) * deriv u y * deriv w y + ε * u y * iteratedDeriv 2 w y) x =
      ((δ * iteratedDeriv (2 + 1) u x * w x + δ * iteratedDeriv 2 u x * deriv w x) +
        ((δ + ε) * iteratedDeriv 2 u x * deriv w x + (δ + ε) * deriv u x * iteratedDeriv 2 w x)) +
        (ε * deriv u x * iteratedDeriv 2 w x + ε * u x * iteratedDeriv (2 + 1) w x) :=
    ((((hu2.const_mul δ).mul hw0).add ((hu1.const_mul (δ + ε)).mul hw1)).add
      ((hu0.const_mul ε).mul hw2)).deriv
  rw [hd]
  ring

/-- Pointwise commutator identity for the weak KdV Lax pair:
`[L, P] w = (β δ u_{xxx} - α ε u u_x) w + β (2 δ + ε) u_{xx} w_x + 2 β ε u_x w_{xx}`. -/
theorem kdvWeak_commutator (α β δ ε : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 3 w) (x : ℝ) :
    kdvWeakL α β u (kdvWeakP δ ε u w) x - kdvWeakP δ ε u (kdvWeakL α β u w) x =
      (β * δ * iteratedDeriv 3 u x - α * ε * u x * deriv u x) * w x +
        β * (2 * δ + ε) * iteratedDeriv 2 u x * deriv w x +
        2 * β * ε * deriv u x * iteratedDeriv 2 w x := by
  simp only [kdvWeakL_apply, kdvWeakP_apply]
  rw [iteratedDeriv_two_kdvWeakP δ ε hu hw x, deriv_kdvWeakL α β hu hw x]
  ring

/-- Distributional pairing identity for the weak KdV Lax pair:
for `u_slice ∈ H^4(ℝ)` and `φ ∈ 𝓢(ℝ, ℝ)`,
`∫ (α u_t φ - [L, P] φ)` equals
`∫ (α u_t - β δ u_{xxx} + α ε u u_x) φ - β (2 δ + ε) ∫ u_{xx} φ_x - 2 β ε ∫ u_x φ_{xx}`. -/
theorem kdvWeak_integral_identity (α β δ ε : ℝ) {u_slice u_t : ℝ → ℝ}
    (hu : TauCeti.MemSobolevOneDim 4 u_slice) (hu_t : MemLp u_t 2 volume) (φ : 𝓢(ℝ, ℝ)) :
    (∫ x, (α * u_t x * φ x -
        (kdvWeakL α β u_slice (kdvWeakP δ ε u_slice φ) x -
          kdvWeakP δ ε u_slice (kdvWeakL α β u_slice φ) x))) =
      (∫ x, (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
        α * ε * u_slice x * deriv u_slice x) * φ x) -
      β * (2 * δ + ε) * (∫ x, iteratedDeriv 2 u_slice x * deriv φ x) -
      2 * β * ε * (∫ x, deriv u_slice x * iteratedDeriv 2 φ x) := by
  have hu_cd3 : ContDiff ℝ 3 u_slice := hu.contDiff.of_le (by decide)
  have hφ_cd3 : ContDiff ℝ 3 (φ : ℝ → ℝ) := φ.smooth 3
  have hφ_lp : MemLp (φ : ℝ → ℝ) 2 volume := φ.memLp 2 volume
  have hdφ_lp : MemLp (deriv (φ : ℝ → ℝ)) 2 volume := by
    have hfun : deriv (φ : ℝ → ℝ) = ⇑(SchwartzMap.derivCLM ℝ ℝ φ) :=
      funext fun x ↦ by simp only [SchwartzMap.derivCLM_apply]
    rw [hfun]
    exact (SchwartzMap.derivCLM ℝ ℝ φ).memLp 2 volume
  have hd2φ_lp : MemLp (iteratedDeriv 2 (φ : ℝ → ℝ)) 2 volume := by
    have hfun : iteratedDeriv 2 (φ : ℝ → ℝ) =
        ⇑((SchwartzMap.derivCLM ℝ ℝ) (SchwartzMap.derivCLM ℝ ℝ φ)) := by
      ext x
      rw [iteratedDeriv_two_eq, SchwartzMap.derivCLM_apply]
      exact congrArg (fun f : ℝ → ℝ ↦ deriv f x)
        (funext fun y ↦ (SchwartzMap.derivCLM_apply ℝ φ y).symm)
    rw [hfun]
    exact ((SchwartzMap.derivCLM ℝ ℝ) (SchwartzMap.derivCLM ℝ ℝ φ)).memLp 2 volume
  have hu_bdd : BddAbove (Set.range fun x : ℝ ↦ |u_slice x|) :=
    hu.bddAbove_range_abs (by decide : 1 ≤ 4)
  have hu_du_lp : MemLp (fun x ↦ u_slice x * deriv u_slice x) 2 volume :=
    TauCeti.memLp_two_mul_of_bdd_memLp_two
      hu.continuous.aestronglyMeasurable hu_bdd (hu.memLp_deriv (by decide : 1 ≤ 4))
  have hint_main : Integrable (fun x ↦
      (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
        α * ε * u_slice x * deriv u_slice x) * φ x) volume := by
    have h1 := (hu_t.const_mul α).integrable_mul hφ_lp
    have h2 :=
      ((hu.memLp_iteratedDeriv (by decide : 3 ≤ 4)).const_mul (β * δ)).integrable_mul hφ_lp
    have h3 := (hu_du_lp.const_mul (α * ε)).integrable_mul hφ_lp
    have heq : (fun x ↦
        (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
          α * ε * u_slice x * deriv u_slice x) * φ x) =
        fun x ↦ ((α * u_t x) * φ x - (β * δ * iteratedDeriv 3 u_slice x) * φ x) +
          (α * ε * (u_slice x * deriv u_slice x)) * φ x := by
      ext x; ring
    rw [heq]
    exact (h1.sub h2).add h3
  have hint_t2 : Integrable (fun x ↦
      β * (2 * δ + ε) * (iteratedDeriv 2 u_slice x * deriv φ x)) volume :=
    ((hu.memLp_iteratedDeriv (by decide : 2 ≤ 4)).integrable_mul hdφ_lp).const_mul _
  have hint_t3 : Integrable (fun x ↦
      2 * β * ε * (deriv u_slice x * iteratedDeriv 2 φ x)) volume :=
    ((hu.memLp_deriv (by decide : 1 ≤ 4)).integrable_mul hd2φ_lp).const_mul _
  have hpw : (fun x ↦ α * u_t x * φ x -
      (kdvWeakL α β u_slice (kdvWeakP δ ε u_slice φ) x -
        kdvWeakP δ ε u_slice (kdvWeakL α β u_slice φ) x)) =
      fun x ↦ ((α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
          α * ε * u_slice x * deriv u_slice x) * φ x -
        β * (2 * δ + ε) * (iteratedDeriv 2 u_slice x * deriv φ x)) -
        2 * β * ε * (deriv u_slice x * iteratedDeriv 2 φ x) := by
    ext x
    rw [kdvWeak_commutator α β δ ε hu_cd3 hφ_cd3 x]
    ring
  calc
    (∫ x, (α * u_t x * φ x -
        (kdvWeakL α β u_slice (kdvWeakP δ ε u_slice φ) x -
          kdvWeakP δ ε u_slice (kdvWeakL α β u_slice φ) x)))
        = ∫ x, (((α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
            α * ε * u_slice x * deriv u_slice x) * φ x -
          β * (2 * δ + ε) * (iteratedDeriv 2 u_slice x * deriv φ x)) -
          2 * β * ε * (deriv u_slice x * iteratedDeriv 2 φ x)) := by rw [hpw]
    _ = (∫ x, ((α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
            α * ε * u_slice x * deriv u_slice x) * φ x -
          β * (2 * δ + ε) * (iteratedDeriv 2 u_slice x * deriv φ x))) -
        (∫ x, 2 * β * ε * (deriv u_slice x * iteratedDeriv 2 φ x)) :=
        integral_sub (hint_main.sub hint_t2) hint_t3
    _ = (∫ x, (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
            α * ε * u_slice x * deriv u_slice x) * φ x) -
        (∫ x, β * (2 * δ + ε) * (iteratedDeriv 2 u_slice x * deriv φ x)) -
        (∫ x, 2 * β * ε * (deriv u_slice x * iteratedDeriv 2 φ x)) := by
        rw [integral_sub hint_main hint_t2]
    _ = (∫ x, (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
            α * ε * u_slice x * deriv u_slice x) * φ x) -
        β * (2 * δ + ε) * (∫ x, iteratedDeriv 2 u_slice x * deriv φ x) -
        2 * β * ε * (∫ x, deriv u_slice x * iteratedDeriv 2 φ x) := by
        rw [integral_const_mul, integral_const_mul]

/-- Weak KdV Lax pair reproduction theorem (with corrected `u_{xxx}` sign):
for `u_slice ∈ H^4(ℝ)` and continuous `u_t ∈ L^2(ℝ)`, if `∫ (α u_t φ - [L, P] φ) = 0` for all
Schwartz test functions `φ ∈ 𝓢(ℝ, ℝ)`, then
`α u_t + β (δ - ε) u_{xxx} + α ε u u_x = 0` both Lebesgue almost everywhere and pointwise
everywhere on `ℝ`. -/
theorem kdvWeak_reproduces_pde (α β δ ε : ℝ) {u_slice u_t : ℝ → ℝ}
    (hu : TauCeti.MemSobolevOneDim 4 u_slice)
    (hu_t_cont : Continuous u_t) (hu_t_lp : MemLp u_t 2 volume)
    (hweak : ∀ φ : 𝓢(ℝ, ℝ),
      (∫ x, (α * u_t x * φ x -
        (kdvWeakL α β u_slice (kdvWeakP δ ε u_slice φ) x -
          kdvWeakP δ ε u_slice (kdvWeakL α β u_slice φ) x))) = 0) :
    (∀ᵐ x : ℝ,
      α * u_t x + β * (δ - ε) * iteratedDeriv 3 u_slice x +
        α * ε * u_slice x * deriv u_slice x = 0) ∧
    (∀ x : ℝ,
      α * u_t x + β * (δ - ε) * iteratedDeriv 3 u_slice x +
        α * ε * u_slice x * deriv u_slice x = 0) := by
  let R : ℝ → ℝ := fun x ↦
    α * u_t x + β * (δ - ε) * iteratedDeriv 3 u_slice x +
      α * ε * u_slice x * deriv u_slice x
  have hschwartz : ∀ φ : 𝓢(ℝ, ℝ), ∫ x, φ x • R x = 0 := by
    intro φ
    have hφ_sob2 : TauCeti.MemSobolevOneDim 2 (φ : ℝ → ℝ) := memSobolevOneDim_of_schwartz 2 φ
    have hφ_sob1 : TauCeti.MemSobolevOneDim 1 (φ : ℝ → ℝ) := hφ_sob2.mono (by decide)
    have hdφ_sob1 : TauCeti.MemSobolevOneDim 1 (deriv (φ : ℝ → ℝ)) := hφ_sob2.deriv
    have hu_sob2 : TauCeti.MemSobolevOneDim 2 (iteratedDeriv 2 u_slice) := by
      simpa using hu.iteratedDeriv 2
    have hu_sob1 : TauCeti.MemSobolevOneDim 1 (deriv u_slice) :=
      (hu.deriv).mono (by decide)
    have hibp1 : (∫ x, iteratedDeriv 2 u_slice x * deriv φ x) =
        -(∫ x, iteratedDeriv 3 u_slice x * φ x) := by
      have h := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul
        (hu_sob2.mono (by decide : 1 ≤ 2)) hφ_sob1
      have hsucc : deriv (iteratedDeriv 2 u_slice) = iteratedDeriv 3 u_slice :=
        (iteratedDeriv_succ (n := 2) (f := u_slice)).symm
      simpa only [hsucc] using h
    have hibp2 : (∫ x, deriv u_slice x * iteratedDeriv 2 φ x) =
        (∫ x, iteratedDeriv 3 u_slice x * φ x) := by
      have h := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hu_sob1 hdφ_sob1
      have h2 : (fun x ↦ deriv u_slice x * iteratedDeriv 2 φ x) =
          fun x ↦ deriv u_slice x * deriv (deriv (φ : ℝ → ℝ)) x := by
        ext x; rw [iteratedDeriv_two_eq]
      have h3 : (fun x ↦ deriv (deriv u_slice) x * deriv (φ : ℝ → ℝ) x) =
          fun x ↦ iteratedDeriv 2 u_slice x * deriv φ x := by
        ext x; rw [← iteratedDeriv_two_eq]
      rw [h2, h, h3, hibp1, neg_neg]
    have hid := kdvWeak_integral_identity α β δ ε hu hu_t_lp φ
    rw [hweak φ, hibp1, hibp2] at hid
    have hu_lp3 := hu.memLp_iteratedDeriv (by decide : 3 ≤ 4)
    have hφ_lp := φ.memLp 2 volume
    have hu_du_lp : MemLp (fun x ↦ u_slice x * deriv u_slice x) 2 volume :=
      TauCeti.memLp_two_mul_of_bdd_memLp_two
        hu.continuous.aestronglyMeasurable
        (hu.bddAbove_range_abs (by decide : 1 ≤ 4))
        (hu.memLp_deriv (by decide : 1 ≤ 4))
    have hintA : Integrable (fun x ↦
        (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
          α * ε * u_slice x * deriv u_slice x) * φ x) volume := by
      have h1 := (hu_t_lp.const_mul α).integrable_mul hφ_lp
      have h2 := (hu_lp3.const_mul (β * δ)).integrable_mul hφ_lp
      have h3 := (hu_du_lp.const_mul (α * ε)).integrable_mul hφ_lp
      have heq : (fun x ↦
          (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
            α * ε * u_slice x * deriv u_slice x) * φ x) =
          fun x ↦ ((α * u_t x) * φ x - (β * δ * iteratedDeriv 3 u_slice x) * φ x) +
            (α * ε * (u_slice x * deriv u_slice x)) * φ x := by
        ext x; ring
      rw [heq]
      exact (h1.sub h2).add h3
    have hintB : Integrable (fun x ↦
        (β * (2 * δ + ε) - 2 * β * ε) * (iteratedDeriv 3 u_slice x * φ x)) volume :=
      (hu_lp3.integrable_mul hφ_lp).const_mul _
    have hcombine :
        (∫ x, ((α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
            α * ε * u_slice x * deriv u_slice x) * φ x +
          (β * (2 * δ + ε) - 2 * β * ε) * (iteratedDeriv 3 u_slice x * φ x))) = 0 := by
      rw [integral_add hintA hintB, integral_const_mul]
      linarith
    have hR_eq : (fun x ↦ φ x • R x) = fun x ↦
        (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
          α * ε * u_slice x * deriv u_slice x) * φ x +
        (β * (2 * δ + ε) - 2 * β * ε) * (iteratedDeriv 3 u_slice x * φ x) := by
      ext x
      dsimp only [R]
      rw [smul_eq_mul]
      ring
    rw [hR_eq]
    exact hcombine
  have hR_cont : Continuous R := by
    have hcd3 : ContDiff ℝ (3 : ℕ∞) u_slice := hu.contDiff.of_le (by decide)
    have hd1_cont : Continuous (deriv u_slice) := by
      simpa [iteratedDeriv_one] using hcd3.continuous_iteratedDeriv 1 (by decide)
    have hd3_cont : Continuous (iteratedDeriv 3 u_slice) :=
      hcd3.continuous_iteratedDeriv 3 le_rfl
    exact ((continuous_const.mul hu_t_cont).add (continuous_const.mul hd3_cont)).add
      ((continuous_const.mul hu.continuous).mul hd1_cont)
  have hae : ∀ᵐ x : ℝ, R x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hR_cont.locallyIntegrable
      fun g hg_cd hg_supp ↦ ?_
    let φ : 𝓢(ℝ, ℝ) := hg_supp.toSchwartzMap hg_cd
    have hφ_coe : (φ : ℝ → ℝ) = g := rfl
    simpa [hφ_coe] using hschwartz φ
  have hpt : ∀ x : ℝ, R x = 0 := by
    have heq : R = 0 := (hR_cont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae
    intro x
    exact congrFun heq x
  exact ⟨hae, hpt⟩

/-- Eigenfunction-subspace remark for the weak KdV Lax pair:
when `2 δ + ε = 0` and `φ ∈ C^3(ℝ)` satisfies the eigenvalue equation `L φ = λ φ`
everywhere, the strong Lax equation `α u_t φ = [L, P] φ` yields
`(α u_t - β δ u_{xxx} + 3 α ε u u_x - 2 ε λ u_x) φ = 0` pointwise without integration by parts. -/
theorem kdvWeak_strong_on_eigenspace (α β δ ε lam : ℝ)
    (h_rel : 2 * δ + ε = 0) {u_slice u_t φ : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u_slice) (hφ : ContDiff ℝ 3 φ)
    (heig : ∀ x : ℝ, kdvWeakL α β u_slice φ x = lam * φ x)
    (hlax : ∀ x : ℝ,
      α * u_t x * φ x =
        kdvWeakL α β u_slice (kdvWeakP δ ε u_slice φ) x -
        kdvWeakP δ ε u_slice (kdvWeakL α β u_slice φ) x)
    (x : ℝ) :
    (α * u_t x - β * δ * iteratedDeriv 3 u_slice x +
      3 * α * ε * u_slice x * deriv u_slice x - 2 * ε * lam * deriv u_slice x) * φ x = 0 := by
  have hx := hlax x
  rw [kdvWeak_commutator α β δ ε hu hφ x, h_rel] at hx
  have heig_x := heig x
  simp only [kdvWeakL_apply] at heig_x
  have hβφ2 : β * iteratedDeriv 2 φ x = (lam - α * u_slice x) * φ x := by linarith
  have hsub :
      (β * δ * iteratedDeriv 3 u_slice x - α * ε * u_slice x * deriv u_slice x) * φ x +
        β * 0 * iteratedDeriv 2 u_slice x * deriv φ x +
        2 * β * ε * deriv u_slice x * iteratedDeriv 2 φ x =
      (β * δ * iteratedDeriv 3 u_slice x - 3 * α * ε * u_slice x * deriv u_slice x +
        2 * ε * lam * deriv u_slice x) * φ x := by
    calc
      (β * δ * iteratedDeriv 3 u_slice x - α * ε * u_slice x * deriv u_slice x) * φ x +
          β * 0 * iteratedDeriv 2 u_slice x * deriv φ x +
          2 * β * ε * deriv u_slice x * iteratedDeriv 2 φ x
          = (β * δ * iteratedDeriv 3 u_slice x - α * ε * u_slice x * deriv u_slice x) * φ x +
              2 * ε * deriv u_slice x * (β * iteratedDeriv 2 φ x) := by ring
      _ = (β * δ * iteratedDeriv 3 u_slice x - α * ε * u_slice x * deriv u_slice x) * φ x +
            2 * ε * deriv u_slice x * ((lam - α * u_slice x) * φ x) := by rw [hβφ2]
      _ = (β * δ * iteratedDeriv 3 u_slice x - 3 * α * ε * u_slice x * deriv u_slice x +
            2 * ε * lam * deriv u_slice x) * φ x := by ring
  linarith

/-- Galilean boost eliminating `-2 ε λ u_x` on the eigenfunction subspace:
under `2 δ + ε = 0`, `α ≠ 0`, `L(u(s)) φ(s) = λ φ(s)` with `φ(s, y) ≠ 0`, and
`α u_t φ = [L, P] φ`, the co-traveling field `U(s, z) = u(s, z - v s)` with
`v = 2 λ ε / α` satisfies `U_t = (β δ / α) U_{xxx} - 3 ε U U_x`. -/
theorem kdvWeak_strong_on_eigenspace_galilean (α β δ ε lam : ℝ)
    (h_rel : 2 * δ + ε = 0) (hα : α ≠ 0) {u u_t φ : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hu_space : ∀ s, ContDiff ℝ 3 (u s))
    (hu_time : ∀ s y, HasDerivAt (fun r ↦ u r y) (u_t s y) s)
    (hφ_cd : ∀ s, ContDiff ℝ 3 (φ s))
    (hφ_ne : ∀ s y, φ s y ≠ 0)
    (heig : ∀ s y, kdvWeakL α β (u s) (φ s) y = lam * φ s y)
    (hlax : ∀ s y,
      α * u_t s y * φ s y =
        kdvWeakL α β (u s) (kdvWeakP δ ε (u s) (φ s)) y -
        kdvWeakP δ ε (u s) (kdvWeakL α β (u s) (φ s)) y)
    (t x : ℝ) :
    let v := 2 * lam * ε / α
    let U := fun s z ↦ u s (z - v * s)
    HasDerivAt (fun s ↦ U s x)
      ((β * δ / α) * iteratedDeriv 3 (U t) x - 3 * ε * U t x * deriv (U t) x) t := by
  dsimp only
  set v := 2 * lam * ε / α
  set y := x - v * t
  have hmul_zero := kdvWeak_strong_on_eigenspace α β δ ε lam h_rel
    (hu_space t) (hφ_cd t) (heig t) (hlax t) y
  have hpde_pt :
      α * u_t t y - β * δ * iteratedDeriv 3 (u t) y +
        3 * α * ε * u t y * deriv (u t) y - 2 * ε * lam * deriv (u t) y = 0 :=
    (mul_eq_zero.mp hmul_zero).resolve_right (hφ_ne t y)
  have hpde : u_t t y - v * deriv (u t) y =
      (β * δ / α) * iteratedDeriv 3 (u t) y - 3 * ε * u t y * deriv (u t) y := by
    have hv : α * v = 2 * lam * ε := mul_div_cancel₀ _ hα
    have hβδ : α * (β * δ / α) = β * δ := mul_div_cancel₀ _ hα
    apply mul_left_cancel₀ hα
    calc
      α * (u_t t y - v * deriv (u t) y)
          = α * u_t t y - (α * v) * deriv (u t) y := by ring
      _ = α * u_t t y - 2 * ε * lam * deriv (u t) y := by rw [hv]; ring
      _ = β * δ * iteratedDeriv 3 (u t) y - 3 * α * ε * u t y * deriv (u t) y := by linarith
      _ = (α * (β * δ / α)) * iteratedDeriv 3 (u t) y -
            3 * α * ε * u t y * deriv (u t) y := by rw [hβδ]
      _ = α * ((β * δ / α) * iteratedDeriv 3 (u t) y -
            3 * ε * u t y * deriv (u t) y) := by ring
  have hd1 : deriv (fun z ↦ u t (z - v * t)) x = deriv (u t) y := by
    simpa [iteratedDeriv_one, y] using iteratedDeriv_sub_const 1 (u t) (v * t) x
  have hd3 : iteratedDeriv 3 (fun z ↦ u t (z - v * t)) x = iteratedDeriv 3 (u t) y :=
    iteratedDeriv_sub_const 3 (u t) (v * t) x
  have hshift := hasDerivAt_galilean_shift hu hu_time v t x
  simpa only [y, hd1, hd3, hpde] using hshift

/-- Non-vacuity check for `kdvWeak_strong_on_eigenspace_galilean` on the constant field `u = 1`
and exponential eigenfunction `φ = Real.exp` with `α = β = δ = 1`, `ε = -2`, `λ = 2`,
and nonzero boost velocity `v = -8`. -/
theorem kdvWeak_strong_on_eigenspace_galilean_constField (t x : ℝ) :
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u_t : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let φ : ℝ → ℝ → ℝ := fun _ y ↦ Real.exp y
    let v : ℝ := 2 * 2 * (-2) / 1
    let U := fun s z ↦ u s (z - v * s)
    v = -8 ∧
      (∀ s y, kdvWeakL 1 1 (u s) (φ s) y = 2 * φ s y) ∧
      (∀ s y, 1 * u_t s y * φ s y =
        kdvWeakL 1 1 (u s) (kdvWeakP 1 (-2) (u s) (φ s)) y -
        kdvWeakP 1 (-2) (u s) (kdvWeakL 1 1 (u s) (φ s)) y) ∧
      HasDerivAt (fun s ↦ U s x)
        ((1 * 1 / 1) * iteratedDeriv 3 (U t) x - 3 * (-2) * U t x * deriv (U t) x) t := by
  dsimp only
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let u_t : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let φ : ℝ → ℝ → ℝ := fun _ y ↦ Real.exp y
  have h_rel : (2 : ℝ) * 1 + (-2) = 0 := by norm_num
  have hu : ContDiff ℝ 1 (Function.uncurry u) := contDiff_const
  have hu_space : ∀ s, ContDiff ℝ 3 (u s) := fun _ ↦ contDiff_const
  have hu_time : ∀ s y, HasDerivAt (fun r ↦ u r y) (u_t s y) s := fun s y ↦
    hasDerivAt_const s (1 : ℝ)
  have hφ_cd : ∀ s, ContDiff ℝ 3 (φ s) := fun _ ↦ Real.contDiff_exp
  have hφ_ne : ∀ s y, φ s y ≠ 0 := fun _ y ↦ Real.exp_ne_zero y
  have heig : ∀ s y, kdvWeakL 1 1 (u s) (φ s) y = 2 * φ s y := fun s y ↦ by
    have hd2 : iteratedDeriv 2 Real.exp y = Real.exp y := by
      rw [iteratedDeriv_two_eq]
      simp
    simp only [kdvWeakL_apply, u, φ, hd2]
    ring
  have hlax : ∀ s y,
      1 * u_t s y * φ s y =
        kdvWeakL 1 1 (u s) (kdvWeakP 1 (-2) (u s) (φ s)) y -
        kdvWeakP 1 (-2) (u s) (kdvWeakL 1 1 (u s) (φ s)) y := fun s y ↦ by
    rw [kdvWeak_commutator 1 1 1 (-2) (hu_space s) (hφ_cd s) y]
    have hd1 : deriv (u s) y = 0 := deriv_const y (1 : ℝ)
    have hd2 : iteratedDeriv 2 (u s) y = 0 := by
      rw [iteratedDeriv_two_eq]
      simp [u]
    have hd3 : iteratedDeriv 3 (u s) y = 0 := by
      rw [iteratedDeriv_succ]
      have h2 : iteratedDeriv 2 (u s) = fun _ ↦ 0 := by
        ext z; rw [iteratedDeriv_two_eq]; simp [u]
      rw [h2]
      exact deriv_const y 0
    simp only [u_t, hd1, hd2, hd3]
    ring
  refine ⟨by norm_num, heig, hlax, ?_⟩
  exact kdvWeak_strong_on_eigenspace_galilean 1 1 1 (-2) 2
    h_rel one_ne_zero hu hu_space hu_time hφ_cd hφ_ne heig hlax t x

/-- Adding a constant scalar multiple `c • id` to `P` does not change `[L, P]` for the
weak KdV Lax pair. -/
theorem kdvWeak_commutator_add_const (α β δ ε c : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hw : ContDiff ℝ 3 w) (x : ℝ) :
    kdvWeakL α β u (fun y ↦ kdvWeakP δ ε u w y + c * w y) x -
      (kdvWeakP δ ε u (kdvWeakL α β u w) x + c * kdvWeakL α β u w x) =
    kdvWeakL α β u (kdvWeakP δ ε u w) x -
      kdvWeakP δ ε u (kdvWeakL α β u w) x := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by decide)
  have hdu : ContDiff ℝ 2 (deriv u) := (contDiff_succ_iff_deriv.mp hu3).2.2
  have hdw : ContDiff ℝ 2 (deriv w) :=
    (contDiff_succ_iff_deriv.mp hw).2.2
  have hcdP : ContDiff ℝ 2 (kdvWeakP δ ε u w) :=
    ((contDiff_const.mul hdu).mul (hw.of_le (by decide))).add
      ((contDiff_const.mul (hu.of_le (by decide))).mul hdw)
  have hcdcw : ContDiff ℝ 2 (fun y ↦ c * w y) :=
    contDiff_const.mul (hw.of_le (by decide))
  have hd2 : iteratedDeriv 2 (fun y ↦ kdvWeakP δ ε u w y + c * w y) x =
      iteratedDeriv 2 (kdvWeakP δ ε u w) x + c * iteratedDeriv 2 w x := by
    change iteratedDeriv 2 (kdvWeakP δ ε u w + fun y ↦ c * w y) x = _
    rw [iteratedDeriv_add hcdP.contDiffAt hcdcw.contDiffAt, iteratedDeriv_const_mul_field]
  simp only [kdvWeakL_apply, hd2]
  ring

/-- Positive non-vacuity witness for `kdvWeak_reproduces_pde`: on `TauCeti.cauchyProfile`
(with `u(0) = 1 ≠ 0` and `u'(1) = -1/2 ≠ 0`), `(α, β, δ, ε) = (1, 1, 2, 1)`, and
`u_t = -u_{xxx} - u u_x`, all hypotheses of `kdvWeak_reproduces_pde` hold and yield the
weak and pointwise PDE `u_t + u_{xxx} + u u_x = 0`. -/
theorem kdvWeak_reproduces_pde_cauchyProfile :
    let u_slice : ℝ → ℝ := TauCeti.cauchyProfile
    let u_t : ℝ → ℝ := fun x ↦ -(iteratedDeriv 3 u_slice x + u_slice x * deriv u_slice x)
    TauCeti.MemSobolevOneDim 4 u_slice ∧
      Continuous u_t ∧
      MemLp u_t 2 volume ∧
      (∀ φ : 𝓢(ℝ, ℝ),
        (∫ x, (1 * u_t x * φ x -
          (kdvWeakL 1 1 u_slice (kdvWeakP 2 1 u_slice φ) x -
            kdvWeakP 2 1 u_slice (kdvWeakL 1 1 u_slice φ) x))) = 0) ∧
      (u_slice 0 = 1 ∧ deriv u_slice 1 = -(1 / 2)) ∧
      ((∀ᵐ x : ℝ,
        1 * u_t x + 1 * (2 - 1) * iteratedDeriv 3 u_slice x +
          1 * 1 * u_slice x * deriv u_slice x = 0) ∧
      (∀ x : ℝ,
        1 * u_t x + 1 * (2 - 1) * iteratedDeriv 3 u_slice x +
          1 * 1 * u_slice x * deriv u_slice x = 0)) := by
  dsimp only
  have hu : TauCeti.MemSobolevOneDim 4 TauCeti.cauchyProfile :=
    TauCeti.memSobolevOneDim_cauchyProfile 4
  have hcd3 : ContDiff ℝ (3 : ℕ∞) TauCeti.cauchyProfile := hu.contDiff.of_le (by decide)
  have hu_t_cont : Continuous (fun x ↦
      -(iteratedDeriv 3 TauCeti.cauchyProfile x +
        TauCeti.cauchyProfile x * deriv TauCeti.cauchyProfile x)) := by
    have hd1 : Continuous (deriv TauCeti.cauchyProfile) := by
      simpa [iteratedDeriv_one] using hcd3.continuous_iteratedDeriv 1 (by decide)
    have hd3 : Continuous (iteratedDeriv 3 TauCeti.cauchyProfile) :=
      hcd3.continuous_iteratedDeriv 3 le_rfl
    exact (hd3.add (hu.continuous.mul hd1)).neg
  have hu_du_lp : MemLp (fun x ↦ TauCeti.cauchyProfile x * deriv TauCeti.cauchyProfile x)
      2 volume :=
    TauCeti.memLp_two_mul_of_bdd_memLp_two
      hu.continuous.aestronglyMeasurable
      (hu.bddAbove_range_abs (by decide : 1 ≤ 4))
      (hu.memLp_deriv (by decide : 1 ≤ 4))
  have hu_t_lp : MemLp (fun x ↦
      -(iteratedDeriv 3 TauCeti.cauchyProfile x +
        TauCeti.cauchyProfile x * deriv TauCeti.cauchyProfile x)) 2 volume :=
    ((hu.memLp_iteratedDeriv (by decide : 3 ≤ 4)).add hu_du_lp).neg
  have hweak : ∀ φ : 𝓢(ℝ, ℝ),
      (∫ x, (1 * -(iteratedDeriv 3 TauCeti.cauchyProfile x +
          TauCeti.cauchyProfile x * deriv TauCeti.cauchyProfile x) * φ x -
        (kdvWeakL 1 1 TauCeti.cauchyProfile (kdvWeakP 2 1 TauCeti.cauchyProfile φ) x -
          kdvWeakP 2 1 TauCeti.cauchyProfile (kdvWeakL 1 1 TauCeti.cauchyProfile φ) x))) = 0 := by
    intro φ
    rw [kdvWeak_integral_identity 1 1 2 1 hu hu_t_lp φ]
    have hφ_sob2 : TauCeti.MemSobolevOneDim 2 (φ : ℝ → ℝ) := memSobolevOneDim_of_schwartz 2 φ
    have hφ_sob1 : TauCeti.MemSobolevOneDim 1 (φ : ℝ → ℝ) := hφ_sob2.mono (by decide)
    have hdφ_sob1 : TauCeti.MemSobolevOneDim 1 (deriv (φ : ℝ → ℝ)) := hφ_sob2.deriv
    have hu_sob2 : TauCeti.MemSobolevOneDim 2 (iteratedDeriv 2 TauCeti.cauchyProfile) := by
      simpa using hu.iteratedDeriv 2
    have hu_sob1 : TauCeti.MemSobolevOneDim 1 (deriv TauCeti.cauchyProfile) :=
      (hu.deriv).mono (by decide)
    have hibp1 : (∫ x, iteratedDeriv 2 TauCeti.cauchyProfile x * deriv φ x) =
        -(∫ x, iteratedDeriv 3 TauCeti.cauchyProfile x * φ x) := by
      have h := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul
        (hu_sob2.mono (by decide : 1 ≤ 2)) hφ_sob1
      have hsucc : deriv (iteratedDeriv 2 TauCeti.cauchyProfile) =
          iteratedDeriv 3 TauCeti.cauchyProfile :=
        (iteratedDeriv_succ (n := 2) (f := TauCeti.cauchyProfile)).symm
      simpa only [hsucc] using h
    have hibp2 : (∫ x, deriv TauCeti.cauchyProfile x * iteratedDeriv 2 φ x) =
        (∫ x, iteratedDeriv 3 TauCeti.cauchyProfile x * φ x) := by
      have h := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hu_sob1 hdφ_sob1
      have h2 : (fun x ↦ deriv TauCeti.cauchyProfile x * iteratedDeriv 2 φ x) =
          fun x ↦ deriv TauCeti.cauchyProfile x * deriv (deriv (φ : ℝ → ℝ)) x := by
        ext x; rw [iteratedDeriv_two_eq]
      have h3 : (fun x ↦ deriv (deriv TauCeti.cauchyProfile) x * deriv (φ : ℝ → ℝ) x) =
          fun x ↦ iteratedDeriv 2 TauCeti.cauchyProfile x * deriv φ x := by
        ext x; rw [← iteratedDeriv_two_eq]
      rw [h2, h, h3, hibp1, neg_neg]
    rw [hibp1, hibp2]
    have hsplit1 : (fun x ↦ (1 * -(iteratedDeriv 3 TauCeti.cauchyProfile x +
          TauCeti.cauchyProfile x * deriv TauCeti.cauchyProfile x) -
        1 * 2 * iteratedDeriv 3 TauCeti.cauchyProfile x +
        1 * 1 * TauCeti.cauchyProfile x * deriv TauCeti.cauchyProfile x) * φ x) =
        fun x ↦ -3 * (iteratedDeriv 3 TauCeti.cauchyProfile x * φ x) := by
      ext x; ring
    rw [hsplit1, integral_const_mul]
    ring
  have hd1_eval : TauCeti.cauchyProfile 0 = 1 ∧ deriv TauCeti.cauchyProfile 1 = -(1 / 2) := by
    refine ⟨TauCeti.cauchyProfile_zero, ?_⟩
    rw [TauCeti.deriv_cauchyProfile 1]
    norm_num
  exact ⟨hu, hu_t_cont, hu_t_lp, hweak, hd1_eval,
    kdvWeak_reproduces_pde 1 1 2 1 hu hu_t_cont hu_t_lp hweak⟩

end Papers.arxiv_2503_00645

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

public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
public import PaperLib.Analysis.Sobolev.HomogeneousOneDim
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Classical GGKM KdV Lax Pair, Hamiltonian, and 5-Parameter Scaling

This module formalizes the classical KdV results from Section 4 of Adriazola, Zhu, Kevrekidis,
and Aceves (*Computer Assisted Discovery of Integrability via SILO: Sparse Identification of Lax
Operators*, `arXiv:2503.00645v1`), proved under standard Lean axioms.

## Main declarations

- Shared calculus and Sobolev helpers (`hasDerivAt_iteratedDeriv_of_lt`,
  `hasDerivAt_of_contDiff_pos`, `hasDerivAt_deriv_of_contDiff_two`, `iteratedDeriv_two_eq`,
  `iteratedDeriv_sub_const`, `memSobolevOneDim_of_schwartz`, `hasDerivAt_galilean_shift`).
- `kdvClassicalL`, `kdvClassicalP`, `kdvClassicalL_comm_kdvClassicalP`,
  `kdvClassical_reproduces_pde`, `kdvClassical_reproduces_pde_kdvSoliton`: the classical GGKM
  Lax pair `L = -∂_x^2 + u`, `P = 4 ∂_x^3 - 6 u ∂_x - 3 u_x` and KdV reproduction.
- `kdvPaperHamiltonian`, `kdvPaperHamiltonian_eq_kdvHamiltonian`, `kdvHamiltonianVariation`,
  `hasDerivAt_kdvPaperHamiltonian`, `deriv_kdvHamiltonianVariation`: the KdV Hamiltonian
  `H[u] = ∫ (u^3 - (1/2) u u_{xx}) dx` and its Fréchet variational derivative.
- `kdvFiveParamL`, `kdvFiveParamP`, `kdvClassical_embed_fiveParam`,
  `kdvFiveParam_operator_commutator`, `KDVFiveParamScaling`, `kdvFiveParamScaling_classical`,
  `kdvFiveParam_restricted_commutator`, `kdvFiveParam_rescaled_unique`: the 5-parameter operator
  ansatz, full commutator expansion, restricted 3-equation scaling system, and uniqueness of the
  rescaled parameters `(c, d, e) = (4, -6, -3)`.

## Source correspondence

- `main.tex:415-451` (`eq:KdV`, `eq:KdVHam`, `eq:KdVLax`): classical Hamiltonian and GGKM Lax pair.
- `main.tex:527-548`: 5-parameter operator hypothesis, restricted scaling equations, and rescaled
  uniqueness.

## Formalization Notes

None for the results formalized in this module (`main.tex:548` prints `d = 6` in passing; the
proved rescaled operator uniqueness theorem establishes `c = 4 ∧ d = -6 ∧ e = -3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_00645

open MeasureTheory PaperLib SchwartzMap
open scoped ContDiff LineDeriv

/-! ### Shared Calculus and Sobolev Helpers -/

/-- Pointwise derivative of `iteratedDeriv k f` for `k < n` when `f` is `C^n`. -/
theorem hasDerivAt_iteratedDeriv_of_lt {f : ℝ → ℝ} {n k : ℕ}
    (hf : ContDiff ℝ (n : ℕ∞) f) (hk : k < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    induction k generalizing n f with
    | zero =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hcd : ContDiff ℝ ((m : ℕ∞) + 1) f := by
        simpa [Nat.cast_add, Nat.cast_one] using hf
      rw [iteratedDeriv_zero]
      exact (contDiff_succ_iff_deriv.mp hcd).1.differentiableAt
    | succ k ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
      have hcd : ContDiff ℝ ((m : ℕ∞) + 1) f := by
        simpa [Nat.cast_add, Nat.cast_one] using hf
      rw [iteratedDeriv_succ']
      exact ih (contDiff_succ_iff_deriv.mp hcd).2.2 (Nat.lt_of_succ_lt_succ hk)
  have hsucc : deriv (iteratedDeriv k f) x = iteratedDeriv (k + 1) f x :=
    (congrFun (iteratedDeriv_succ (n := k) (f := f)) x).symm
  simpa only [hsucc] using hd.hasDerivAt

/-- Pointwise first derivative of `f` when `f` is `C^n` with `0 < n`. -/
theorem hasDerivAt_of_contDiff_pos {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ∞) f) (hn : 0 < n) (x : ℝ) :
    HasDerivAt f (deriv f x) x := by
  have h := hasDerivAt_iteratedDeriv_of_lt hf hn x
  rw [zero_add] at h
  simpa only [iteratedDeriv_zero, iteratedDeriv_one] using h

/-- Pointwise derivative of `deriv f` when `f` is `C^n` with `1 < n`. -/
theorem hasDerivAt_deriv_of_contDiff_two {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ∞) f) (hn : 1 < n) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have h := hasDerivAt_iteratedDeriv_of_lt hf hn x
  simpa only [iteratedDeriv_one] using h

/-- Rewrite `iteratedDeriv 2 f` as `deriv (deriv f)`. -/
theorem iteratedDeriv_two_eq (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Translation invariance of iterated derivatives under `z ↦ f (z - c)`. -/
theorem iteratedDeriv_sub_const (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv n (fun z ↦ f (z - c)) x = iteratedDeriv n f (x - c) := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun z ↦ f (z - c)) = fun z ↦ iteratedDeriv n f (z - c) :=
      funext fun z ↦ ih z
    rw [hfun]
    exact deriv_comp_sub_const (iteratedDeriv n f) c x

private lemma schwartz_iterated_derivCLM_apply (k : ℕ) (φ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    (((SchwartzMap.derivCLM ℝ ℝ)^[k] φ : 𝓢(ℝ, ℝ)) x) = iteratedDeriv k φ x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.derivCLM_apply, iteratedDeriv_succ]
    congr 1
    exact funext fun y ↦ ih y

/-- Every Schwartz function `φ ∈ 𝓢(ℝ, ℝ)` lies in the one-dimensional Sobolev space `H^k(ℝ)`. -/
theorem memSobolevOneDim_of_schwartz (k : ℕ) (φ : 𝓢(ℝ, ℝ)) :
    TauCeti.MemSobolevOneDim k φ := by
  refine TauCeti.memSobolevOneDim_iff.mpr ⟨φ.smooth (k : ℕ∞), fun j _ ↦ ?_⟩
  have hfun : iteratedDeriv j φ = ⇑((SchwartzMap.derivCLM ℝ ℝ)^[j] φ) :=
    funext fun x ↦ (schwartz_iterated_derivCLM_apply j φ x).symm
  rw [hfun]
  exact ((SchwartzMap.derivCLM ℝ ℝ)^[j] φ).memLp 2 volume

/-- Time derivative along the Galilean co-traveling curve `s ↦ u s (x - v * s)` for a `C^1`
field `u` with partial time derivative `u_t`. -/
theorem hasDerivAt_galilean_shift {u u_t : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hu_time : ∀ t x, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (v t x : ℝ) :
    HasDerivAt (fun s ↦ u s (x - v * s))
      (u_t t (x - v * t) - v * deriv (u t) (x - v * t)) t := by
  let y := x - v * t
  have hdiff : DifferentiableAt ℝ (Function.uncurry u) (t, y) :=
    (hu.contDiffAt (x := (t, y))).differentiableAt one_ne_zero
  set D := fderiv ℝ (Function.uncurry u) (t, y)
  have hD : HasFDerivAt (Function.uncurry u) D (t, y) := hdiff.hasFDerivAt
  have hid_t : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hvs : HasDerivAt (fun s : ℝ ↦ v * s) (v * 1) t := hid_t.const_mul v
  have hsub : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) t := by
    convert (hasDerivAt_const t x).sub hvs using 1
    ring
  have hcurve : HasDerivAt (fun s ↦ (s, x - v * s)) ((1 : ℝ), -v) t :=
    hid_t.prodMk hsub
  have hcomp : HasDerivAt (fun s ↦ u s (x - v * s)) (D ((1 : ℝ), -v)) t := by
    exact hD.comp_hasDerivAt t hcurve
  have hleft_curve : HasDerivAt (fun s ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) t :=
    hid_t.prodMk (hasDerivAt_const t y)
  have hleft : HasDerivAt (fun s ↦ u s y) (D ((1 : ℝ), (0 : ℝ))) t := by
    exact hD.comp_hasDerivAt t hleft_curve
  have hD10 : D ((1 : ℝ), (0 : ℝ)) = u_t t y :=
    hleft.unique (hu_time t y)
  have hid_y : HasDerivAt (fun z : ℝ ↦ z) 1 y := hasDerivAt_id y
  have hright_curve : HasDerivAt (fun z ↦ (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk hid_y
  have hright : HasDerivAt (fun z ↦ u t z) (D ((0 : ℝ), (1 : ℝ))) y := by
    exact hD.comp_hasDerivAt y hright_curve
  have hD01 : D ((0 : ℝ), (1 : ℝ)) = deriv (u t) y :=
    hright.deriv.symm
  have hlin : D ((1 : ℝ), -v) = u_t t y - v * deriv (u t) y := by
    have hsplit : ((1 : ℝ), -v) = ((1 : ℝ), (0 : ℝ)) + (-v) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, hD10, hD01]
    ring
  simpa [y, hlin] using hcomp

/-! ### 1. Classical GGKM KdV Lax Pair and 5-Parameter Operators -/

/-- The classical KdV Schrödinger operator `L w = -w_{xx} + u w`. -/
def kdvClassicalL (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -iteratedDeriv 2 w x + u x * w x

/-- Function-extensionality formula for `kdvClassicalL`. -/
theorem kdvClassicalL_def (u w : ℝ → ℝ) :
    kdvClassicalL u w = fun x ↦ -iteratedDeriv 2 w x + u x * w x := by
  rfl

/-- Pointwise evaluation formula for `kdvClassicalL`. -/
@[simp]
theorem kdvClassicalL_apply (u w : ℝ → ℝ) (x : ℝ) :
    kdvClassicalL u w x = -iteratedDeriv 2 w x + u x * w x := by
  rfl

/-- The classical third-order KdV Lax partner `P w = 4 w_{xxx} - 6 u w_x - 3 u_x w`. -/
def kdvClassicalP (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * iteratedDeriv 3 w x - 6 * u x * deriv w x - 3 * deriv u x * w x

/-- Function-extensionality formula for `kdvClassicalP`. -/
theorem kdvClassicalP_def (u w : ℝ → ℝ) :
    kdvClassicalP u w = fun x ↦
      4 * iteratedDeriv 3 w x - 6 * u x * deriv w x - 3 * deriv u x * w x := by
  rfl

/-- Pointwise evaluation formula for `kdvClassicalP`. -/
@[simp]
theorem kdvClassicalP_apply (u w : ℝ → ℝ) (x : ℝ) :
    kdvClassicalP u w x =
      4 * iteratedDeriv 3 w x - 6 * u x * deriv w x - 3 * deriv u x * w x := by
  rfl

/-- The 5-parameter second-order KdV Lax operator `L_5 w = a w_{xx} + b u w`. -/
def kdvFiveParamL (a b : ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * iteratedDeriv 2 w x + b * u x * w x

/-- Function-extensionality formula for `kdvFiveParamL`. -/
theorem kdvFiveParamL_def (a b : ℝ) (u w : ℝ → ℝ) :
    kdvFiveParamL a b u w = fun x ↦ a * iteratedDeriv 2 w x + b * u x * w x := by
  rfl

/-- Pointwise evaluation formula for `kdvFiveParamL`. -/
@[simp]
theorem kdvFiveParamL_apply (a b : ℝ) (u w : ℝ → ℝ) (x : ℝ) :
    kdvFiveParamL a b u w x = a * iteratedDeriv 2 w x + b * u x * w x := by
  rfl

/-- The 5-parameter third-order KdV Lax partner
`P_5 w = c w_{xxx} + d u w_x + e u_x w`. -/
def kdvFiveParamP (c d e : ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * iteratedDeriv 3 w x + d * u x * deriv w x + e * deriv u x * w x

/-- Function-extensionality formula for `kdvFiveParamP`. -/
theorem kdvFiveParamP_def (c d e : ℝ) (u w : ℝ → ℝ) :
    kdvFiveParamP c d e u w = fun x ↦
      c * iteratedDeriv 3 w x + d * u x * deriv w x + e * deriv u x * w x := by
  rfl

/-- Pointwise evaluation formula for `kdvFiveParamP`. -/
@[simp]
theorem kdvFiveParamP_apply (c d e : ℝ) (u w : ℝ → ℝ) (x : ℝ) :
    kdvFiveParamP c d e u w x =
      c * iteratedDeriv 3 w x + d * u x * deriv w x + e * deriv u x * w x := by
  rfl

/-- Embedding of the classical GGKM Lax pair into the 5-parameter family at
`(a, b, c, d, e) = (-1, 1, 4, -6, -3)`. -/
theorem kdvClassical_embed_fiveParam :
    kdvClassicalL = kdvFiveParamL (-1) 1 ∧ kdvClassicalP = kdvFiveParamP 4 (-6) (-3) := by
  constructor
  · ext u w x; simp [kdvClassicalL_apply]
  · ext u w x; simp [kdvClassicalP_apply]; ring

private lemma deriv_kdvFiveParamL (a b : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 5 w) :
    deriv (kdvFiveParamL a b u w) = fun x ↦
      a * iteratedDeriv 3 w x + b * deriv u x * w x + b * u x * deriv w x := by
  ext x
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 5) x
  have hw2 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 2 < 5) x
  have hd : deriv (fun y ↦ a * iteratedDeriv 2 w y + b * u y * w y) x =
      a * iteratedDeriv (2 + 1) w x + (b * deriv u x * w x + b * u x * deriv w x) :=
    ((hw2.const_mul a).add ((hu0.const_mul b).mul hw0)).deriv
  calc
    deriv (kdvFiveParamL a b u w) x =
        deriv (fun y ↦ a * iteratedDeriv 2 w y + b * u y * w y) x := rfl
    _ = a * iteratedDeriv 3 w x + (b * deriv u x * w x + b * u x * deriv w x) := hd
    _ = a * iteratedDeriv 3 w x + b * deriv u x * w x + b * u x * deriv w x := by ring

private lemma iteratedDeriv_two_kdvFiveParamL (a b : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 5 w) :
    iteratedDeriv 2 (kdvFiveParamL a b u w) = fun x ↦
      a * iteratedDeriv 4 w x + b * iteratedDeriv 2 u x * w x +
        2 * b * deriv u x * deriv w x + b * u x * iteratedDeriv 2 w x := by
  rw [iteratedDeriv_two_eq, deriv_kdvFiveParamL a b hu hw]
  ext x
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu1 := hasDerivAt_deriv_of_contDiff_two hu (by decide : 1 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 5) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 5) x
  have hw3 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 3 < 5) x
  have hd : deriv (fun y ↦
      a * iteratedDeriv 3 w y + b * deriv u y * w y + b * u y * deriv w y) x =
      (a * iteratedDeriv (3 + 1) w x +
        (b * iteratedDeriv 2 u x * w x + b * deriv u x * deriv w x)) +
        (b * deriv u x * deriv w x + b * u x * iteratedDeriv 2 w x) :=
    (((hw3.const_mul a).add ((hu1.const_mul b).mul hw0)).add ((hu0.const_mul b).mul hw1)).deriv
  rw [hd]
  ring

private lemma iteratedDeriv_three_kdvFiveParamL (a b : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 5 w) (x : ℝ) :
    iteratedDeriv 3 (kdvFiveParamL a b u w) x =
      a * iteratedDeriv 5 w x + b * iteratedDeriv 3 u x * w x +
        3 * b * iteratedDeriv 2 u x * deriv w x +
        3 * b * deriv u x * iteratedDeriv 2 w x + b * u x * iteratedDeriv 3 w x := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_kdvFiveParamL a b hu hw]
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu1 := hasDerivAt_deriv_of_contDiff_two hu (by decide : 1 < 3) x
  have hu2 := hasDerivAt_iteratedDeriv_of_lt hu (by decide : 2 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 5) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 5) x
  have hw2 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 2 < 5) x
  have hw4 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 4 < 5) x
  have hd : deriv (fun y ↦ a * iteratedDeriv 4 w y + b * iteratedDeriv 2 u y * w y +
      2 * b * deriv u y * deriv w y + b * u y * iteratedDeriv 2 w y) x =
      ((a * iteratedDeriv (4 + 1) w x +
        (b * iteratedDeriv (2 + 1) u x * w x + b * iteratedDeriv 2 u x * deriv w x)) +
        (2 * b * iteratedDeriv 2 u x * deriv w x + 2 * b * deriv u x * iteratedDeriv 2 w x)) +
        (b * deriv u x * iteratedDeriv 2 w x + b * u x * iteratedDeriv (2 + 1) w x) :=
    ((((hw4.const_mul a).add ((hu2.const_mul b).mul hw0)).add
      ((hu1.const_mul (2 * b)).mul hw1)).add ((hu0.const_mul b).mul hw2)).deriv
  rw [hd]
  ring

private lemma deriv_kdvFiveParamP (c d e : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 5 w) :
    deriv (kdvFiveParamP c d e u w) = fun x ↦
      c * iteratedDeriv 4 w x + d * u x * iteratedDeriv 2 w x +
        (d + e) * deriv u x * deriv w x + e * iteratedDeriv 2 u x * w x := by
  ext x
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu1 := hasDerivAt_deriv_of_contDiff_two hu (by decide : 1 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 5) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 5) x
  have hw3 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 3 < 5) x
  have hd : deriv (fun y ↦
      c * iteratedDeriv 3 w y + d * u y * deriv w y + e * deriv u y * w y) x =
      (c * iteratedDeriv (3 + 1) w x +
        (d * deriv u x * deriv w x + d * u x * iteratedDeriv 2 w x)) +
        (e * iteratedDeriv 2 u x * w x + e * deriv u x * deriv w x) :=
    (((hw3.const_mul c).add ((hu0.const_mul d).mul hw1)).add
      ((hu1.const_mul e).mul hw0)).deriv
  calc
    deriv (kdvFiveParamP c d e u w) x =
        deriv (fun y ↦
          c * iteratedDeriv 3 w y + d * u y * deriv w y + e * deriv u y * w y) x := rfl
    _ = _ := hd
    _ = c * iteratedDeriv 4 w x + d * u x * iteratedDeriv 2 w x +
          (d + e) * deriv u x * deriv w x + e * iteratedDeriv 2 u x * w x := by ring

private lemma iteratedDeriv_two_kdvFiveParamP (c d e : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 5 w) (x : ℝ) :
    iteratedDeriv 2 (kdvFiveParamP c d e u w) x =
      c * iteratedDeriv 5 w x + d * u x * iteratedDeriv 3 w x +
        (2 * d + e) * deriv u x * iteratedDeriv 2 w x +
        (d + 2 * e) * iteratedDeriv 2 u x * deriv w x + e * iteratedDeriv 3 u x * w x := by
  rw [iteratedDeriv_two_eq, deriv_kdvFiveParamP c d e hu hw]
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu1 := hasDerivAt_deriv_of_contDiff_two hu (by decide : 1 < 3) x
  have hu2 := hasDerivAt_iteratedDeriv_of_lt hu (by decide : 2 < 3) x
  have hw0 := hasDerivAt_of_contDiff_pos hw (by decide : 0 < 5) x
  have hw1 := hasDerivAt_deriv_of_contDiff_two hw (by decide : 1 < 5) x
  have hw2 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 2 < 5) x
  have hw4 := hasDerivAt_iteratedDeriv_of_lt hw (by decide : 4 < 5) x
  have hd : deriv (fun y ↦ c * iteratedDeriv 4 w y + d * u y * iteratedDeriv 2 w y +
      (d + e) * deriv u y * deriv w y + e * iteratedDeriv 2 u y * w y) x =
      ((c * iteratedDeriv (4 + 1) w x +
        (d * deriv u x * iteratedDeriv 2 w x + d * u x * iteratedDeriv (2 + 1) w x)) +
        ((d + e) * iteratedDeriv 2 u x * deriv w x + (d + e) * deriv u x * iteratedDeriv 2 w x)) +
        (e * iteratedDeriv (2 + 1) u x * w x + e * iteratedDeriv 2 u x * deriv w x) :=
    ((((hw4.const_mul c).add ((hu0.const_mul d).mul hw2)).add
      ((hu1.const_mul (d + e)).mul hw1)).add ((hu2.const_mul e).mul hw0)).deriv
  rw [hd]
  ring

/-- Exact operator commutator expansion for the 5-parameter KdV Lax operators on `u ∈ C^3(ℝ)`
and `w ∈ C^5(ℝ)`. -/
theorem kdvFiveParam_operator_commutator (a b c d e : ℝ) {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 5 w) (x : ℝ) :
    kdvFiveParamL a b u (kdvFiveParamP c d e u w) x -
        kdvFiveParamP c d e u (kdvFiveParamL a b u w) x =
      (a * e - c * b) * iteratedDeriv 3 u x * w x - b * d * u x * deriv u x * w x +
        (a * d + 2 * a * e - 3 * c * b) * iteratedDeriv 2 u x * deriv w x +
        (2 * a * d - 3 * c * b) * deriv u x * iteratedDeriv 2 w x := by
  simp only [kdvFiveParamL_apply, kdvFiveParamP_apply]
  rw [iteratedDeriv_two_kdvFiveParamP c d e hu hw x,
    iteratedDeriv_three_kdvFiveParamL a b hu hw x, deriv_kdvFiveParamL a b hu hw]
  dsimp only
  ring

/-- Exact operator commutator for the classical GGKM KdV Lax pair:
`[L, P] w = (6 u u_x - u_{xxx}) w`. -/
theorem kdvClassicalL_comm_kdvClassicalP {u w : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hw : ContDiff ℝ 5 w) (x : ℝ) :
    kdvClassicalL u (kdvClassicalP u w) x - kdvClassicalP u (kdvClassicalL u w) x =
      (6 * u x * deriv u x - iteratedDeriv 3 u x) * w x := by
  rw [kdvClassical_embed_fiveParam.1, kdvClassical_embed_fiveParam.2,
    kdvFiveParam_operator_commutator (-1) 1 4 (-6) (-3) hu hw x]
  ring

/-- Compatibility `u_t w = [L, P] w` for the classical GGKM Lax pair reproduces the KdV PDE
`u_t - 6 u u_x + u_{xxx} = 0`. -/
theorem kdvClassical_reproduces_pde {u u_t : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hlax : ∀ x (w : ℝ → ℝ), ContDiff ℝ 5 w →
      u_t x * w x = kdvClassicalL u (kdvClassicalP u w) x - kdvClassicalP u (kdvClassicalL u w) x)
    (x : ℝ) :
    u_t x - 6 * u x * deriv u x + iteratedDeriv 3 u x = 0 := by
  have h1 := hlax x (fun _ ↦ 1) contDiff_const
  rw [kdvClassicalL_comm_kdvClassicalP hu contDiff_const x] at h1
  linarith

/-- Non-vacuity witness for `kdvClassical_reproduces_pde`: the `TauCeti.kdvSoliton 1 (-6) 1 0`
slice at time `t` satisfies the GGKM Lax compatibility condition for all `C^5` test functions
and solves `u_t - 6 u u_x + u_{xxx} = 0`. -/
theorem kdvClassical_reproduces_pde_kdvSoliton (t x : ℝ) :
    let u := PaperLib.PDE.kdvSoliton 1 (-6) 1 0
    let u_t := fun s y ↦ 6 * u s y * deriv (u s) y - iteratedDeriv 3 (u s) y
    (∀ y (w : ℝ → ℝ), ContDiff ℝ 5 w →
      u_t t y * w y =
        kdvClassicalL (u t) (kdvClassicalP (u t) w) y -
        kdvClassicalP (u t) (kdvClassicalL (u t) w) y) ∧
      (u_t t x - 6 * u t x * deriv (u t) x + iteratedDeriv 3 (u t) x = 0) := by
  intro u u_t
  have hsol := PaperLib.PDE.isKdVSolution_kdvSoliton (β := 1) (α := -6) (κ := 1) (x₀ := 0)
    (by norm_num : (-6 : ℝ) ≠ 0)
  rw [PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def] at hsol
  have hu_cd : ContDiff ℝ 3 (u t) := hsol.2.1 t (Set.mem_univ t)
  have hlax : ∀ y (w : ℝ → ℝ), ContDiff ℝ 5 w →
      u_t t y * w y =
        kdvClassicalL (u t) (kdvClassicalP (u t) w) y -
        kdvClassicalP (u t) (kdvClassicalL (u t) w) y := by
    intro y w hw
    rw [kdvClassicalL_comm_kdvClassicalP hu_cd hw y]
  exact ⟨hlax, kdvClassical_reproduces_pde hu_cd hlax x⟩

/-! ### 2. KdV Hamiltonian and Variational Derivative -/

/-- KdV Hamiltonian functional `H[u] = ∫ (u^3 - (1/2) u u_{xx}) dx`. -/
def kdvPaperHamiltonian (u : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x)

/-- Unfolding formula for `kdvPaperHamiltonian`. -/
theorem kdvPaperHamiltonian_def (u : ℝ → ℝ) :
    kdvPaperHamiltonian u = ∫ x : ℝ, (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x) := by
  rfl

/-- Evaluation formula for `kdvPaperHamiltonian`. -/
@[simp]
theorem kdvPaperHamiltonian_apply (u : ℝ → ℝ) :
    kdvPaperHamiltonian u = ∫ x : ℝ, (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x) := by
  rfl

/-- On Schwartz space `𝓢(ℝ, ℝ)`, `kdvPaperHamiltonian` agrees with `SchwartzMap.kdvHamiltonian`
for `β = 1, α = -6` via integration by parts. -/
theorem kdvPaperHamiltonian_eq_kdvHamiltonian (f : 𝓢(ℝ, ℝ)) :
    kdvPaperHamiltonian f = SchwartzMap.kdvHamiltonian 1 (-6) f := by
  have hf1 : TauCeti.MemSobolevOneDim 1 (f : ℝ → ℝ) := memSobolevOneDim_of_schwartz 1 f
  have hfp1 : TauCeti.MemSobolevOneDim 1 (deriv (f : ℝ → ℝ)) :=
    (memSobolevOneDim_of_schwartz 2 f).deriv
  have hibp : (∫ x : ℝ, (f x * iteratedDeriv 2 (f : ℝ → ℝ) x)) =
      -(∫ x : ℝ, (deriv (f : ℝ → ℝ) x) ^ 2) := by
    have h := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul hf1 hfp1
    simpa only [iteratedDeriv_two_eq, sq] using h
  have hf_lp : MemLp (f : ℝ → ℝ) 2 volume := hf1.memLp
  have hfp_lp : MemLp (deriv (f : ℝ → ℝ)) 2 volume := hfp1.memLp
  have hf2_lp : MemLp (iteratedDeriv 2 (f : ℝ → ℝ)) 2 volume :=
    (memSobolevOneDim_of_schwartz 2 f).memLp_iteratedDeriv le_rfl
  have hf_sq_lp : MemLp (fun x : ℝ ↦ (f x) ^ 2) 2 volume := by
    simpa only [sq] using TauCeti.memLp_two_mul_of_bdd_memLp_two
      hf1.continuous.aestronglyMeasurable (hf1.bddAbove_range_abs le_rfl) hf_lp
  have hi3 : Integrable (fun x : ℝ ↦ (f x) ^ 3) volume := by
    have hfun : (fun x : ℝ ↦ (f x) ^ 3) = fun x ↦ (f x) ^ 2 * f x := funext fun x ↦ by ring
    rw [hfun]
    exact hf_sq_lp.integrable_mul hf_lp
  have hi_ff'' : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (f x * iteratedDeriv 2 (f : ℝ → ℝ) x))
      volume :=
    (hf_lp.integrable_mul hf2_lp).const_mul (1 / 2 : ℝ)
  have hi_f' : Integrable (fun x : ℝ ↦ ((1 : ℝ) / 2) * (deriv (f : ℝ → ℝ) x) ^ 2) volume := by
    have hfun : (fun x : ℝ ↦ ((1 : ℝ) / 2) * (deriv (f : ℝ → ℝ) x) ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * (deriv (f : ℝ → ℝ) x * deriv (f : ℝ → ℝ) x) :=
      funext fun x ↦ by ring
    rw [hfun]
    exact (hfp_lp.integrable_mul hfp_lp).const_mul (1 / 2 : ℝ)
  have hi_neg : Integrable (fun x : ℝ ↦ ((-6 : ℝ) / 6) * (f x) ^ 3) volume :=
    hi3.const_mul ((-6 : ℝ) / 6)
  have hsplit1 : (fun x : ℝ ↦ (f x) ^ 3 - (1 / 2 : ℝ) * f x * iteratedDeriv 2 (f : ℝ → ℝ) x) =
      fun x ↦ (f x) ^ 3 - (1 / 2 : ℝ) * (f x * iteratedDeriv 2 (f : ℝ → ℝ) x) :=
    funext fun x ↦ by ring
  have hd_eq : ∀ x : ℝ, ∂_{(1 : ℝ)} f x = deriv (f : ℝ → ℝ) x := fun x ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  rw [kdvPaperHamiltonian_apply, SchwartzMap.kdvHamiltonian_def, hsplit1,
    integral_sub (f := fun x ↦ (f x) ^ 3)
      (g := fun x ↦ (1 / 2 : ℝ) * (f x * iteratedDeriv 2 (f : ℝ → ℝ) x)) hi3 hi_ff'',
    integral_const_mul, hibp]
  simp_rw [hd_eq]
  rw [integral_sub (f := fun x ↦ ((1 : ℝ) / 2) * (deriv (f : ℝ → ℝ) x) ^ 2)
      (g := fun x ↦ ((-6 : ℝ) / 6) * (f x) ^ 3) hi_f' hi_neg,
    integral_const_mul, integral_const_mul]
  ring

/-- Fréchet variational derivative `δH/δu = 3 u^2 - u_{xx}` of `kdvPaperHamiltonian`. -/
def kdvHamiltonianVariation (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  3 * u x ^ 2 - iteratedDeriv 2 u x

/-- Function-extensionality formula for `kdvHamiltonianVariation`. -/
theorem kdvHamiltonianVariation_def (u : ℝ → ℝ) :
    kdvHamiltonianVariation u = fun x ↦ 3 * u x ^ 2 - iteratedDeriv 2 u x := by
  rfl

/-- Pointwise evaluation formula for `kdvHamiltonianVariation`. -/
@[simp]
theorem kdvHamiltonianVariation_apply (u : ℝ → ℝ) (x : ℝ) :
    kdvHamiltonianVariation u x = 3 * u x ^ 2 - iteratedDeriv 2 u x := by
  rfl

/-- Directional (Fréchet) derivative of `kdvPaperHamiltonian` along `φ ∈ 𝓢(ℝ, ℝ)` for
`u ∈ H^2(ℝ)`. -/
theorem hasDerivAt_kdvPaperHamiltonian {u : ℝ → ℝ} (hu : TauCeti.MemSobolevOneDim 2 u)
    (φ : 𝓢(ℝ, ℝ)) :
    HasDerivAt (fun s : ℝ ↦ kdvPaperHamiltonian (fun x ↦ u x + s * φ x))
      (∫ x : ℝ, kdvHamiltonianVariation u x * φ x) 0 := by
  have hu0 : MemLp u 2 volume := hu.memLp
  have hu2 : MemLp (iteratedDeriv 2 u) 2 volume := hu.memLp_iteratedDeriv le_rfl
  have hu_bdd : BddAbove (Set.range fun x : ℝ ↦ |u x|) :=
    hu.bddAbove_range_abs (by decide : 1 ≤ 2)
  have hu_sq_lp : MemLp (fun x ↦ u x ^ 2) 2 volume := by
    simpa only [sq] using
      TauCeti.memLp_two_mul_of_bdd_memLp_two hu.continuous.aestronglyMeasurable hu_bdd hu0
  have hφ_sob : TauCeti.MemSobolevOneDim 2 (φ : ℝ → ℝ) := memSobolevOneDim_of_schwartz 2 φ
  have hφ0 : MemLp (φ : ℝ → ℝ) 2 volume := hφ_sob.memLp
  have hφ2 : MemLp (iteratedDeriv 2 (φ : ℝ → ℝ)) 2 volume := hφ_sob.memLp_iteratedDeriv le_rfl
  have hφ_bdd : BddAbove (Set.range fun x : ℝ ↦ |φ x|) :=
    hφ_sob.bddAbove_range_abs (by decide : 1 ≤ 2)
  have hφ_sq_lp : MemLp (fun x ↦ (φ x) ^ 2) 2 volume := by
    simpa only [sq] using
      TauCeti.memLp_two_mul_of_bdd_memLp_two hφ_sob.continuous.aestronglyMeasurable hφ_bdd hφ0
  have hA : Integrable (fun x ↦ u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x) volume := by
    have h1 : Integrable (fun x ↦ u x ^ 3) volume := by
      have hfun : (fun x ↦ u x ^ 3) = fun x ↦ u x ^ 2 * u x := funext fun x ↦ by ring
      rw [hfun]; exact hu_sq_lp.integrable_mul hu0
    have h2 : Integrable (fun x ↦ (1 / 2) * u x * iteratedDeriv 2 u x) volume := by
      have hmul : Integrable (fun x ↦ (1 / 2 : ℝ) * (u x * iteratedDeriv 2 u x)) volume :=
        (hu0.integrable_mul hu2).const_mul (1 / 2 : ℝ)
      simpa only [mul_assoc] using hmul
    exact h1.sub h2
  have hB : Integrable (fun x ↦
      3 * u x ^ 2 * φ x -
        (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x)) volume := by
    have h1 : Integrable (fun x ↦ 3 * u x ^ 2 * φ x) volume := by
      have hmul : Integrable (fun x ↦ (3 : ℝ) * (u x ^ 2 * φ x)) volume :=
        (hu_sq_lp.integrable_mul hφ0).const_mul (3 : ℝ)
      simpa only [mul_assoc] using hmul
    have h2 : Integrable (fun x ↦
        (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x)) volume :=
      ((hu0.integrable_mul hφ2).add (hu2.integrable_mul hφ0)).const_mul (1 / 2 : ℝ)
    exact h1.sub h2
  have hC : Integrable (fun x ↦
      3 * u x * (φ x) ^ 2 - (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x)) volume := by
    have h1 : Integrable (fun x ↦ 3 * u x * (φ x) ^ 2) volume := by
      have hmul : Integrable (fun x ↦ (3 : ℝ) * (u x * (φ x) ^ 2)) volume :=
        (hu0.integrable_mul hφ_sq_lp).const_mul (3 : ℝ)
      simpa only [mul_assoc] using hmul
    have h2 : Integrable (fun x ↦ (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x)) volume :=
      (hφ0.integrable_mul hφ2).const_mul (1 / 2 : ℝ)
    exact h1.sub h2
  have hD : Integrable (fun x ↦ (φ x) ^ 3) volume := by
    have hfun : (fun x ↦ (φ x) ^ 3) = fun x ↦ (φ x) ^ 2 * φ x := funext fun x ↦ by ring
    rw [hfun]; exact hφ_sq_lp.integrable_mul hφ0
  have hpoly : ∀ s : ℝ,
      kdvPaperHamiltonian (fun x ↦ u x + s * φ x) =
        (∫ x, (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x)) +
        s * (∫ x, (3 * u x ^ 2 * φ x -
          (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x))) +
        s ^ 2 * (∫ x, (3 * u x * (φ x) ^ 2 -
          (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x))) +
        s ^ 3 * (∫ x, (φ x) ^ 3) := by
    intro s
    have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun y ↦ u y + s * φ y) x =
        iteratedDeriv 2 u x + s * iteratedDeriv 2 (φ : ℝ → ℝ) x := fun x ↦ by
      have huat : ContDiffAt ℝ (2 : ℕ) u x := (hu.contDiff.of_le (by decide)).contDiffAt
      have hφat : ContDiffAt ℝ (2 : ℕ) (φ : ℝ → ℝ) x :=
        ((φ.smooth (2 : ℕ∞)).of_le (by decide)).contDiffAt
      change iteratedDeriv 2 (u + fun y ↦ s * φ y) x = _
      rw [iteratedDeriv_add huat (contDiffAt_const.mul hφat), iteratedDeriv_const_mul_field]
    have hfun : (fun x : ℝ ↦ (u x + s * φ x) ^ 3 -
        (1 / 2) * (u x + s * φ x) * iteratedDeriv 2 (fun y ↦ u y + s * φ y) x) =
        fun x ↦ (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x) +
          s * (3 * u x ^ 2 * φ x -
            (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x)) +
          s ^ 2 * (3 * u x * (φ x) ^ 2 -
            (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x)) +
          s ^ 3 * (φ x) ^ 3 := by
      ext x; rw [hd2 x]; ring
    rw [kdvPaperHamiltonian_apply, hfun,
      integral_add (f := fun x ↦ (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x) +
          s * (3 * u x ^ 2 * φ x -
            (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x)) +
          s ^ 2 * (3 * u x * (φ x) ^ 2 -
            (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x)))
        (g := fun x ↦ s ^ 3 * (φ x) ^ 3)
        ((hA.add (hB.const_mul s)).add (hC.const_mul (s ^ 2))) (hD.const_mul (s ^ 3)),
      integral_add (f := fun x ↦ (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x) +
          s * (3 * u x ^ 2 * φ x -
            (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x)))
        (g := fun x ↦ s ^ 2 * (3 * u x * (φ x) ^ 2 -
          (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x)))
        (hA.add (hB.const_mul s)) (hC.const_mul (s ^ 2)),
      integral_add (f := fun x ↦ u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x)
        (g := fun x ↦ s * (3 * u x ^ 2 * φ x -
          (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x)))
        hA (hB.const_mul s),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hd_poly : HasDerivAt
      (fun s : ℝ ↦
        (∫ x, (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x)) +
        s * (∫ x, (3 * u x ^ 2 * φ x -
          (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x))) +
        s ^ 2 * (∫ x, (3 * u x * (φ x) ^ 2 -
          (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x))) +
        s ^ 3 * (∫ x, (φ x) ^ 3))
      (∫ x, (3 * u x ^ 2 * φ x -
        (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x))) 0 := by
    have h0 := hasDerivAt_const (0 : ℝ) (∫ x, (u x ^ 3 - (1 / 2) * u x * iteratedDeriv 2 u x))
    have h1 := (hasDerivAt_id (0 : ℝ)).mul_const
      (∫ x, (3 * u x ^ 2 * φ x -
        (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x)))
    have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (∫ x, (3 * u x * (φ x) ^ 2 - (1 / 2) * (φ x * iteratedDeriv 2 (φ : ℝ → ℝ) x))))
    have h3 := ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ x, (φ x) ^ 3))
    refine (((h0.add h1).add h2).add h3).congr_deriv ?_
    simp
  have hibp : (∫ x : ℝ, u x * iteratedDeriv 2 (φ : ℝ → ℝ) x) =
      ∫ x : ℝ, iteratedDeriv 2 u x * φ x := by
    have h1 := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul
      (hu.mono (by decide : 1 ≤ 2)) hφ_sob.deriv
    have h2 := TauCeti.integral_mul_deriv_eq_neg_integral_deriv_mul
      hu.deriv (hφ_sob.mono (by decide : 1 ≤ 2))
    have hlhs : (fun x : ℝ ↦ u x * iteratedDeriv 2 (φ : ℝ → ℝ) x) =
        fun x ↦ u x * deriv (deriv (φ : ℝ → ℝ)) x := by ext x; rw [iteratedDeriv_two_eq]
    have hrhs : (fun x : ℝ ↦ deriv (deriv u) x * φ x) =
        fun x ↦ iteratedDeriv 2 u x * φ x := by ext x; rw [← iteratedDeriv_two_eq]
    rw [hlhs, h1, h2, hrhs, neg_neg]
  have hint_eq :
      (∫ x : ℝ, (3 * u x ^ 2 * φ x -
        (1 / 2) * (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x))) =
      ∫ x : ℝ, kdvHamiltonianVariation u x * φ x := by
    have h3u2 : Integrable (fun x : ℝ ↦ 3 * u x ^ 2 * φ x) volume := by
      have hmul : Integrable (fun x : ℝ ↦ (3 : ℝ) * (u x ^ 2 * φ x)) volume :=
        (hu_sq_lp.integrable_mul hφ0).const_mul (3 : ℝ)
      simpa only [mul_assoc] using hmul
    have huf2 : Integrable (fun x : ℝ ↦ u x * iteratedDeriv 2 (φ : ℝ → ℝ) x) volume :=
      hu0.integrable_mul hφ2
    have hu2f : Integrable (fun x : ℝ ↦ iteratedDeriv 2 u x * φ x) volume :=
      hu2.integrable_mul hφ0
    have hsplit : (fun x : ℝ ↦ kdvHamiltonianVariation u x * φ x) =
        fun x ↦ 3 * u x ^ 2 * φ x - iteratedDeriv 2 u x * φ x := by
      ext x; simp [kdvHamiltonianVariation_apply]; ring
    rw [integral_sub (f := fun x ↦ 3 * u x ^ 2 * φ x)
        (g := fun x ↦ (1 / 2) *
          (u x * iteratedDeriv 2 (φ : ℝ → ℝ) x + iteratedDeriv 2 u x * φ x))
        h3u2 ((huf2.add hu2f).const_mul (1 / 2 : ℝ)),
      integral_const_mul,
      integral_add (f := fun x ↦ u x * iteratedDeriv 2 (φ : ℝ → ℝ) x)
        (g := fun x ↦ iteratedDeriv 2 u x * φ x) huf2 hu2f,
      hibp, hsplit,
      integral_sub (f := fun x ↦ 3 * u x ^ 2 * φ x)
        (g := fun x ↦ iteratedDeriv 2 u x * φ x) h3u2 hu2f]
    ring
  rw [← hint_eq]
  exact hd_poly.congr_of_eventuallyEq (Filter.Eventually.of_forall hpoly)

/-- Spatial derivative `Q(δH/δu) = ∂_x(3 u^2 - u_{xx}) = 6 u u_x - u_{xxx}` reproducing the
KdV evolution equation. -/
theorem deriv_kdvHamiltonianVariation {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x : ℝ) :
    deriv (kdvHamiltonianVariation u) x = 6 * u x * deriv u x - iteratedDeriv 3 u x := by
  have hu0 := hasDerivAt_of_contDiff_pos hu (by decide : 0 < 3) x
  have hu2 := hasDerivAt_iteratedDeriv_of_lt hu (by decide : 2 < 3) x
  have hd : HasDerivAt (fun y ↦ 3 * u y ^ 2 - iteratedDeriv 2 u y)
      (3 * (2 * u x ^ 1 * deriv u x) - iteratedDeriv (2 + 1) u x) x :=
    ((hu0.pow 2).const_mul 3).sub hu2
  have hfun : kdvHamiltonianVariation u = fun y ↦ 3 * u y ^ 2 - iteratedDeriv 2 u y := rfl
  rw [hfun, hd.deriv]
  ring

/-! ### 3. Five-Parameter Scaling Relations and Rescaled Uniqueness -/

/-- The 5-parameter scaling relation for `L = a ∂_x^2 + b u` and
`P = c ∂_x^3 + d u ∂_x + e u_x` under restricted evaluation on `u`. -/
def KDVFiveParamScaling (a b c d e : ℝ) : Prop :=
  a * e - c * b + b = 0 ∧ -b * d - 6 * b = 0 ∧ 3 * a * d + 2 * a * e - 6 * c * b = 0

/-- Equality form of `KDVFiveParamScaling`. -/
theorem kdvFiveParamScaling_def (a b c d e : ℝ) :
    KDVFiveParamScaling a b c d e =
      (a * e - c * b + b = 0 ∧ -b * d - 6 * b = 0 ∧ 3 * a * d + 2 * a * e - 6 * c * b = 0) := by
  rfl

/-- Logical equivalence unfolding `KDVFiveParamScaling`. -/
@[simp]
theorem kdvFiveParamScaling_iff {a b c d e : ℝ} :
    KDVFiveParamScaling a b c d e ↔
      a * e - c * b + b = 0 ∧ -b * d - 6 * b = 0 ∧ 3 * a * d + 2 * a * e - 6 * c * b = 0 :=
  Iff.rfl

/-- Both sign conventions `(a, b, c, d, e) = (-1, 1, 4, -6, -3)` and
`(1, -1, 4, -6, -3)` solve the 5-parameter scaling system. -/
theorem kdvFiveParamScaling_classical :
    KDVFiveParamScaling (-1) 1 4 (-6) (-3) ∧ KDVFiveParamScaling 1 (-1) 4 (-6) (-3) := by
  simp only [kdvFiveParamScaling_iff]
  norm_num

/-- Under `KDVFiveParamScaling a b c d e`, the 5-parameter operators
`L_5 w = a w_{xx} + b u w` and `P_5 w = c w_{xxx} + d u w_x + e u_x w` satisfy
`[L_5, P_5] u = b (6 u u_x - u_{xxx}) u`. -/
theorem kdvFiveParam_restricted_commutator {a b c d e : ℝ}
    (hscale : KDVFiveParamScaling a b c d e) {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    let L5 := fun w y ↦ a * iteratedDeriv 2 w y + b * u y * w y
    let P5 := fun w y ↦ c * iteratedDeriv 3 w y + d * u y * deriv w y + e * deriv u y * w y
    L5 (P5 u) x - P5 (L5 u) x = b * (6 * u x * deriv u x - iteratedDeriv 3 u x) * u x := by
  rcases hscale with ⟨h1, h2, h3⟩
  change kdvFiveParamL a b u (kdvFiveParamP c d e u u) x -
      kdvFiveParamP c d e u (kdvFiveParamL a b u u) x = _
  rw [kdvFiveParam_operator_commutator a b c d e (hu.of_le (by decide)) hu x]
  have hcomb :
      ((a * e - c * b) * iteratedDeriv 3 u x * u x - b * d * u x * deriv u x * u x +
        (a * d + 2 * a * e - 3 * c * b) * iteratedDeriv 2 u x * deriv u x +
        (2 * a * d - 3 * c * b) * deriv u x * iteratedDeriv 2 u x) -
      b * (6 * u x * deriv u x - iteratedDeriv 3 u x) * u x =
      (a * e - c * b + b) * (u x * iteratedDeriv 3 u x) +
      (-b * d - 6 * b) * (u x ^ 2 * deriv u x) +
      (3 * a * d + 2 * a * e - 6 * c * b) * (deriv u x * iteratedDeriv 2 u x) := by
    ring
  rw [h1, h2, h3] at hcomb
  simp only [zero_mul, add_zero] at hcomb
  linarith

/-- For the rescaled operator `L = ∂_x^2 - u` (`a = 1, b = -1`), operator compatibility
`[L, P] w = (u_{xxx} - 6 u u_x) w` for all `u ∈ C^3(ℝ)` and `w ∈ C^5(ℝ)` uniquely forces
`c = 4`, `d = -6`, and `e = -3`. -/
theorem kdvFiveParam_rescaled_unique {c d e : ℝ}
    (hcompat : ∀ (u w : ℝ → ℝ), ContDiff ℝ 3 u → ContDiff ℝ 5 w → ∀ x : ℝ,
      kdvFiveParamL 1 (-1) u (kdvFiveParamP c d e u w) x -
        kdvFiveParamP c d e u (kdvFiveParamL 1 (-1) u w) x =
      (iteratedDeriv 3 u x - 6 * u x * deriv u x) * w x) :
    c = 4 ∧ d = -6 ∧ e = -3 := by
  have hw1_cd : ContDiff ℝ 5 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hw1_d1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := deriv_const 0 1
  have hw1_d2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 := by
    rw [iteratedDeriv_two_eq]; simp
  have hu1_cd : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 3) := contDiff_id.pow 3
  have hu1_d1 : deriv (fun y : ℝ ↦ y ^ 3) = fun y ↦ 3 * y ^ 2 := by
    ext y; simp
  have hu1_d2 : iteratedDeriv 2 (fun y : ℝ ↦ y ^ 3) = fun y ↦ 6 * y := by
    rw [iteratedDeriv_two_eq, hu1_d1]
    ext y; simp; ring
  have hu1_d3 : iteratedDeriv 3 (fun y : ℝ ↦ y ^ 3) 0 = 6 := by
    rw [iteratedDeriv_succ, hu1_d2]; simp
  have heq1 := hcompat (fun y : ℝ ↦ y ^ 3) (fun _ : ℝ ↦ (1 : ℝ)) hu1_cd hw1_cd 0
  rw [kdvFiveParam_operator_commutator 1 (-1) c d e hu1_cd hw1_cd 0,
    hu1_d3, hw1_d1, hw1_d2] at heq1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    mul_one, add_zero] at heq1
  have hu2_cd : ContDiff ℝ 3 (fun y : ℝ ↦ y + 1) := contDiff_id.add contDiff_const
  have hu2_d1 : deriv (fun y : ℝ ↦ y + 1) = fun _ ↦ 1 :=
    funext fun y ↦ ((hasDerivAt_id y).add_const (1 : ℝ)).deriv
  have hu2_d2 : iteratedDeriv 2 (fun y : ℝ ↦ y + 1) = fun _ ↦ 0 := by
    rw [iteratedDeriv_two_eq, hu2_d1]; ext y; exact deriv_const y 1
  have hu2_d3 : iteratedDeriv 3 (fun y : ℝ ↦ y + 1) 0 = 0 := by
    rw [iteratedDeriv_succ, hu2_d2]; exact deriv_const 0 0
  have heq2 := hcompat (fun y : ℝ ↦ y + 1) (fun _ : ℝ ↦ (1 : ℝ)) hu2_cd hw1_cd 0
  rw [kdvFiveParam_operator_commutator 1 (-1) c d e hu2_cd hw1_cd 0,
    hu2_d1, hu2_d2, hu2_d3, hw1_d1, hw1_d2] at heq2
  simp only [zero_add, mul_zero, add_zero, mul_one, neg_mul, one_mul, sub_neg_eq_add] at heq2
  have hu3_cd : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 2) := contDiff_id.pow 2
  have hw3_cd : ContDiff ℝ 5 (fun y : ℝ ↦ y) := contDiff_id
  have hu3_d1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := by
    ext y; simp
  have hu3_d2 : iteratedDeriv 2 (fun y : ℝ ↦ y ^ 2) = fun _ ↦ 2 := by
    rw [iteratedDeriv_two_eq, hu3_d1]
    ext y; simp
  have hu3_d3 : iteratedDeriv 3 (fun y : ℝ ↦ y ^ 2) 0 = 0 := by
    rw [iteratedDeriv_succ, hu3_d2]; exact deriv_const 0 2
  have hw3_d1 : deriv (fun y : ℝ ↦ y) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hw3_d2 : iteratedDeriv 2 (fun y : ℝ ↦ y) 0 = 0 := by
    rw [iteratedDeriv_two_eq]
    have h : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 := funext fun y ↦ (hasDerivAt_id y).deriv
    rw [h]; exact deriv_const 0 1
  have heq3 := hcompat (fun y : ℝ ↦ y ^ 2) (fun y : ℝ ↦ y) hu3_cd hw3_cd 0
  rw [kdvFiveParam_operator_commutator 1 (-1) c d e hu3_cd hw3_cd 0,
    hu3_d1, hu3_d2, hu3_d3, hw3_d1, hw3_d2] at heq3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, mul_one] at heq3
  refine ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_2503_00645

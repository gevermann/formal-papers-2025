module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.StructuralAndDomination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Łukasiewicz Kernel Simplification, Hermite Polynomials, and Dyck Derivatives

This module formalizes the Łukasiewicz bridge kernel simplifications, Hermite polynomial
identities, Gaussian Gamma-series expansion, and Dyck walk derivative checks from Section 6 of
Pierre Nicodème, *Bounded Discrete Bridges* (`arXiv:2506.02982v3`), using only standard Lean axioms:

1. Implicit differentiation of the kernel equation `1 - z P(u(z)) = 0` and exact evaluations of
   the Lagrange factor `Q_1(u_1)` and `Q_1(v_1)` for Łukasiewicz walks (`c = 1`), including the
   sign correction to the paper's `Q_1(u_1)` formula, a Motzkin witness refuting the literal
   unsigned form, and the exact integrand ratio where the sign cancels.
2. The polynomials `Q_r(x)` governing `d^r/dx^r exp(-2 x^2) = Q_r(x) exp(-2 x^2)`, verification
   of all nine tabulated entries `r = 0, ..., 8`, the repaired identity
   `Q_r(x) = (-2)^r He_r(2 x)` via Mathlib's `Polynomial.hermite`, a disproof of the paper's
   claimed scaling `Q_i(x) = (-1)^i He_i(4 x)`, and the exact monic leading-term characterization
   of `He_n` correcting Remark 8's `Θ((4 x)^n)` scaling.
3. The half-integer negative Gamma identity and the Gaussian series expansion for `exp(-2 x^2)`.
4. Iterated derivatives of the probability Dyck Laurent polynomial `P(u) = (u + u⁻¹) / 2` at
   `u = 1` for orders `0` through `5` (and closed form for all orders `≥ 2`).
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators
open Polynomial Finset

/-! ### Section 1: Łukasiewicz Walk Kernel Simplification -/

/-- A directed walk is a Łukasiewicz walk if its only negative jump is `-1`, i.e. `c = 1`. -/
def DirectedWalk.IsLukasiewicz (W : DirectedWalk) : Prop :=
  W.c = 1

@[simp]
lemma DirectedWalk.isLukasiewicz_iff (W : DirectedWalk) :
    W.IsLukasiewicz ↔ W.c = 1 := by
  unfold DirectedWalk.IsLukasiewicz; rfl

/-- The Motzkin walk `P(u) = u⁻¹ + 1 + u` is a Łukasiewicz walk. -/
theorem motzkinWalk_isLukasiewicz : motzkinWalk.IsLukasiewicz := by
  rw [DirectedWalk.isLukasiewicz_iff]
  exact motzkinWalk_c

/-- The Dyck walk `P(u) = u⁻¹ + u` is a Łukasiewicz walk. -/
theorem dyckWalk_isLukasiewicz : dyckWalk.IsLukasiewicz := by
  rw [DirectedWalk.isLukasiewicz_iff]
  exact dyckWalk_c

/-- For a Łukasiewicz walk (`c = 1`), the kernel polynomial evaluates at `u ≠ 0` to
`u * (1 - z * P(u))`. -/
theorem DirectedWalk.kernelPoly_eval_lukasiewicz (W : DirectedWalk) (hL : W.IsLukasiewicz)
    (z : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (W.kernelPoly z).eval u = u * (1 - z * W.evalP u) := by
  rw [W.kernelPoly_eval_eq z hu, W.isLukasiewicz_iff.mp hL]
  simp

/-- Implicit differentiation of the kernel equation `1 - z P(u(z)) = 0` yields
`P'(u(z₀)) = -1 / (z₀² u'(z₀))`. -/
theorem derivP_eq_neg_inv_of_kernel_eq (W : DirectedWalk) {u : ℂ → ℂ} {z₀ u' : ℂ}
    (hz₀ : z₀ ≠ 0) (hu₀ : u z₀ ≠ 0) (hu' : u' ≠ 0)
    (hderiv : HasDerivAt u u' z₀)
    (hker : ∀ᶠ z in nhds z₀, 1 - z * W.evalP (u z) = 0) :
    W.derivP (u z₀) = -(1 / (z₀ ^ 2 * u')) := by
  have hker0 : 1 - z₀ * W.evalP (u z₀) = 0 := hker.self_of_nhds
  have hPu : HasDerivAt (fun z : ℂ => W.evalP (u z)) (W.derivP (u z₀) * u') z₀ :=
    (W.hasDerivAt_evalP hu₀).comp z₀ hderiv
  have hprod :
      HasDerivAt (fun z : ℂ => z * W.evalP (u z))
        (1 * W.evalP (u z₀) + z₀ * (W.derivP (u z₀) * u')) z₀ :=
    (hasDerivAt_id z₀).fun_mul hPu
  have hsub :
      HasDerivAt (fun z : ℂ => 1 - z * W.evalP (u z))
        (-(1 * W.evalP (u z₀) + z₀ * (W.derivP (u z₀) * u'))) z₀ :=
    hprod.const_sub 1
  have hzero : HasDerivAt (fun z : ℂ => 1 - z * W.evalP (u z)) 0 z₀ :=
    (hasDerivAt_const z₀ (0 : ℂ)).congr_of_eventuallyEq hker
  have heq : -(1 * W.evalP (u z₀) + z₀ * (W.derivP (u z₀) * u')) = 0 := hsub.unique hzero
  have hz2u : z₀ ^ 2 * u' ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz₀) hu'
  field_simp [hz2u]
  linear_combination -z₀ * heq + hker0

private lemma hasDerivAt_kernel_lhs (W : DirectedWalk) (z : ℂ) {u₀ : ℂ} (hu₀ : u₀ ≠ 0) :
    HasDerivAt (fun u : ℂ => u * (1 - z * W.evalP u))
      ((1 - z * W.evalP u₀) - z * u₀ * W.derivP u₀) u₀ := by
  have h1 : HasDerivAt (fun u : ℂ => 1 - z * W.evalP u) (-(z * W.derivP u₀)) u₀ :=
    ((W.hasDerivAt_evalP hu₀).const_mul z).const_sub 1
  have h2 := (hasDerivAt_id' u₀).fun_mul h1
  convert h2 using 1
  ring

private lemma prod_sub_eq_mul_lagrangeQ {d : ℕ} (v : Fin d → ℂ) (k₀ : Fin d) (u : ℂ) :
    (∏ k : Fin d, (u - v k)) = (u - v k₀) * (lagrangeQ v k₀).eval u := by
  rw [lagrangeQ_eval, ← Finset.mul_prod_erase Finset.univ (fun k => u - v k) (Finset.mem_univ k₀)]

private lemma weight_d_ne_zero_complex (W : DirectedWalk) : (W.weight W.d : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt W.weight_d_pos)

/-- Repaired evaluation of the Lagrange factor `Q_1(u_1)` for a Łukasiewicz kernel factorization:
`Q_1(u_1) = -(1 / (p_d z²)) * (u_1 / (u_1' (u_1 - v_1)))`. -/
theorem lukasiewicz_Q1_eval_u1 (W : DirectedWalk) {z u₁ u₁' : ℂ} {v : Fin W.d → ℂ} (k₀ : Fin W.d)
    (hz : z ≠ 0) (hu₁ : u₁ ≠ 0) (hne : u₁ ≠ v k₀) (hu₁' : u₁' ≠ 0)
    (hfac : ∀ u : ℂ, u ≠ 0 →
      u * (1 - z * W.evalP u) =
        -(W.weight W.d : ℂ) * z * (u - u₁) * ∏ k : Fin W.d, (u - v k))
    (hker : 1 - z * W.evalP u₁ = 0)
    (hderivP : W.derivP u₁ = -(1 / (z ^ 2 * u₁'))) :
    (lagrangeQ v k₀).eval u₁ =
      -(1 / ((W.weight W.d : ℂ) * z ^ 2)) * (u₁ / (u₁' * (u₁ - v k₀))) := by
  have hev : (fun u : ℂ => u * (1 - z * W.evalP u)) =ᶠ[nhds u₁]
      (fun u : ℂ =>
        (u - u₁) * (-(W.weight W.d : ℂ) * z * (u - v k₀) * (lagrangeQ v k₀).eval u)) := by
    filter_upwards [isOpen_ne.mem_nhds hu₁] with u hu
    rw [hfac u hu, prod_sub_eq_mul_lagrangeQ v k₀ u]
    ring
  have hpoly : HasDerivAt
      (fun u : ℂ => -(W.weight W.d : ℂ) * z * (u - v k₀) * (lagrangeQ v k₀).eval u)
      ((-(W.weight W.d : ℂ) * z * 1) * (lagrangeQ v k₀).eval u₁ +
        (-(W.weight W.d : ℂ) * z * (u₁ - v k₀)) *
          (Polynomial.derivative (lagrangeQ v k₀)).eval u₁) u₁ := by
    have ha : HasDerivAt (fun u : ℂ => -(W.weight W.d : ℂ) * z * (u - v k₀))
        (-(W.weight W.d : ℂ) * z * 1) u₁ :=
      ((hasDerivAt_id' u₁).sub_const (v k₀)).const_mul (-(W.weight W.d : ℂ) * z)
    exact ha.fun_mul ((lagrangeQ v k₀).hasDerivAt u₁)
  have hrhs : HasDerivAt
      (fun u : ℂ =>
        (u - u₁) * (-(W.weight W.d : ℂ) * z * (u - v k₀) * (lagrangeQ v k₀).eval u))
      (-(W.weight W.d : ℂ) * z * (u₁ - v k₀) * (lagrangeQ v k₀).eval u₁) u₁ := by
    have hmul := ((hasDerivAt_id' u₁).sub_const u₁).fun_mul hpoly
    convert hmul using 1
    ring
  have hlhs := (hasDerivAt_kernel_lhs W z hu₁).congr_of_eventuallyEq hev.symm
  have heq : -(W.weight W.d : ℂ) * z * (u₁ - v k₀) * (lagrangeQ v k₀).eval u₁ =
      (1 - z * W.evalP u₁) - z * u₁ * W.derivP u₁ := hrhs.unique hlhs
  rw [hker, hderivP] at heq
  have hwd : (W.weight W.d : ℂ) ≠ 0 := weight_d_ne_zero_complex W
  have hdiff : u₁ - v k₀ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hwd, hz, hu₁', hdiff] at heq ⊢
  linear_combination -heq

/-- Symmetric evaluation of the Lagrange factor `Q_1(v_1)` at `v_1 = v k₀`:
`Q_1(v_1) = (1 / (p_d z²)) * (v_1 / (v_1' (u_1 - v_1)))`. -/
theorem lukasiewicz_Q1_eval_v1 (W : DirectedWalk) {z u₁ v₁' : ℂ} {v : Fin W.d → ℂ} (k₀ : Fin W.d)
    (hz : z ≠ 0) (hv₁ : v k₀ ≠ 0) (hne : u₁ ≠ v k₀) (hv₁' : v₁' ≠ 0)
    (hfac : ∀ u : ℂ, u ≠ 0 →
      u * (1 - z * W.evalP u) =
        -(W.weight W.d : ℂ) * z * (u - u₁) * ∏ k : Fin W.d, (u - v k))
    (hker : 1 - z * W.evalP (v k₀) = 0)
    (hderivP : W.derivP (v k₀) = -(1 / (z ^ 2 * v₁'))) :
    (lagrangeQ v k₀).eval (v k₀) =
      (1 / ((W.weight W.d : ℂ) * z ^ 2)) * (v k₀ / (v₁' * (u₁ - v k₀))) := by
  have hev : (fun u : ℂ => u * (1 - z * W.evalP u)) =ᶠ[nhds (v k₀)]
      (fun u : ℂ =>
        (u - v k₀) * (-(W.weight W.d : ℂ) * z * (u - u₁) * (lagrangeQ v k₀).eval u)) := by
    filter_upwards [isOpen_ne.mem_nhds hv₁] with u hu
    rw [hfac u hu, prod_sub_eq_mul_lagrangeQ v k₀ u]
    ring
  have hpoly : HasDerivAt
      (fun u : ℂ => -(W.weight W.d : ℂ) * z * (u - u₁) * (lagrangeQ v k₀).eval u)
      ((-(W.weight W.d : ℂ) * z * 1) * (lagrangeQ v k₀).eval (v k₀) +
        (-(W.weight W.d : ℂ) * z * (v k₀ - u₁)) *
          (Polynomial.derivative (lagrangeQ v k₀)).eval (v k₀)) (v k₀) := by
    have ha : HasDerivAt (fun u : ℂ => -(W.weight W.d : ℂ) * z * (u - u₁))
        (-(W.weight W.d : ℂ) * z * 1) (v k₀) :=
      ((hasDerivAt_id' (v k₀)).sub_const u₁).const_mul (-(W.weight W.d : ℂ) * z)
    exact ha.fun_mul ((lagrangeQ v k₀).hasDerivAt (v k₀))
  have hrhs : HasDerivAt
      (fun u : ℂ =>
        (u - v k₀) * (-(W.weight W.d : ℂ) * z * (u - u₁) * (lagrangeQ v k₀).eval u))
      (-(W.weight W.d : ℂ) * z * (v k₀ - u₁) * (lagrangeQ v k₀).eval (v k₀)) (v k₀) := by
    have hmul := ((hasDerivAt_id' (v k₀)).sub_const (v k₀)).fun_mul hpoly
    convert hmul using 1
    ring
  have hlhs := (hasDerivAt_kernel_lhs W z hv₁).congr_of_eventuallyEq hev.symm
  have heq : -(W.weight W.d : ℂ) * z * (v k₀ - u₁) * (lagrangeQ v k₀).eval (v k₀) =
      (1 - z * W.evalP (v k₀)) - z * v k₀ * W.derivP (v k₀) := hrhs.unique hlhs
  rw [hker, hderivP] at heq
  have hwd : (W.weight W.d : ℂ) ≠ 0 := weight_d_ne_zero_complex W
  have hdiff : u₁ - v k₀ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hwd, hz, hv₁', hdiff] at heq ⊢
  linear_combination heq

/-- Exact Łukasiewicz integrand ratio: the missing sign in `Q_1(u_1)` cancels in the quotient
`(Q_1(u_1) / Q_1(v_1)) * (u_1' / v_1) = -(v_1' u_1) / v_1²`. -/
theorem lukasiewicz_integrand_ratio (W : DirectedWalk) {z u₁ u₁' v₁' : ℂ} {v : Fin W.d → ℂ}
    (k₀ : Fin W.d) (hz : z ≠ 0) (hu₁ : u₁ ≠ 0) (hv₁ : v k₀ ≠ 0) (hne : u₁ ≠ v k₀)
    (hu₁' : u₁' ≠ 0) (hv₁' : v₁' ≠ 0)
    (hfac : ∀ u : ℂ, u ≠ 0 →
      u * (1 - z * W.evalP u) =
        -(W.weight W.d : ℂ) * z * (u - u₁) * ∏ k : Fin W.d, (u - v k))
    (hker_u : 1 - z * W.evalP u₁ = 0)
    (hker_v : 1 - z * W.evalP (v k₀) = 0)
    (hderivP_u : W.derivP u₁ = -(1 / (z ^ 2 * u₁')))
    (hderivP_v : W.derivP (v k₀) = -(1 / (z ^ 2 * v₁'))) :
    ((lagrangeQ v k₀).eval u₁ / (lagrangeQ v k₀).eval (v k₀)) * (u₁' / v k₀) =
      -(v₁' * u₁) / (v k₀) ^ 2 := by
  have hQu := lukasiewicz_Q1_eval_u1 W k₀ hz hu₁ hne hu₁' hfac hker_u hderivP_u
  have hQv := lukasiewicz_Q1_eval_v1 W k₀ hz hv₁ hne hv₁' hfac hker_v hderivP_v
  rw [hQu, hQv]
  have hwd : (W.weight W.d : ℂ) ≠ 0 := weight_d_ne_zero_complex W
  have hdiff : u₁ - v k₀ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hwd, hz, hv₁, hu₁', hv₁', hdiff]

private lemma sqrt_five_sq_complex : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

private lemma sqrt_five_ne_zero_complex : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)))

/-- Sign-discrepancy witness on `motzkinWalk` (`c = 1`, `d = 1`, `p_1 = 1`) at `z = 1/4`:
with the genuine holomorphic small root `u(z) = (1 - z - √(1 - 2 z - 3 z²)) / (2 z)`,
`Q_1(u_1) = 1` whereas the literal unsigned right-hand side evaluates to `-1 ≠ 1`. -/
theorem eq_Qu1_literal_sign_false_motzkin :
    ∃ (z u₁ u₁' : ℂ) (v : Fin motzkinWalk.d → ℂ) (k₀ : Fin motzkinWalk.d) (u : ℂ → ℂ),
      motzkinWalk.IsLukasiewicz ∧
      z ≠ 0 ∧ u₁ ≠ 0 ∧ u₁ ≠ v k₀ ∧ u₁' ≠ 0 ∧
      u z = u₁ ∧ HasDerivAt u u₁' z ∧
      (∀ᶠ w in nhds z, 1 - w * motzkinWalk.evalP (u w) = 0) ∧
      (∀ w : ℂ, w ≠ 0 →
        w * (1 - z * motzkinWalk.evalP w) =
          -(motzkinWalk.weight motzkinWalk.d : ℂ) * z * (w - u₁) *
            ∏ k : Fin motzkinWalk.d, (w - v k)) ∧
      1 - z * motzkinWalk.evalP u₁ = 0 ∧
      motzkinWalk.derivP u₁ = -(1 / (z ^ 2 * u₁')) ∧
      (lagrangeQ v k₀).eval u₁ = 1 ∧
      (1 / ((motzkinWalk.weight motzkinWalk.d : ℂ) * z ^ 2)) * (u₁ / (u₁' * (u₁ - v k₀))) = -1 ∧
      (lagrangeQ v k₀).eval u₁ ≠
        (1 / ((motzkinWalk.weight motzkinWalk.d : ℂ) * z ^ 2)) *
          (u₁ / (u₁' * (u₁ - v k₀))) := by
  let z : ℂ := (1 / 4 : ℂ)
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  let u₁ : ℂ := (3 - s5) / 2
  let v₁ : ℂ := (3 + s5) / 2
  let u₁' : ℂ := u₁ / (z ^ 2 * (v₁ - u₁))
  let v : Fin motzkinWalk.d → ℂ := fun _ => v₁
  let k₀ : Fin motzkinWalk.d := ⟨0, motzkinWalk.hd⟩
  let q : ℂ → ℂ := fun w => 1 - 2 * w - 3 * w ^ 2
  let r : ℂ → ℂ := fun w => Complex.exp ((1 / 2 : ℂ) * Complex.log (q w))
  let u : ℂ → ℂ := fun w => (1 - w - r w) / (2 * w)
  have hs5_sq : s5 ^ 2 = 5 := sqrt_five_sq_complex
  have hs5_ne : s5 ≠ 0 := sqrt_five_ne_zero_complex
  have hz_ne : z ≠ 0 := by norm_num [z]
  have hdiff : v₁ - u₁ = s5 := by dsimp [u₁, v₁]; ring
  have hu₁v₁ : u₁ * v₁ = 1 := by
    dsimp [u₁, v₁]
    linear_combination -(1 / 4 : ℂ) * hs5_sq
  have hu₁_ne : u₁ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hu₁v₁
    exact zero_ne_one hu₁v₁
  have hne : u₁ ≠ v k₀ := by
    intro h
    have : v₁ - u₁ = 0 := by dsimp [v] at h; rw [← h]; ring
    rw [hdiff] at this
    exact hs5_ne this
  have hu₁'_ne : u₁' ≠ 0 := by
    dsimp [u₁']
    rw [hdiff]
    exact div_ne_zero hu₁_ne (mul_ne_zero (pow_ne_zero 2 hz_ne) hs5_ne)
  have hqz : q z = (5 / 16 : ℂ) := by dsimp [q, z]; ring
  have hq_slit : q z ∈ Complex.slitPlane := by
    rw [hqz, Complex.mem_slitPlane_iff]
    left
    norm_num
  have hrz : r z = s5 / 4 := by
    dsimp [r]
    rw [hqz, show (5 / 16 : ℂ) = ((5 / 16 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 5 / 16)]
    have hmul : (1 / 2 : ℂ) * ((Real.log (5 / 16) : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * Real.log (5 / 16) : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, ← Complex.ofReal_exp]
    have hreal : Real.exp ((1 / 2 : ℝ) * Real.log (5 / 16)) = Real.sqrt 5 / 4 := by
      have hpos : (0 : ℝ) < 5 / 16 := by norm_num
      have h1 : Real.exp ((1 / 2 : ℝ) * Real.log (5 / 16)) = Real.sqrt (5 / 16) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
      rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hreal]
    push_cast
    rfl
  have huz : u z = u₁ := by
    dsimp [u, u₁]
    rw [hrz]
    dsimp [z]
    ring
  have hr_sq : ∀ᶠ w in nhds z, (r w) ^ 2 = q w := by
    have hcont : ContinuousAt q z := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hq_slit)] with w hw
    have hq0 : q w ≠ 0 := Complex.slitPlane_ne_zero hw
    dsimp [r]
    rw [sq, ← Complex.exp_add]
    have hadd : (1 / 2 : ℂ) * Complex.log (q w) + (1 / 2 : ℂ) * Complex.log (q w) =
        Complex.log (q w) := by ring
    rw [hadd, Complex.exp_log hq0]
  have hu_deriv : HasDerivAt u u₁' z := by
    have hq_deriv : HasDerivAt q (-2 - 6 * z) z := by
      have h1 : HasDerivAt (fun w : ℂ => 1 - 2 * w) (-2) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub 1
      have h2 : HasDerivAt (fun w : ℂ => 3 * w ^ 2) (3 * (2 * z ^ 1)) z := by
        simpa using (hasDerivAt_pow 2 z).const_mul (3 : ℂ)
      convert h1.fun_sub h2 using 1
      ring
    have hlog : HasDerivAt (fun w => Complex.log (q w)) ((-2 - 6 * z) / q z) z :=
      hq_deriv.clog hq_slit
    have hr_deriv : HasDerivAt r (r z * ((1 / 2 : ℂ) * ((-2 - 6 * z) / q z))) z :=
      (hlog.const_mul (1 / 2 : ℂ)).cexp
    have hnum : HasDerivAt (fun w : ℂ => 1 - w - r w)
        (-1 - r z * ((1 / 2 : ℂ) * ((-2 - 6 * z) / q z))) z := by
      have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub 1
      exact h1.fun_sub hr_deriv
    have hden : HasDerivAt (fun w : ℂ => 2 * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    have hdiv := hnum.fun_div hden (by norm_num [z] : (2 : ℂ) * z ≠ 0)
    convert hdiv using 1
    rw [hrz, hqz]
    dsimp [u₁', u₁, v₁, z]
    field_simp [hs5_ne]
    linear_combination -768 * hs5_sq
  have hker_ev : ∀ᶠ w in nhds z, 1 - w * motzkinWalk.evalP (u w) = 0 := by
    have hne0 : ∀ᶠ w in nhds z, w ≠ 0 := isOpen_ne.mem_nhds hz_ne
    have hcont_u : ContinuousAt u z := hu_deriv.continuousAt
    have hu_ne0 : ∀ᶠ w in nhds z, u w ≠ 0 := by
      have : u z ≠ 0 := by rwa [huz]
      exact hcont_u.preimage_mem_nhds (isOpen_ne.mem_nhds this)
    filter_upwards [hr_sq, hne0, hu_ne0] with w hrw hw0 huw
    rw [motzkinWalk_evalP]
    have hquad : w * (u w) ^ 2 + (w - 1) * u w + w = 0 := by
      dsimp [u]
      have h2w : (2 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw0
      field_simp [h2w]
      have hqw : (r w) ^ 2 = 1 - 2 * w - 3 * w ^ 2 := hrw
      linear_combination hqw
    field_simp [huw]
    linear_combination -hquad
  have hker_u₁ : 1 - z * motzkinWalk.evalP u₁ = 0 := by
    have := hker_ev.self_of_nhds
    rwa [huz] at this
  have hderivP : motzkinWalk.derivP u₁ = -(1 / (z ^ 2 * u₁')) := by
    have := derivP_eq_neg_inv_of_kernel_eq motzkinWalk hz_ne (by rwa [huz]) hu₁'_ne
      hu_deriv hker_ev
    rwa [huz] at this
  have hwd_one : (motzkinWalk.weight motzkinWalk.d : ℂ) = 1 := by
    rw [motzkinWalk_d, motzkinWalk_weight]
    norm_num
  have hfac : ∀ w : ℂ, w ≠ 0 →
      w * (1 - z * motzkinWalk.evalP w) =
        -(motzkinWalk.weight motzkinWalk.d : ℂ) * z * (w - u₁) *
          ∏ k : Fin motzkinWalk.d, (w - v k) := by
    intro w hw
    rw [motzkinWalk_evalP, hwd_one]
    have hprod : (∏ k : Fin motzkinWalk.d, (w - v k)) = w - v₁ := by
      have hd1 : motzkinWalk.d = 1 := motzkinWalk_d
      have hsub : Subsingleton (Fin motzkinWalk.d) := by
        rw [hd1]; infer_instance
      have huniv : (Finset.univ : Finset (Fin motzkinWalk.d)) = {k₀} := by
        ext k
        simp [Subsingleton.elim k k₀]
      rw [huniv, Finset.prod_singleton]
    rw [hprod]
    dsimp [u₁, v₁, z]
    field_simp [hw]
    linear_combination -hs5_sq
  have hQ1 : (lagrangeQ v k₀).eval u₁ = 1 := by
    rw [lagrangeQ_eval]
    have hd1 : motzkinWalk.d = 1 := motzkinWalk_d
    have hsub : Subsingleton (Fin motzkinWalk.d) := by
      rw [hd1]; infer_instance
    have herase : (Finset.univ : Finset (Fin motzkinWalk.d)).erase k₀ = ∅ := by
      ext k
      simp [Subsingleton.elim k k₀]
    rw [herase, Finset.prod_empty]
  have hrhs : (1 / ((motzkinWalk.weight motzkinWalk.d : ℂ) * z ^ 2)) *
      (u₁ / (u₁' * (u₁ - v k₀))) = -1 := by
    rw [hwd_one]
    dsimp [v, u₁']
    have hdiff_ne : v₁ - u₁ ≠ 0 := by rw [hdiff]; exact hs5_ne
    have hdiff'_ne : u₁ - v₁ ≠ 0 := by
      intro h; apply hdiff_ne; linear_combination -h
    field_simp [hz_ne, hu₁_ne, hdiff_ne, hdiff'_ne]
    ring
  refine ⟨z, u₁, u₁', v, k₀, u, motzkinWalk_isLukasiewicz, hz_ne, hu₁_ne, hne, hu₁'_ne, huz,
    hu_deriv, hker_ev, hfac, hker_u₁, hderivP, hQ1, hrhs, ?_⟩
  rw [hQ1, hrhs]
  norm_num

/-! ### Section 2: Hermite Polynomials and Iterated Derivatives of `exp (-2 x^2)` -/

/-- The polynomial sequence `Q_r(x)` defined by `Q_0(x) = 1` and
`Q_{r+1}(x) = -4 x Q_r(x) + Q_r'(x)`, satisfying
`d^r/dx^r exp(-2 x^2) = Q_r(x) exp(-2 x^2)`. -/
noncomputable def hermiteQ : ℕ → Polynomial ℝ
  | 0 => 1
  | r + 1 => -4 * Polynomial.X * hermiteQ r + Polynomial.derivative (hermiteQ r)

@[simp]
lemma hermiteQ_zero : hermiteQ 0 = 1 := by
  unfold hermiteQ; rfl

@[simp]
lemma hermiteQ_succ (r : ℕ) :
    hermiteQ (r + 1) = -4 * Polynomial.X * hermiteQ r + Polynomial.derivative (hermiteQ r) := by
  rfl

/-- Iterated derivative identity:
`d^r/dx^r exp(-2 x^2) = Q_r(x) exp(-2 x^2)` for all `r : ℕ` and `x : ℝ`. -/
theorem iteratedDeriv_exp_neg_two_sq (r : ℕ) (x : ℝ) :
    iteratedDeriv r (fun t : ℝ => Real.exp (-2 * t ^ 2)) x =
      (hermiteQ r).eval x * Real.exp (-2 * x ^ 2) := by
  induction r generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t : ℝ => Real.exp (-2 * t ^ 2)) =
        fun t : ℝ => (hermiteQ r).eval t * Real.exp (-2 * t ^ 2) := funext ih
    rw [hfun]
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-2 * t ^ 2))
        (Real.exp (-2 * x ^ 2) * (-4 * x)) x := by
      have hsq : HasDerivAt (fun t : ℝ => -2 * t ^ 2) (-4 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (-2 : ℝ) using 1
        ring
      exact hsq.exp
    have hmul := ((hermiteQ r).hasDerivAt x).fun_mul hexp
    rw [hmul.deriv, hermiteQ_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    ring

/-- Table entry `r = 0`: `Q_0(x) = 1`. -/
theorem hermiteQ_table_0 : hermiteQ 0 = 1 := hermiteQ_zero

/-- Table entry `r = 1`: `Q_1(x) = -4 x`. -/
theorem hermiteQ_table_1 : hermiteQ 1 = -4 * Polynomial.X := by
  rw [hermiteQ_succ, hermiteQ_table_0, Polynomial.derivative_one]
  ring

/-- Table entry `r = 2`: `Q_2(x) = 16 x^2 - 4`. -/
theorem hermiteQ_table_2 : hermiteQ 2 = 16 * Polynomial.X ^ 2 - 4 := by
  rw [hermiteQ_succ, hermiteQ_table_1]
  simp [Polynomial.derivative_mul]
  ring

/-- Table entry `r = 3`: `Q_3(x) = -64 x^3 + 48 x`. -/
theorem hermiteQ_table_3 : hermiteQ 3 = -64 * Polynomial.X ^ 3 + 48 * Polynomial.X := by
  rw [hermiteQ_succ, hermiteQ_table_2]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring

/-- Table entry `r = 4`: `Q_4(x) = 256 x^4 - 384 x^2 + 48`. -/
theorem hermiteQ_table_4 :
    hermiteQ 4 = 256 * Polynomial.X ^ 4 - 384 * Polynomial.X ^ 2 + 48 := by
  rw [hermiteQ_succ, hermiteQ_table_3]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring

/-- Table entry `r = 5`: `Q_5(x) = -1024 x^5 + 2560 x^3 - 960 x`. -/
theorem hermiteQ_table_5 :
    hermiteQ 5 = -1024 * Polynomial.X ^ 5 + 2560 * Polynomial.X ^ 3 - 960 * Polynomial.X := by
  rw [hermiteQ_succ, hermiteQ_table_4]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring

/-- Table entry `r = 6`: `Q_6(x) = 4096 x^6 - 15360 x^4 + 11520 x^2 - 960`. -/
theorem hermiteQ_table_6 :
    hermiteQ 6 =
      4096 * Polynomial.X ^ 6 - 15360 * Polynomial.X ^ 4 + 11520 * Polynomial.X ^ 2 - 960 := by
  rw [hermiteQ_succ, hermiteQ_table_5]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring

/-- Table entry `r = 7`: `Q_7(x) = -16384 x^7 + 86016 x^5 - 107520 x^3 + 26880 x`. -/
theorem hermiteQ_table_7 :
    hermiteQ 7 =
      -16384 * Polynomial.X ^ 7 + 86016 * Polynomial.X ^ 5 - 107520 * Polynomial.X ^ 3 +
        26880 * Polynomial.X := by
  rw [hermiteQ_succ, hermiteQ_table_6]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring

/-- Table entry `r = 8`:
`Q_8(x) = 65536 x^8 - 458752 x^6 + 860160 x^4 - 430080 x^2 + 26880`. -/
theorem hermiteQ_table_8 :
    hermiteQ 8 =
      65536 * Polynomial.X ^ 8 - 458752 * Polynomial.X ^ 6 + 860160 * Polynomial.X ^ 4 -
        430080 * Polynomial.X ^ 2 + 26880 := by
  rw [hermiteQ_succ, hermiteQ_table_7]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring

/-- Polynomial-level identification of `Q_r` with Mathlib's probabilists' Hermite polynomial:
`Q_r(X) = (-2)^r He_r(2 X)`. -/
theorem hermiteQ_eq_comp_hermite (r : ℕ) :
    hermiteQ r =
      Polynomial.C ((-2 : ℝ) ^ r) *
        ((Polynomial.hermite r).map (algebraMap ℤ ℝ)).comp (2 * Polynomial.X) := by
  induction r with
  | zero =>
    simp [Polynomial.hermite_zero]
  | succ r ih =>
    rw [hermiteQ_succ, ih, Polynomial.hermite_succ]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.sub_comp,
      Polynomial.mul_comp, Polynomial.X_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_ofNat, Polynomial.derivative_X, zero_mul, zero_add, mul_one,
      Polynomial.derivative_comp, Polynomial.derivative_map]
    rw [pow_succ, map_mul, map_neg, map_ofNat]
    ring

/-- Repaired Hermite scaling identity:
`Q_r(x) = (-2)^r He_r(2 x)` for every `r : ℕ` and `x : ℝ`. -/
theorem hermiteQ_eval_eq (r : ℕ) (x : ℝ) :
    (hermiteQ r).eval x = (-2 : ℝ) ^ r * Polynomial.aeval (2 * x) (Polynomial.hermite r) := by
  rw [hermiteQ_eq_comp_hermite]
  simp [Polynomial.eval_comp, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- Disproof of the paper's claimed scaling `Q_i(x) = (-1)^i He_i(4 x)`: at `i = 2, x = 0`,
`Q_2(0) = -4` whereas `(-1)^2 He_2(0) = -1`. -/
theorem hermiteQ_paper_scaling_false :
    ¬ (∀ i : ℕ, ∀ x : ℝ,
      (hermiteQ i).eval x = (-1 : ℝ) ^ i * Polynomial.aeval (4 * x) (Polynomial.hermite i)) := by
  intro h
  have h2 := h 2 0
  have hQ2 : (hermiteQ 2).eval 0 = -4 := by
    rw [hermiteQ_table_2]
    norm_num
  have hHe2 : Polynomial.aeval (0 : ℝ) (Polynomial.hermite 2) = -1 := by
    rw [Polynomial.hermite_succ, Polynomial.hermite_one, Polynomial.derivative_X]
    simp
  rw [hQ2, mul_zero, hHe2] at h2
  norm_num at h2

/-- Probabilists' Hermite polynomials `He_n` are monic of degree `n` (`leadingCoeff = 1`). -/
theorem hermite_monic_and_natDegree (n : ℕ) :
    (Polynomial.hermite n).Monic ∧ (Polynomial.hermite n).natDegree = n :=
  ⟨Polynomial.hermite_monic n, Polynomial.natDegree_hermite⟩

/-- For every `n ≥ 1`, the leading coefficient of `He_n` is `1 ≠ 4^n`. -/
theorem hermite_leadingCoeff_ne_four_pow {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.hermite n).leadingCoeff ≠ (4 : ℤ) ^ n := by
  rw [Polynomial.leadingCoeff_hermite]
  have hge : (4 : ℤ) ≤ (4 : ℤ) ^ n := by
    calc (4 : ℤ) = (4 : ℤ) ^ 1 := by ring
      _ ≤ (4 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  omega

private lemma derivative_hermite_eq (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero =>
    rw [Polynomial.hermite_one, Polynomial.hermite_zero, Polynomial.derivative_X]
    simp
  | succ k ih =>
    rw [Polynomial.hermite_succ (k + 1), Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add]
    have hsucc : Polynomial.hermite (k + 1) =
        Polynomial.X * Polynomial.hermite k - Polynomial.derivative (Polynomial.hermite k) :=
      Polynomial.hermite_succ k
    rw [hsucc]
    push_cast
    ring

private lemma hermite_three_term_eval (y : ℝ) (n : ℕ) :
    Polynomial.aeval y (Polynomial.hermite (n + 2)) =
      y * Polynomial.aeval y (Polynomial.hermite (n + 1)) -
        ((n + 1 : ℕ) : ℝ) * Polynomial.aeval y (Polynomial.hermite n) := by
  have hpoly : Polynomial.hermite (n + 2) =
      Polynomial.X * Polynomial.hermite (n + 1) -
        ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
    rw [Polynomial.hermite_succ (n + 1), derivative_hermite_eq n]
  have heval := congrArg (Polynomial.aeval y) hpoly
  simpa [map_sub, map_mul, map_natCast] using heval

/-- Turán's lower bound for probabilists' Hermite polynomials: for every `y : ℝ` and `n : ℕ`,
`He_{n+1}(y)^2 - He_n(y) * He_{n+2}(y) ≥ n!`. -/
theorem hermite_turan_ge_factorial (y : ℝ) (n : ℕ) :
    (n.factorial : ℝ) ≤
      (Polynomial.aeval y (Polynomial.hermite (n + 1))) ^ 2 -
        Polynomial.aeval y (Polynomial.hermite n) *
          Polynomial.aeval y (Polynomial.hermite (n + 2)) := by
  induction n with
  | zero =>
    have h0 : Polynomial.aeval y (Polynomial.hermite 0) = 1 := by
      rw [Polynomial.hermite_zero]; simp
    have h1 : Polynomial.aeval y (Polynomial.hermite 1) = y := by
      rw [Polynomial.hermite_one]; simp
    have h2 : Polynomial.aeval y (Polynomial.hermite 2) = y ^ 2 - 1 := by
      rw [hermite_three_term_eval y 0, h1, h0]; ring
    rw [h0, h1, h2]
    norm_num
  | succ k ih =>
    have hstep :
        (Polynomial.aeval y (Polynomial.hermite (k + 2))) ^ 2 -
          Polynomial.aeval y (Polynomial.hermite (k + 1)) *
            Polynomial.aeval y (Polynomial.hermite (k + 3)) =
        ((k + 1 : ℕ) : ℝ) *
          ((Polynomial.aeval y (Polynomial.hermite (k + 1))) ^ 2 -
            Polynomial.aeval y (Polynomial.hermite k) *
              Polynomial.aeval y (Polynomial.hermite (k + 2))) +
          (Polynomial.aeval y (Polynomial.hermite (k + 1))) ^ 2 := by
      have h2 := hermite_three_term_eval y k
      have h3 := hermite_three_term_eval y (k + 1)
      push_cast at h2 h3 ⊢
      linear_combination
        (Polynomial.aeval y (Polynomial.hermite (k + 2))) * h2 -
          (Polynomial.aeval y (Polynomial.hermite (k + 1))) * h3
    rw [hstep, Nat.factorial_succ, Nat.cast_mul]
    have hmul : ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) *
          ((Polynomial.aeval y (Polynomial.hermite (k + 1))) ^ 2 -
            Polynomial.aeval y (Polynomial.hermite k) *
              Polynomial.aeval y (Polynomial.hermite (k + 2))) :=
      mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
    nlinarith [sq_nonneg (Polynomial.aeval y (Polynomial.hermite (k + 1)))]

/-- Refutation of Remark 8 (`rem:He`, `rhbridge.tex:2818-2829`): for every fixed `y : ℝ` and every
base `R > 0`, `|He_n(y)|` grows super-exponentially and is NOT `O(R^n)` as `n → ∞`. In particular,
neither `He_n(x)` nor `He_n(4 x)` is `Θ((4 x)^n)` as `n → ∞` for any fixed `x > 0`. -/
theorem hermite_not_isBigO_pow (y : ℝ) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, |Polynomial.aeval y (Polynomial.hermite n)| ≤ C * R ^ n := by
  rintro ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hHe0 : Polynomial.aeval y (Polynomial.hermite 0) = 1 := by
      rw [Polynomial.hermite_zero]; simp
    rw [hHe0, pow_zero, mul_one, abs_one] at h0
    linarith
  have hbound : ∀ n : ℕ, (n.factorial : ℝ) ≤ (2 * C ^ 2 * R ^ 2) * (R ^ 2) ^ n := by
    intro n
    have ht := hermite_turan_ge_factorial y n
    have ha := hC n
    have hb := hC (n + 1)
    have hc := hC (n + 2)
    have h1 : (Polynomial.aeval y (Polynomial.hermite (n + 1))) ^ 2 ≤ (C * R ^ (n + 1)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : -(Polynomial.aeval y (Polynomial.hermite n) *
        Polynomial.aeval y (Polynomial.hermite (n + 2))) ≤
        (C * R ^ n) * (C * R ^ (n + 2)) := by
      have hneg := neg_le_abs (Polynomial.aeval y (Polynomial.hermite n) *
        Polynomial.aeval y (Polynomial.hermite (n + 2)))
      rw [abs_mul] at hneg
      exact hneg.trans
        (mul_le_mul ha hc (abs_nonneg _) (mul_nonneg hC0 (pow_nonneg (le_of_lt hR) _)))
    have halg : (C * R ^ (n + 1)) ^ 2 + (C * R ^ n) * (C * R ^ (n + 2)) =
        (2 * C ^ 2 * R ^ 2) * (R ^ 2) ^ n := by
      have hsq : (R ^ 2) ^ n = R ^ n * R ^ n := by
        rw [← pow_mul, mul_comm 2 n, pow_mul, sq]
      rw [hsq]
      ring
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => (R ^ 2) ^ n / (n.factorial : ℝ))
      Filter.atTop (nhds 0) :=
    (Real.summable_pow_div_factorial (R ^ 2)).tendsto_atTop_zero
  set K : ℝ := 2 * C ^ 2 * R ^ 2 + 1
  have hK_pos : 0 < K := by positivity
  have hsmall : ∀ᶠ n in Filter.atTop, (R ^ 2) ^ n / (n.factorial : ℝ) < K⁻¹ :=
    hlim.eventually (gt_mem_nhds (inv_pos.mpr hK_pos))
  obtain ⟨n, hn⟩ := hsmall.exists
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlt : K * (R ^ 2) ^ n < (n.factorial : ℝ) := by
    have h1 : (R ^ 2) ^ n < K⁻¹ * (n.factorial : ℝ) := (div_lt_iff₀ hfac_pos).mp hn
    have h2 : K * (R ^ 2) ^ n < K * (K⁻¹ * (n.factorial : ℝ)) :=
      mul_lt_mul_of_pos_left h1 hK_pos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hK_pos), one_mul] at h2
  have hle := hbound n
  have hR2n : 0 ≤ (R ^ 2) ^ n := pow_nonneg (sq_nonneg R) n
  have hK_gt : (2 * C ^ 2 * R ^ 2) * (R ^ 2) ^ n ≤ K * (R ^ 2) ^ n := by
    simp only [K]; nlinarith
  linarith

/-- The auxiliary polynomials `Q_n` have degree `n` and leading coefficient `(-4)^n`. -/
theorem hermiteQ_natDegree_and_leadingCoeff (n : ℕ) :
    (hermiteQ n).natDegree = n ∧ (hermiteQ n).leadingCoeff = (-4 : ℝ) ^ n := by
  have hmap : ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).Monic :=
    (Polynomial.hermite_monic n).map (algebraMap ℤ ℝ)
  have hdeg_map : ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int,
      Polynomial.natDegree_hermite]
  have h2X_eq : (2 * Polynomial.X : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X := by
    rw [map_ofNat]
  have h2X_deg : (2 * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    rw [h2X_eq]
    exact Polynomial.natDegree_C_mul_X 2 (by norm_num)
  have h2X_lc : (2 * Polynomial.X : Polynomial ℝ).leadingCoeff = 2 := by
    rw [h2X_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X,
      mul_one]
  have hcomp_deg :
      (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp (2 * Polynomial.X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hdeg_map, h2X_deg, mul_one]
  have hcomp_lc :
      (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp (2 * Polynomial.X)).leadingCoeff =
        (2 : ℝ) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [h2X_deg]; exact Nat.one_ne_zero),
      hmap.leadingCoeff, h2X_lc, hdeg_map, one_mul]
  have hc_ne : ((-2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hermiteQ_eq_comp_hermite]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul hc_ne, hcomp_deg]
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, ← mul_pow]
    norm_num

/-! ### Section 3: Gaussian / Hankel Gamma Series Identity -/

/-- Exact value of the Gamma function at negative half-integers:
`Γ(1/2 - m) = (-4)^m m! / (2 m)! * √π`. -/
theorem gamma_one_half_sub_nat (m : ℕ) :
    Real.Gamma (1 / 2 - (m : ℝ)) =
      (-4 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ) * Real.sqrt Real.pi := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, sub_zero, Real.Gamma_one_half_eq]
    simp
  | succ m ih =>
    have hs_ne : (1 / 2 - ((m + 1 : ℕ) : ℝ)) ≠ 0 := by
      have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      push_cast
      linarith
    have hstep := Real.Gamma_add_one hs_ne
    have hadd : (1 / 2 - ((m + 1 : ℕ) : ℝ)) + 1 = 1 / 2 - (m : ℝ) := by
      push_cast; ring
    rw [hadd, ih] at hstep
    have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
        ((2 * m + 2 : ℝ) * (2 * m + 1 : ℝ)) * ((2 * m).factorial : ℝ) := by
      have hnat : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    have hfac1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h2m2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlin : (1 / 2 - ((m + 1 : ℕ) : ℝ)) = -(2 * (m : ℝ) + 1) / 2 := by
      push_cast; ring
    rw [hlin] at hstep ⊢
    rw [hfac2, hfac1]
    field_simp [h2m1, h2m2, h2mf] at hstep ⊢
    linear_combination 2 * hstep

/-- Gaussian / Hankel series identity for `exp(-2 x^2)`:
`∑_{m=0}^∞ ((-2 x √2)^{2m} / (2m)!) * (√π / Γ(1/2 - m)) = exp(-2 x^2)`. -/
theorem hasSum_gaussian_gamma_series (x : ℝ) :
    HasSum
      (fun m : ℕ =>
        ((-2 * x * Real.sqrt 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (Real.sqrt Real.pi / Real.Gamma (1 / 2 - (m : ℝ))))
      (Real.exp (-2 * x ^ 2)) := by
  have hexp : HasSum (fun m : ℕ => (-2 * x ^ 2) ^ m / (m.factorial : ℝ))
      (Real.exp (-2 * x ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-2 * x ^ 2)
  refine hexp.congr_fun fun m => ?_
  rw [gamma_one_half_sub_nat m]
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2mf : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have hpow4 : (-4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsq : (-2 * x * Real.sqrt 2) ^ (2 * m) = (8 * x ^ 2) ^ m := by
    rw [pow_mul]
    congr 1
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination 4 * x ^ 2 * h2
  have hnum : (8 * x ^ 2) ^ m = (-2 * x ^ 2) ^ m * (-4 : ℝ) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hsq, hnum]
  field_simp [hpi, hmf, h2mf, hpow4]

/-! ### Section 4: Dyck Walk Derivatives at `u = 1` -/

private lemma hasDerivAt_dyckProbP {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ => (t + t⁻¹) / 2) ((1 - u ^ (-2 : ℤ)) / 2) u := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(u ^ (-2 : ℤ))) u := by
    have hz := hasDerivAt_zpow (-1 : ℤ) u (Or.inl hu)
    convert hz using 1
    · ext t; exact (zpow_neg_one t).symm
    · norm_num
  convert ((hasDerivAt_id' u).fun_add hinv).div_const 2 using 1

private lemma hasDerivAt_dyckProbP_deriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 - t ^ (-2 : ℤ)) / 2) (u ^ (-3 : ℤ)) u := by
  have hz := hasDerivAt_zpow (-2 : ℤ) u (Or.inl hu)
  convert (hz.const_sub (1 : ℝ)).div_const 2 using 1
  norm_num

/-- Closed form for the `k`-th derivative of the probability Dyck Laurent polynomial
`P(u) = (u + u⁻¹) / 2` for every `k ≥ 2` and `u ≠ 0`:
`P^{(k)}(u) = ((-1)^k k! / 2) u^{-k - 1}`. -/
theorem iteratedDeriv_dyckProbP_of_ge_two {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : u ≠ 0) :
    iteratedDeriv k (fun t : ℝ => (t + t⁻¹) / 2) u =
      ((-1 : ℝ) ^ k * (k.factorial : ℝ) / 2) * u ^ (-(k : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing u with
  | zero =>
    have hd1 : ∀ᶠ t in nhds u, deriv (fun s : ℝ => (s + s⁻¹) / 2) t = (1 - t ^ (-2 : ℤ)) / 2 := by
      filter_upwards [isOpen_ne.mem_nhds hu] with t ht
      exact (hasDerivAt_dyckProbP ht).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hstep := (hasDerivAt_dyckProbP_deriv hu).congr_of_eventuallyEq hd1
    rw [hstep.deriv]
    norm_num [Nat.factorial]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ]
    have hev : ∀ᶠ t in nhds u,
        iteratedDeriv (m + 2) (fun s : ℝ => (s + s⁻¹) / 2) t =
          ((-1 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) / 2) * t ^ (-((m + 2 : ℕ) : ℤ) - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hu] with t ht
      exact ih ht
    have hpow :=
      (hasDerivAt_zpow (-((m + 2 : ℕ) : ℤ) - 1) u (Or.inl hu)).const_mul
        ((-1 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) / 2)
    rw [(hpow.congr_of_eventuallyEq hev).deriv]
    have hexp : (-((m + 2 : ℕ) : ℤ) - 1) - 1 = -((m + 2 + 1 : ℕ) : ℤ) - 1 := by omega
    have hfac : ((m + 2 + 1).factorial : ℝ) = ((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (m + 2)]
      push_cast
      ring
    rw [hexp, pow_succ, hfac]
    push_cast
    ring

/-- Numerical check for the probability Dyck walk `P(u) = (u + u⁻¹) / 2`: the derivatives
`P^{(k)}(1)` for `k = 0, 1, 2, 3, 4, 5` equal `1, 0, 1, -3, 12, -60`. -/
theorem iteratedDeriv_dyckProbP_one_table :
    iteratedDeriv 0 (fun u : ℝ => (u + u⁻¹) / 2) 1 = 1 ∧
    iteratedDeriv 1 (fun u : ℝ => (u + u⁻¹) / 2) 1 = 0 ∧
    iteratedDeriv 2 (fun u : ℝ => (u + u⁻¹) / 2) 1 = 1 ∧
    iteratedDeriv 3 (fun u : ℝ => (u + u⁻¹) / 2) 1 = -3 ∧
    iteratedDeriv 4 (fun u : ℝ => (u + u⁻¹) / 2) 1 = 12 ∧
    iteratedDeriv 5 (fun u : ℝ => (u + u⁻¹) / 2) 1 = -60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [iteratedDeriv_zero]
  · rw [iteratedDeriv_one, (hasDerivAt_dyckProbP (by norm_num : (1 : ℝ) ≠ 0)).deriv]
    norm_num
  · rw [iteratedDeriv_dyckProbP_of_ge_two (by decide) (by norm_num)]
    norm_num [Nat.factorial]
  · rw [iteratedDeriv_dyckProbP_of_ge_two (by decide) (by norm_num)]
    norm_num [Nat.factorial]
  · rw [iteratedDeriv_dyckProbP_of_ge_two (by decide) (by norm_num)]
    norm_num [Nat.factorial]
  · rw [iteratedDeriv_dyckProbP_of_ge_two (by decide) (by norm_num)]
    norm_num [Nat.factorial]

/-- Refutation of the derivative growth claim `d^n P(u) / du^n = Θ((n - 1)!)` in Remark 8
(`rem:He`, `rhbridge.tex:2818-2829`): for the probability Dyck walk `P(u) = (u + u⁻¹) / 2` at
`u = 1`, `|P^{(k)}(1)| = k! / 2 = (k / 2) * (k - 1)!`, which is NOT `O((k - 1)!)` as `k → ∞`. -/
theorem dyckProbP_iteratedDeriv_not_isBigO_pred_factorial :
    ¬ ∃ C : ℝ, ∀ k : ℕ, 2 ≤ k →
      |iteratedDeriv k (fun u : ℝ => (u + u⁻¹) / 2) 1| ≤ C * ((k - 1).factorial : ℝ) := by
  rintro ⟨C, hC⟩
  set m : ℕ := max 1 (Nat.ceil (2 * max C 0) + 1)
  have hk2 : 2 ≤ m + 1 := by omega
  have hle := hC (m + 1) hk2
  rw [iteratedDeriv_dyckProbP_of_ge_two hk2 (by norm_num : (1 : ℝ) ≠ 0)] at hle
  simp only [one_zpow, mul_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul] at hle
  have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_gt : 2 * C < ((m + 1 : ℕ) : ℝ) := by
    have hceil : 2 * max C 0 ≤ (Nat.ceil (2 * max C 0) : ℝ) := Nat.le_ceil _
    have hm_ge : (Nat.ceil (2 * max C 0) + 1 : ℕ) ≤ m := le_max_right _ _
    have hm_ge' : (Nat.ceil (2 * max C 0) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hCmax : C ≤ max C 0 := le_max_left _ _
    push_cast
    linarith
  have hmul : C * (m.factorial : ℝ) < ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) / 2 := by
    have h1 : (2 * C) * (m.factorial : ℝ) < ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) :=
      mul_lt_mul_of_pos_right hm_gt hm_fac
    linarith
  linarith

end

end Papers.arxiv_2506_02982

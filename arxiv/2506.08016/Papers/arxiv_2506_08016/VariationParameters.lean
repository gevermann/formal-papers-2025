/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Andrei Stan, "Stratified
   equatorial flows in cylindrical coordinates with surface tension", arXiv:2506.08016,
   https://arxiv.org/abs/2506.08016, DOI: https://doi.org/10.1007/s00605-024-02007-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.ODE.LinearScalar

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Linear Differential Operators, Wronskians, and Variation of Parameters

This module formalizes the scalar $p$-th order variation-of-parameters theory from the Appendix
(`\label{th coddington}`, lines 606–618) of `arXiv:2506.08016v1` (*Stratified equatorial flows in
cylindrical coordinates with surface tension*), together with its second-order zero-jet
specialization (`\label{eq:452}`–`\label{eq:454}`, lines 516–555) for the free-surface
linearization $d u'' + \gamma u = g$ on $[0, \varepsilon]$.

This module provides compiling Lean counterexamples to each statement discrepancy in the verbatim
source formulas alongside complete proofs of the sharp repaired theorems on compact intervals.

## Main declarations

* Interval differential operator & Wronskian API:
  `Papers.arxiv_2506_08016.nthOrderLinearOpOn`,
  `Papers.arxiv_2506_08016.nthOrderLinearOpOn_def`,
  `Papers.arxiv_2506_08016.nthOrderLinearOpOn_apply`,
  `Papers.arxiv_2506_08016.nthOrderLinearOpOn_univ`,
  `Papers.arxiv_2506_08016.nthOrderLinearOpOn_eq_nthOrderLinearOp_of_isOpen`,
  `Papers.arxiv_2506_08016.nthOrderLinearOpOn_two`,
  `Papers.arxiv_2506_08016.wronskianMatrix`, `Papers.arxiv_2506_08016.wronskianMatrix_def`,
  `Papers.arxiv_2506_08016.wronskianMatrix_apply`, `Papers.arxiv_2506_08016.wronskian`,
  `Papers.arxiv_2506_08016.wronskian_def`, `Papers.arxiv_2506_08016.wronskian_apply`,
  `Papers.arxiv_2506_08016.wronskianReplaced`, `Papers.arxiv_2506_08016.wronskianReplaced_def`,
  `Papers.arxiv_2506_08016.wronskianReplaced_apply`,
  `Papers.arxiv_2506_08016.wronskianReplaced_eq_cramer`.
* Disproofs, sharpness & sharp $p$-th order variation of parameters:
  `Papers.arxiv_2506_08016.not_linearIndependent_succ_homSolutions`,
  `Papers.arxiv_2506_08016.not_exists_solution_when_leading_coeff_zero`,
  `Papers.arxiv_2506_08016.not_particular_solution_without_leading_coeff_div`,
  `Papers.arxiv_2506_08016.coddington_variation_of_parameters`.
* Second-order zero-jet specialization on $[0, \varepsilon]$:
  `Papers.arxiv_2506_08016.wronskian_two_apply`,
  `Papers.arxiv_2506_08016.wronskianReplaced_two_zero`,
  `Papers.arxiv_2506_08016.wronskianReplaced_two_one`,
  `Papers.arxiv_2506_08016.sum_mul_wronskianReplaced_two_eq_zero`,
  `Papers.arxiv_2506_08016.exists_secondOrder_fundamentalPair`,
  `Papers.arxiv_2506_08016.coddington_secondOrder_zeroJet_representation`.

## Source correspondence

* `formatul_revistei.tex`:
  * `\label{th coddington}` (lines 606–618): `nthOrderLinearOpOn`, `wronskianMatrix`, `wronskian`,
    `wronskianReplaced`, `not_linearIndependent_succ_homSolutions`,
    `not_exists_solution_when_leading_coeff_zero`,
    `not_particular_solution_without_leading_coeff_div`, `coddington_variation_of_parameters`.
  * `\label{ec diff principala}`, `\label{eq:454}`
    (lines 452–454 and 516–555): `wronskian_two_apply`, `wronskianReplaced_two_zero`,
    `wronskianReplaced_two_one`, `sum_mul_wronskianReplaced_two_eq_zero`,
    `exists_secondOrder_fundamentalPair`, `coddington_secondOrder_zeroJet_representation`.

## Formalization Notes

1. **Appendix Coddington theorem (`\label{th coddington}`, lines 606–618)**:
   Under the standard order-$p$ nondegeneracy assumption $a_p(x) \ne 0$ on $I$ (made explicit with
   sharpness lemma `not_exists_solution_when_leading_coeff_zero`), the statement indexes the
   homogeneous basis as $\{\phi_i\}_{0 \le i \le p}$ ($p + 1$ functions instead of $p$) and omits
   $a_p(t)$ in $\frac{W_k(t) b(t)}{a_p(t) W(t)}$ while mixing indices $i$ and $k$. Disproved under
   $a_p(x) \ne 0$ in `not_linearIndependent_succ_homSolutions` and
   `not_particular_solution_without_leading_coeff_div`; repaired in
   `coddington_variation_of_parameters`.
2. **Second-order zero-jet application (`\label{eq:452}`–`\label{eq:454}`, lines 526–555)**:
   When solving $d \widetilde{u}'' + \gamma \widetilde{u} = g$ with
   $d = \sigma / (R P_{\mathrm{atm}})$, lines 533, 550, and 553 inherit the missing
   leading-coefficient factor from `\label{th coddington}` and write $W(\Phi_1, \Phi_2)$ instead of
   $d W(\Phi_1, \Phi_2)$ in the denominator; repaired in
   `coddington_secondOrder_zeroJet_representation`.
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2506_08016

/-! ### 1. Interval $p$-th Order Linear Differential Operator and Wronskian API -/

section LinearDifferentialOperatorAndWronskian

/-- Interval scalar $p$-th order linear differential operator
$L(u)(x) = \sum_{i=0}^p a_i(x) u^{(i)}(x)$ evaluated via `iteratedDerivWithin` on $S \subseteq
\mathbb{R}$. -/
noncomputable def nthOrderLinearOpOn (p : ℕ) (a : Fin (p + 1) → ℝ → ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (p + 1), a i x * iteratedDerivWithin (i : ℕ) u S x

/-- Function-level unfolding of `nthOrderLinearOpOn`. -/
theorem nthOrderLinearOpOn_def (p : ℕ) (a : Fin (p + 1) → ℝ → ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    nthOrderLinearOpOn p a S u =
      fun x ↦ ∑ i : Fin (p + 1), a i x * iteratedDerivWithin (i : ℕ) u S x := by rfl

@[simp, grind =]
theorem nthOrderLinearOpOn_apply (p : ℕ) (a : Fin (p + 1) → ℝ → ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) (x : ℝ) :
    nthOrderLinearOpOn p a S u x =
      ∑ i : Fin (p + 1), a i x * iteratedDerivWithin (i : ℕ) u S x := by rfl

@[simp high]
theorem nthOrderLinearOpOn_univ (p : ℕ) (a : Fin (p + 1) → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nthOrderLinearOpOn p a Set.univ u x = ODE.nthOrderLinearOp p a u x := by
  simp [nthOrderLinearOpOn_apply, ODE.nthOrderLinearOp_apply, iteratedDerivWithin_univ]

/-- Bridge identifying `nthOrderLinearOpOn` with `ODE.nthOrderLinearOp` on open domains. -/
theorem nthOrderLinearOpOn_eq_nthOrderLinearOp_of_isOpen {p : ℕ} (a : Fin (p + 1) → ℝ → ℝ)
    {S : Set ℝ} (hS : IsOpen S) (u : ℝ → ℝ) {x : ℝ} (hx : x ∈ S) :
    nthOrderLinearOpOn p a S u x = ODE.nthOrderLinearOp p a u x := by
  simp only [nthOrderLinearOpOn_apply, ODE.nthOrderLinearOp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDerivWithin_of_isOpen hS hx]

/-- Explicit second-order expansion of `nthOrderLinearOpOn` on a domain $S \subseteq \mathbb{R}$. -/
theorem nthOrderLinearOpOn_two (a : Fin 3 → ℝ → ℝ) (S : Set ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nthOrderLinearOpOn 2 a S u x =
      a 0 x * u x + a 1 x * derivWithin u S x + a 2 x * iteratedDerivWithin 2 u S x := by
  rw [nthOrderLinearOpOn_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    iteratedDerivWithin_zero, iteratedDerivWithin_one]

/-- Wronskian matrix $(W(\varphi)(x))_{i, k} = \varphi_k^{(i)}(x)$ ($0 \le i, k < m$) of an
$m$-element family $\varphi : \mathrm{Fin}\,m \to \mathbb{R} \to \mathbb{R}$ on $S \subseteq
\mathbb{R}$. -/
noncomputable def wronskianMatrix {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i k : Fin m) ↦ iteratedDerivWithin (i : ℕ) (φ k) S x

/-- Function-level unfolding of `wronskianMatrix`. -/
theorem wronskianMatrix_def {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) :
    wronskianMatrix S φ =
      fun x ↦ Matrix.of fun (i k : Fin m) ↦ iteratedDerivWithin (i : ℕ) (φ k) S x := by rfl

@[simp, grind =]
theorem wronskianMatrix_apply {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (x : ℝ) (i k : Fin m) :
    wronskianMatrix S φ x i k = iteratedDerivWithin (i : ℕ) (φ k) S x := by rfl

/-- Wronskian determinant $W(\varphi)(x) = \det(W(\varphi)(x))$ of $\varphi$ on $S \subseteq
\mathbb{R}$. -/
noncomputable def wronskian {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (x : ℝ) : ℝ :=
  (wronskianMatrix S φ x).det

/-- Function-level unfolding of `wronskian`. -/
theorem wronskian_def {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) :
    wronskian S φ = fun x ↦ (wronskianMatrix S φ x).det := by rfl

@[simp, grind =]
theorem wronskian_apply {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (x : ℝ) :
    wronskian S φ x = (wronskianMatrix S φ x).det := by rfl

/-- Modified Wronskian determinant $W_k(\varphi)(x)$ obtained by replacing the $k$-th column of
`wronskianMatrix S φ x` with the last standard basis vector $(0, \dots, 0, 1)$. -/
noncomputable def wronskianReplaced {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (k : Fin m)
    (x : ℝ) : ℝ :=
  ((wronskianMatrix S φ x).updateCol k (fun i ↦ if (i : ℕ) + 1 = m then 1 else 0)).det

/-- Function-level unfolding of `wronskianReplaced`. -/
theorem wronskianReplaced_def {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (k : Fin m) :
    wronskianReplaced S φ k =
      fun x ↦ ((wronskianMatrix S φ x).updateCol k
        (fun i ↦ if (i : ℕ) + 1 = m then 1 else 0)).det := by rfl

@[simp, grind =]
theorem wronskianReplaced_apply {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (k : Fin m) (x : ℝ) :
    wronskianReplaced S φ k x =
      ((wronskianMatrix S φ x).updateCol k (fun i ↦ if (i : ℕ) + 1 = m then 1 else 0)).det := by rfl

/-- Identification of `wronskianReplaced` with `Matrix.cramer` evaluated at $(0, \dots, 0, 1)$. -/
theorem wronskianReplaced_eq_cramer {m : ℕ} (S : Set ℝ) (φ : Fin m → ℝ → ℝ) (k : Fin m) (x : ℝ) :
    wronskianReplaced S φ k x =
      (wronskianMatrix S φ x).cramer (fun i ↦ if (i : ℕ) + 1 = m then 1 else 0) k := by rfl

end LinearDifferentialOperatorAndWronskian

/-! ### 2. Disproofs and Nondegeneracy Sharpness for Variation of Parameters -/

section CoddingtonErrataCounterexamples

/-- Counterexample refuting the $(p + 1)$-element homogeneous-basis claim ($0 \le i \le p$): for
$p = 1$ and $L(u) = u'$ on $[0, 1]$, every $C^1$ solution of $L(u) = 0$ is constant, so no
two-element family $\varphi : \mathrm{Fin}\,2 \to \mathbb{R} \to \mathbb{R}$ of $C^1$ homogeneous
solutions has $\mathbb{R}$-linearly independent domain restrictions to $[0, 1]$. -/
theorem not_linearIndependent_succ_homSolutions :
    let J : Set ℝ := Set.Icc 0 1
    let a : Fin 2 → ℝ → ℝ := ![0, fun _ ↦ 1]
    (∀ i, ContinuousOn (a i) J) ∧ (∀ x ∈ J, a (Fin.last 1) x ≠ 0) ∧
    ¬ ∃ φ : Fin 2 → ℝ → ℝ, (∀ i, ContDiffOn ℝ 1 (φ i) J) ∧
      (∀ i, ∀ x ∈ J, nthOrderLinearOpOn 1 a J (φ i) x = 0) ∧
      LinearIndependent ℝ (fun i ↦ J.domRestrict (φ i)) := by
  intro J a
  refine ⟨fun i ↦ by fin_cases i <;> exact continuousOn_const, fun _ _ ↦ by simp [a], ?_⟩
  rintro ⟨φ, hφ_c1, hφ_sol, hli⟩
  have hconst : ∀ i : Fin 2, ∀ x ∈ J, φ i x = φ i 0 := fun i x hx ↦ by
    have hd0 : ∀ s ∈ J, HasDerivWithinAt (φ i) 0 J s := fun s hs ↦ by
      have hsol := hφ_sol i s hs
      rw [nthOrderLinearOpOn_apply, Fin.sum_univ_two] at hsol
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero,
        iteratedDerivWithin_one, a, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
        zero_mul, one_mul, zero_add] at hsol
      exact hsol ▸ ((hφ_c1 i).differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hle := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd0
      (fun _ _ ↦ norm_zero.le) ⟨le_refl 0, zero_le_one⟩ hx
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  rw [Fintype.linearIndependent_iff] at hli
  by_cases h0 : φ 0 0 = 0
  · have hc := hli ![1, 0] (by ext x; simp [Fin.sum_univ_two, hconst 0 x.1 x.2, h0]) 0
    norm_num at hc
  · have hc := hli ![φ 1 0, -φ 0 0] (by
      ext x
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Set.domRestrict_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hconst 0 x.1 x.2, hconst 1 x.1 x.2, smul_eq_mul]
      ring) 1
    simp [h0] at hc

/-- Sharpness of the order-$p$ nondegeneracy hypothesis $a_p(x) \ne 0$: when $a_p$ is allowed to
vanish ($p = 1$, $a_0 = a_1 = 0$, $b = 1$ on $[0, 1]$), $L(u) = 0$ for every
$u : \mathbb{R} \to \mathbb{R}$, so $L(u) = b$ has no solution on $[0, 1]$. -/
theorem not_exists_solution_when_leading_coeff_zero :
    let J : Set ℝ := Set.Icc 0 1
    let a : Fin 2 → ℝ → ℝ := 0
    let b : ℝ → ℝ := fun _ ↦ 1
    (∀ i, ContinuousOn (a i) J) ∧ ContinuousOn b J ∧
    ¬ ∃ u : ℝ → ℝ, ∀ x ∈ J, nthOrderLinearOpOn 1 a J u x = b x := by
  intro J a b
  refine ⟨fun _ ↦ continuousOn_const, continuousOn_const, fun ⟨u, hu⟩ ↦ ?_⟩
  have h0 := hu 0 ⟨le_refl 0, zero_le_one⟩
  simp [nthOrderLinearOpOn_apply, a, b] at h0

/-- Counterexample refuting the variation-of-parameters formula without division by $a_p(t)$: for
$p = 1$, $a_0 = 0$, $a_1 = 2$, $b = 2$ on $[0, 1]$ with $x_0 = 0$ and homogeneous basis
$\varphi_0 = 1$ ($W = 1$, $W_0 = 1$), the un-normalized integral
$u_{\mathrm{raw}}(x) = \sum_k \varphi_k(x) \int_0^x \frac{W_k(t) b(t)}{W(t)}\,dt$ equals $2x$ and
satisfies $L(u_{\mathrm{raw}})(x) = 4 \ne 2 = b(x)$ across $[0, 1]$. -/
theorem not_particular_solution_without_leading_coeff_div :
    let J : Set ℝ := Set.Icc 0 1
    let a : Fin 2 → ℝ → ℝ := ![0, fun _ ↦ 2]
    let b : ℝ → ℝ := fun _ ↦ 2
    let φ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let u_raw : ℝ → ℝ := fun x ↦
      ∑ k : Fin 1, φ k x * ∫ t in (0 : ℝ)..x, (wronskianReplaced J φ k t * b t) / wronskian J φ t
    (∀ i, ContinuousOn (a i) J) ∧ ContinuousOn b J ∧ (∀ x ∈ J, a (Fin.last 1) x ≠ 0) ∧
    (∀ k, ContDiffOn ℝ 1 (φ k) J) ∧ (∀ k, ∀ x ∈ J, nthOrderLinearOpOn 1 a J (φ k) x = 0) ∧
    (∀ x ∈ J, wronskian J φ x = 1) ∧ LinearIndependent ℝ (fun k ↦ J.domRestrict (φ k)) ∧
    (∀ x ∈ J, nthOrderLinearOpOn 1 a J u_raw x = 4) ∧
    ¬ (∀ x ∈ J, nthOrderLinearOpOn 1 a J u_raw x = b x) := by
  intro J a b φ u_raw
  have hJ_ud : UniqueDiffOn ℝ J := uniqueDiffOn_Icc zero_lt_one
  have hW : ∀ x : ℝ, wronskian J φ x = 1 := fun x ↦ by
    simp [wronskian_apply, wronskianMatrix_def, φ]
  have hW₀ : ∀ x : ℝ, wronskianReplaced J φ 0 x = 1 := fun x ↦ by simp [wronskianReplaced_apply]
  have hu_raw : ∀ x : ℝ, u_raw x = 2 * x := fun x ↦ by
    simp only [u_raw, Fin.sum_univ_one, φ, hW, hW₀, b, one_mul, div_one]
    simp [mul_comm]
  have hL_raw : ∀ x ∈ J, nthOrderLinearOpOn 1 a J u_raw x = 4 := fun x hx ↦ by
    have hd : derivWithin u_raw J x = 2 := by
      rw [funext hu_raw]
      exact ((hasDerivWithinAt_id x J).const_mul (2 : ℝ) |>.congr_deriv (by ring)).derivWithin
        (hJ_ud x hx)
    rw [nthOrderLinearOpOn_apply, Fin.sum_univ_two]
    simp [iteratedDerivWithin_one, hd, a]
    norm_num
  refine ⟨fun i ↦ by fin_cases i <;> exact continuousOn_const,
    continuousOn_const, fun _ _ ↦ by simp [a], fun _ ↦ contDiffOn_const, ?_,
    fun x _ ↦ hW x, ?_, hL_raw, ?_⟩
  · intro k x _
    rw [nthOrderLinearOpOn_apply, Fin.sum_univ_two]; simp [φ, iteratedDerivWithin_const, a]
  · rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simpa [φ] using congrArg (fun f : J → ℝ ↦ f ⟨0, left_mem_Icc.mpr zero_le_one⟩) hc
  · intro hsol
    have h0 := (hL_raw 0 ⟨le_refl 0, zero_le_one⟩).symm.trans (hsol 0 ⟨le_refl 0, zero_le_one⟩)
    norm_num [b] at h0

end CoddingtonErrataCounterexamples

/-! ### 3. Sharp $p$-th Order Variation of Parameters on Compact Intervals -/

section CoddingtonVariationOfParameters

private lemma eq_zero_of_hasDerivWithinAt_clm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {M : ℝ → X →L[ℝ] X} (hM : Continuous M)
    {J : Set ℝ} (hJ : Convex ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J) {Z : ℝ → X}
    (hZ₀ : Z x₀ = 0) (hZ : ∀ s ∈ J, HasDerivWithinAt Z (M s (Z s)) J s)
    {x : ℝ} (hx : x ∈ J) : Z x = 0 := by
  let F : ℝ → X := fun s ↦ TauCeti.linearPropagator M x₀ s (Z s)
  have hF : ∀ s ∈ J, HasDerivWithinAt F 0 J s := fun s hs ↦
    (((TauCeti.hasDerivAt_linearPropagator_right hM x₀ s).hasDerivWithinAt).clm_apply
      (hZ s hs)).congr_deriv (by simp [ContinuousLinearMap.mul_def])
  have hle := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hF
    (fun _ _ ↦ norm_zero.le) hx₀ hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hFx : F x = 0 := hle.trans (by simp [F, hZ₀])
  calc Z x = (TauCeti.linearPropagator M x x₀ * TauCeti.linearPropagator M x₀ x) (Z x) := by
          rw [TauCeti.linearPropagator_mul_swap hM x x₀]; rfl
    _ = TauCeti.linearPropagator M x x₀ (F x) := rfl
    _ = 0 := by rw [hFx, map_zero]

private def matrixMulVecCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ∑ i : Fin n, ∑ j : Fin n,
    A i j • (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).comp (ContinuousLinearMap.proj j)

private lemma matrixMulVecCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixMulVecCLM A v = A.mulVec v := by
  ext k
  simp only [matrixMulVecCLM, sum_apply, Finset.sum_apply, smul_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.single_apply, Pi.single_apply, mul_ite, mul_zero, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma continuous_matrixMulVecCLM {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) : Continuous (fun t ↦ matrixMulVecCLM (A t)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (hA.matrix_elem i j).smul continuous_const

private lemma nthOrderLinearOpOn_sub {p : ℕ} (a : Fin (p + 1) → ℝ → ℝ) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) {u₁ u₂ : ℝ → ℝ} {x : ℝ} (hx : x ∈ J)
    (hu₁ : ContDiffOn ℝ p u₁ J) (hu₂ : ContDiffOn ℝ p u₂ J) :
    nthOrderLinearOpOn p a J (u₁ - u₂) x =
      nthOrderLinearOpOn p a J u₁ x - nthOrderLinearOpOn p a J u₂ x := by
  simp only [nthOrderLinearOpOn_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((i : ℕ) : ℕ∞ω) ≤ (p : ℕ∞ω) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [iteratedDerivWithin_sub hx hJ ((hu₁.of_le hi) x hx) ((hu₂.of_le hi) x hx), mul_sub]

private lemma nthOrderLinearOpOn_linearComb {p m : ℕ} (a : Fin (p + 1) → ℝ → ℝ) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (c : Fin m → ℝ) {φ : Fin m → ℝ → ℝ}
    (hφ : ∀ k, ContDiffOn ℝ p (φ k) J) {x : ℝ} (hx : x ∈ J) :
    nthOrderLinearOpOn p a J (fun s ↦ ∑ k : Fin m, c k * φ k s) x =
      ∑ k : Fin m, c k * nthOrderLinearOpOn p a J (φ k) x := by
  simp only [nthOrderLinearOpOn_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((i : ℕ) : ℕ∞ω) ≤ (p : ℕ∞ω) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [iteratedDerivWithin_fun_sum (I := Finset.univ) (f := fun k s ↦ c k * φ k s) hx hJ
    (fun k _ ↦ contDiffWithinAt_const.mul (((hφ k).of_le hi) x hx)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDerivWithin_const_mul_field]; ring

private lemma wronskianMatrix_mulVec_eq_iteratedDerivWithin_sum {p : ℕ} {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J) {φ : Fin p → ℝ → ℝ}
    (hφ : ∀ k, ContDiffOn ℝ p (φ k) J) (c : Fin p → ℝ) (i : Fin p) :
    ((wronskianMatrix J φ x₀).mulVec c) i =
      iteratedDerivWithin (i : ℕ) (fun x ↦ ∑ k : Fin p, c k * φ k x) J x₀ := by
  have hi_le : ((i : ℕ) : ℕ∞ω) ≤ (p : ℕ∞ω) := by exact_mod_cast le_of_lt i.isLt
  rw [iteratedDerivWithin_fun_sum (I := Finset.univ) (f := fun k x ↦ c k * φ k x) hx₀ hJ
    (fun k _ ↦ contDiffWithinAt_const.mul (((hφ k).of_le hi_le) x₀ hx₀))]
  simp only [Matrix.mulVec, dotProduct, wronskianMatrix_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDerivWithin_const_mul_field, mul_comm]

private lemma linearIndependent_domRestrict_of_wronskian_ne_zero {p : ℕ} {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J) {φ : Fin p → ℝ → ℝ}
    (hφ : ∀ k, ContDiffOn ℝ p (φ k) J) (hWx₀ : wronskian J φ x₀ ≠ 0) :
    LinearIndependent ℝ (fun k ↦ J.domRestrict (φ k)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum_eq : Set.EqOn (fun x ↦ ∑ k : Fin p, c k * φ k x) 0 J := fun x hx ↦ by
    simpa [Set.domRestrict_apply, smul_eq_mul] using congrArg (fun f : J → ℝ ↦ f ⟨x, hx⟩) hc
  have hmulVec : (wronskianMatrix J φ x₀).mulVec c = 0 := by
    ext i
    rw [wronskianMatrix_mulVec_eq_iteratedDerivWithin_sum hJ hx₀ hφ c i,
      iteratedDerivWithin_congr hsum_eq hx₀]; simp
  exact fun k ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hWx₀ hmulVec) k

private noncomputable def companionMatrix {p : ℕ} (a : Fin (p + 1) → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 < p then if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
    else -a j.castSucc x / a (Fin.last p) x

private lemma companionMatrix_mulVec_lt {p : ℕ} (a : Fin (p + 1) → ℝ → ℝ) (x : ℝ)
    (v : Fin p → ℝ) {i : Fin p} (hi : (i : ℕ) + 1 < p) :
    ((companionMatrix a x).mulVec v) i = v ⟨(i : ℕ) + 1, hi⟩ := by
  simp only [companionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
  · simp
  · exact fun j _ hj ↦ by simp [show (j : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hj (Fin.ext h)]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private lemma companionMatrix_mulVec_last {p : ℕ} (a : Fin (p + 1) → ℝ → ℝ) (x : ℝ)
    (v : Fin p → ℝ) {i : Fin p} (hi : ¬ ((i : ℕ) + 1 < p)) :
    ((companionMatrix a x).mulVec v) i =
      ∑ j : Fin p, (-a j.castSucc x / a (Fin.last p) x) * v j := by
  simp [companionMatrix, Matrix.mulVec, dotProduct, hi]

private lemma sum_iteratedDerivWithin_mul_wronskianReplaced_div {p : ℕ} {S : Set ℝ}
    {a : Fin (p + 1) → ℝ → ℝ} {b : ℝ → ℝ} {φ : Fin p → ℝ → ℝ} {t : ℝ}
    (hap : a (Fin.last p) t ≠ 0) (hW : wronskian S φ t ≠ 0) (j : Fin p) :
    (∑ k : Fin p, iteratedDerivWithin (j : ℕ) (φ k) S t *
      ((wronskianReplaced S φ k t * b t) / (a (Fin.last p) t * wronskian S φ t))) =
      if (j : ℕ) + 1 = p then b t / a (Fin.last p) t else 0 := by
  let e_last : Fin p → ℝ := fun i ↦ if (i : ℕ) + 1 = p then 1 else 0
  have hcramer := congrArg (fun v : Fin p → ℝ ↦ v j)
    (Matrix.mulVec_cramer (wronskianMatrix S φ t) e_last)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, wronskianMatrix_apply,
    ← wronskianReplaced_eq_cramer, ← wronskian_apply, e_last] at hcramer
  have hfactor : (∑ k : Fin p, iteratedDerivWithin (j : ℕ) (φ k) S t *
      ((wronskianReplaced S φ k t * b t) / (a (Fin.last p) t * wronskian S φ t))) =
      (∑ k : Fin p, iteratedDerivWithin (j : ℕ) (φ k) S t * wronskianReplaced S φ k t) *
        (b t / (a (Fin.last p) t * wronskian S φ t)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor, hcramer]; split_ifs with hj
  · field_simp [hap, hW]
  · ring

section CompactIntervalHelpers

variable {p : ℕ} {α β x₀ : ℝ} {a : Fin (p + 1) → ℝ → ℝ} {b : ℝ → ℝ}

private lemma continuous_companionMatrix_projIcc (hαβ : α < β)
    (ha : ∀ i, ContinuousOn (a i) (Set.Icc α β))
    (hap : ∀ x ∈ Set.Icc α β, a (Fin.last p) x ≠ 0) :
    Continuous (companionMatrix fun i x ↦ a i (Set.projIcc α β hαβ.le x)) := by
  have ha_ext : ∀ i, Continuous (fun x ↦ a i (Set.projIcc α β hαβ.le x)) := fun i ↦
    (ha i).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  refine continuous_matrix fun i j ↦ ?_
  dsimp only [companionMatrix, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact (ha_ext j.castSucc).neg.div (ha_ext (Fin.last p))
      fun x ↦ hap _ (Subtype.mem (Set.projIcc α β hαβ.le x))

private lemma exists_fundamental_basis_Icc (hp : 0 < p) (hαβ : α < β)
    (hx₀ : x₀ ∈ Set.Icc α β) (ha : ∀ i, ContinuousOn (a i) (Set.Icc α β))
    (hap : ∀ x ∈ Set.Icc α β, a (Fin.last p) x ≠ 0) :
    let J : Set ℝ := Set.Icc α β
    ∃ φ : Fin p → ℝ → ℝ, (∀ k, ContDiffOn ℝ p (φ k) J) ∧
      (∀ k, ∀ x ∈ J, nthOrderLinearOpOn p a J (φ k) x = 0) ∧
      LinearIndependent ℝ (fun k ↦ J.domRestrict (φ k)) ∧ ∀ x ∈ J, wronskian J φ x ≠ 0 := by
  intro J
  have hJ_ud : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hαβ
  let a_ext : Fin (p + 1) → ℝ → ℝ := fun i x ↦ a i (Set.projIcc α β hαβ.le x)
  have ha_ext_cont : ∀ i, Continuous (a_ext i) := fun i ↦
    (ha i).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hap_ext : ∀ x : ℝ, a_ext (Fin.last p) x ≠ 0 :=
    fun x ↦ hap _ (Subtype.mem (Set.projIcc α β hαβ.le x))
  let C_ext : ℝ → Matrix (Fin p) (Fin p) ℝ := companionMatrix a_ext
  have hC_ext_cont : Continuous C_ext := continuous_companionMatrix_projIcc hαβ ha hap
  have hC_eq : ∀ x ∈ J, C_ext x = companionMatrix a x := fun x hx ↦ by
    ext i j; simp [C_ext, companionMatrix, a_ext, Set.projIcc_of_mem hαβ.le hx]
  let M : ℝ → (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := fun t ↦ matrixMulVecCLM (C_ext t)
  have hM_cont : Continuous M := continuous_matrixMulVecCLM hC_ext_cont
  let Y : Fin p → ℝ → (Fin p → ℝ) := fun k t ↦ TauCeti.linearPropagator M t x₀ (Pi.single k 1)
  have hY_x₀ : ∀ k, Y k x₀ = Pi.single k 1 := fun k ↦ by
    dsimp only [Y]; rw [TauCeti.linearPropagator_self hM_cont x₀]; rfl
  have hY_deriv : ∀ k t, HasDerivAt (Y k) ((C_ext t).mulVec (Y k t)) t := fun k t ↦ by
    have hd := TauCeti.hasDerivAt_linearPropagator_apply hM_cont x₀ (Pi.single k 1) t
    dsimp only [M] at hd; rwa [matrixMulVecCLM_apply] at hd
  have hY_cont : ∀ k, Continuous (Y k) := fun k ↦
    Differentiable.continuous fun t ↦ (hY_deriv k t).differentiableAt
  let φ : Fin p → ℝ → ℝ := fun k t ↦ Y k t ⟨0, hp⟩
  have hY_cd : ∀ (k : Fin p) (d m : ℕ) (hm : m + (d + 1) = p),
      ContDiff ℝ (d + 1 : ℕ) (fun t ↦ Y k t ⟨m, by omega⟩) := by
    intro k d
    induction d with
    | zero =>
      intro m hm
      have hlast : ¬ (m + 1 < p) := by omega
      have hd : ∀ t, HasDerivAt (fun s ↦ Y k s ⟨m, by omega⟩)
          (∑ j : Fin p, (-a_ext j.castSucc t / a_ext (Fin.last p) t) * Y k t j) t := fun t ↦ by
        have hi := (hasDerivAt_pi.mp (hY_deriv k t)) ⟨m, by omega⟩
        dsimp only [C_ext] at hi
        rwa [companionMatrix_mulVec_last a_ext t (Y k t) hlast] at hi
      refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
      rw [funext fun t ↦ (hd t).deriv]
      exact continuous_finsetSum _ fun j _ ↦
        ((ha_ext_cont j.castSucc).neg.div (ha_ext_cont (Fin.last p)) hap_ext).mul
          ((continuous_pi_iff.mp (hY_cont k)) j)
    | succ d ih =>
      intro m hm
      have hlt : m + 1 < p := by omega
      have hd : ∀ t, HasDerivAt (fun s ↦ Y k s ⟨m, by omega⟩) (Y k t ⟨m + 1, hlt⟩) t := fun t ↦ by
        have hi := (hasDerivAt_pi.mp (hY_deriv k t)) ⟨m, by omega⟩
        dsimp only [C_ext] at hi; rwa [companionMatrix_mulVec_lt a_ext t (Y k t) hlt] at hi
      rw [show ((d + 1 + 1 : ℕ) : ℕ∞ω) = (d + 1 : ℕ) + 1 by norm_cast, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
      rw [funext fun t ↦ (hd t).deriv]; exact ih (m + 1) (by omega)
  have hφ_cd : ∀ k : Fin p, ContDiff ℝ p (φ k) := fun k ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'; exact hY_cd k d 0 (by omega)
  have hφ_iter : ∀ (k : Fin p) (m : ℕ) (hm : m < p) (t : ℝ),
      iteratedDeriv m (φ k) t = Y k t ⟨m, hm⟩ := by
    intro k m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro hm t
      rw [iteratedDeriv_succ, funext fun s ↦ ih (Nat.lt_of_succ_lt hm) s]
      have hi := (hasDerivAt_pi.mp (hY_deriv k t)) ⟨m, Nat.lt_of_succ_lt hm⟩
      dsimp only [C_ext] at hi; rw [companionMatrix_mulVec_lt a_ext t (Y k t) hm] at hi
      exact hi.deriv
  have hφ_top : ∀ (k : Fin p) (t : ℝ), iteratedDeriv p (φ k) t =
      ∑ j : Fin p, (-a_ext j.castSucc t / a_ext (Fin.last p) t) * Y k t j := fun k t ↦ by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [iteratedDeriv_succ, funext fun s ↦ hφ_iter k q (Nat.lt_succ_self q) s]
    have hi := (hasDerivAt_pi.mp (hY_deriv k t)) ⟨q, Nat.lt_succ_self q⟩
    dsimp only [C_ext] at hi; rw [companionMatrix_mulVec_last a_ext t (Y k t) (lt_irrefl _)] at hi
    exact hi.deriv
  have hφ_within : ∀ (k : Fin p) (m : ℕ), m ≤ p → ∀ x ∈ J,
      iteratedDerivWithin m (φ k) J x = iteratedDeriv m (φ k) x := fun k m hm x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hJ_ud
      (((hφ_cd k).of_le (by exact_mod_cast hm)).contDiffAt) hx
  have hφ_sol : ∀ k, ∀ x ∈ J, nthOrderLinearOpOn p a J (φ k) x = 0 := by
    intro k x hx
    rw [nthOrderLinearOpOn_apply, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsub : (∑ j : Fin p, a j.castSucc x * iteratedDerivWithin (j : ℕ) (φ k) J x) =
        ∑ j : Fin p, a j.castSucc x * Y k x j := Finset.sum_congr rfl fun j _ ↦ by
      rw [hφ_within k j (le_of_lt j.isLt) x hx, hφ_iter k j j.isLt x]
    rw [hsub, hφ_within k p (le_refl p) x hx, hφ_top k x]
    have ha_eq : ∀ i, a_ext i x = a i x := fun i ↦ by simp [a_ext, Set.projIcc_of_mem hαβ.le hx]
    simp_rw [ha_eq]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnz : a (Fin.last p) x ≠ 0 := hap x hx
    field_simp [hnz]; ring
  have hW_eq_Y : ∀ x ∈ J, wronskianMatrix J φ x = Matrix.of fun i k ↦ Y k x i := fun x hx ↦ by
    ext i k
    rw [wronskianMatrix_apply, Matrix.of_apply, hφ_within k i (le_of_lt i.isLt) x hx,
      hφ_iter k i i.isLt x]
  have hW_x₀ : wronskianMatrix J φ x₀ = 1 := by
    rw [hW_eq_Y x₀ hx₀]; ext i k
    simp only [Matrix.of_apply, hY_x₀ k, Matrix.one_apply, Pi.single_apply]
  have hW_deriv : ∀ x ∈ J,
      HasDerivWithinAt (wronskianMatrix J φ) (companionMatrix a x * wronskianMatrix J φ x) J x := by
    intro x hx
    let Y_mat : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ Matrix.of fun i k ↦ Y k s i
    have hY_mat_deriv : HasDerivAt Y_mat (C_ext x * Y_mat x) x :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ by
        simpa [Y_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
          (hasDerivAt_pi.mp (hY_deriv k x)) i
    have hd := hY_mat_deriv.hasDerivWithinAt.congr (fun s hs ↦ hW_eq_Y s hs) (hW_eq_Y x hx)
    dsimp only [Y_mat] at hd; rwa [hC_eq x hx, ← hW_eq_Y x hx] at hd
  have hC_on : ContinuousOn (companionMatrix a) J :=
    hC_ext_cont.continuousOn.congr fun x hx ↦ (hC_eq x hx).symm
  have hW_ne : ∀ x ∈ J, wronskian J φ x ≠ 0 := fun x hx ↦ by
    rw [wronskian_apply]
    exact (Matrix.det_ne_zero_iff_of_hasDerivWithinAt_mul_left ordConnected_Icc hC_on
      hW_deriv hx₀ hx).mpr (by rw [hW_x₀, Matrix.det_one]; exact one_ne_zero)
  exact ⟨φ, fun k ↦ (hφ_cd k).contDiffOn, hφ_sol,
    linearIndependent_domRestrict_of_wronskian_ne_zero hJ_ud hx₀
      (fun k ↦ (hφ_cd k).contDiffOn) (hW_ne x₀ hx₀), hW_ne⟩

private lemma variationOfParameters_particular_Icc (hp : 0 < p) (hαβ : α < β)
    (hx₀ : x₀ ∈ Set.Icc α β) (ha : ∀ i, ContinuousOn (a i) (Set.Icc α β))
    (hb : ContinuousOn b (Set.Icc α β)) (hap : ∀ x ∈ Set.Icc α β, a (Fin.last p) x ≠ 0)
    {φ : Fin p → ℝ → ℝ} (hφ_cd : ∀ k, ContDiffOn ℝ p (φ k) (Set.Icc α β))
    (hφ_sol : ∀ k, ∀ x ∈ Set.Icc α β, nthOrderLinearOpOn p a (Set.Icc α β) (φ k) x = 0)
    (hW_ne : ∀ x ∈ Set.Icc α β, wronskian (Set.Icc α β) φ x ≠ 0) :
    let J : Set ℝ := Set.Icc α β
    let v' : Fin p → ℝ → ℝ := fun k t ↦
      (wronskianReplaced J φ k t * b t) / (a (Fin.last p) t * wronskian J φ t)
    let u_p : ℝ → ℝ := fun x ↦ ∑ k : Fin p, φ k x * ∫ t in x₀..x, v' k t
    ContDiffOn ℝ p u_p J ∧
    (∀ m < p, ∀ x ∈ J, iteratedDerivWithin m u_p J x =
      ∑ k : Fin p, iteratedDerivWithin m (φ k) J x * ∫ t in x₀..x, v' k t) ∧
    (∀ x ∈ J, iteratedDerivWithin p u_p J x =
      (∑ k : Fin p, iteratedDerivWithin p (φ k) J x * ∫ t in x₀..x, v' k t) +
        b x / a (Fin.last p) x) ∧
    (∀ j < p, iteratedDerivWithin j u_p J x₀ = 0) ∧
    ∀ x ∈ J, nthOrderLinearOpOn p a J u_p x = b x := by
  intro J v' u_p
  have hJ_ud : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hαβ
  have hφ_iter_cont : ∀ (k : Fin p) (m : ℕ), m ≤ p →
      ContinuousOn (iteratedDerivWithin m (φ k) J) J := fun k m hm ↦
    (hφ_cd k).continuousOn_iteratedDerivWithin (by exact_mod_cast hm) hJ_ud
  have hφ_iter_deriv : ∀ (k : Fin p) (m : ℕ), m < p → ∀ x ∈ J,
      HasDerivWithinAt (iteratedDerivWithin m (φ k) J)
        (iteratedDerivWithin (m + 1) (φ k) J x) J x := fun k m hm x hx ↦ by
    rw [iteratedDerivWithin_succ]
    exact ((hφ_cd k).differentiableOn_iteratedDerivWithin
      (by exact_mod_cast hm) hJ_ud x hx).hasDerivWithinAt
  have hW_cont : ContinuousOn (wronskian J φ) J :=
    continuous_id.matrix_det.comp_continuousOn <|
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ hφ_iter_cont k i (le_of_lt i.isLt)
  have hWk_cont : ∀ k : Fin p, ContinuousOn (wronskianReplaced J φ k) J := fun k ↦ by
    have hmat : ContinuousOn (fun t ↦ (wronskianMatrix J φ t).updateCol k
        (fun i ↦ if (i : ℕ) + 1 = p then 1 else 0)) J :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp only [Matrix.updateCol_self]; exact continuousOn_const
        · simp only [Matrix.updateCol_ne hjk, wronskianMatrix_apply]
          exact hφ_iter_cont j i (le_of_lt i.isLt)
    exact continuous_id.matrix_det.comp_continuousOn hmat
  have hv'_cont : ∀ k : Fin p, ContinuousOn (v' k) J := fun k ↦
    ((hWk_cont k).mul hb).div ((ha (Fin.last p)).mul hW_cont)
      (fun t ht ↦ mul_ne_zero (hap t ht) (hW_ne t ht))
  let v : Fin p → ℝ → ℝ := fun k x ↦ ∫ t in x₀..x, v' k t
  have hv_deriv : ∀ k : Fin p, ∀ x ∈ J, HasDerivWithinAt (v k) (v' k x) J x := by
    intro k x hx
    let vk_ext : ℝ → ℝ := fun s ↦ v' k (Set.projIcc α β hαβ.le s)
    have hvk_ext_cont : Continuous vk_ext :=
      (hv'_cont k).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun _ ↦ Subtype.mem _
    have hd : HasDerivWithinAt (fun s ↦ ∫ t in x₀..s, vk_ext t) (vk_ext x) J x :=
      (hvk_ext_cont.integral_hasStrictDerivAt x₀ x).hasDerivAt.hasDerivWithinAt
    have heq : ∀ s ∈ J, (∫ t in x₀..s, vk_ext t) = v k s := fun s hs ↦
      intervalIntegral.integral_congr fun t ht ↦ by
        simp [vk_ext, Set.projIcc_of_mem hαβ.le (ordConnected_Icc.uIcc_subset hx₀ hs ht)]
    have hxk : vk_ext x = v' k x := by simp [vk_ext, Set.projIcc_of_mem hαβ.le hx]
    exact (hxk ▸ hd).congr (fun s hs ↦ (heq s hs).symm) (heq x hx).symm
  have hv_cont : ∀ k : Fin p, ContinuousOn (v k) J := fun k x hx ↦
    (hv_deriv k x hx).continuousWithinAt
  let g : ℕ → ℝ → ℝ := fun m x ↦ ∑ k : Fin p, iteratedDerivWithin m (φ k) J x * v k x
  have hg_step : ∀ m : ℕ, m < p → ∀ x ∈ J,
      HasDerivWithinAt (g m)
        (g (m + 1) x + if m + 1 = p then b x / a (Fin.last p) x else 0) J x := by
    intro m hm x hx
    refine (HasDerivWithinAt.fun_sum fun k _ ↦
      (hφ_iter_deriv k m hm x hx).mul (hv_deriv k x hx)).congr_deriv ?_
    rw [Finset.sum_add_distrib]; congr 1
    simpa [v'] using sum_iteratedDerivWithin_mul_wronskianReplaced_div
      (hap x hx) (hW_ne x hx) ⟨m, hm⟩
  have hg_cd : ∀ (d m : ℕ), m + (d + 1) = p → ContDiffOn ℝ (d + 1 : ℕ) (g m) J := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hm_lt : m < p := by omega
      have htop_cont : ContinuousOn (fun x ↦ g (m + 1) x + b x / a (Fin.last p) x) J :=
        (continuousOn_finsetSum _ fun k _ ↦ (hφ_iter_cont k (m + 1) (by omega)).mul (hv_cont k)).add
          (hb.div (ha (Fin.last p)) hap)
      rw [Nat.zero_add, Nat.cast_one, contDiffOn_one_iff_derivWithin hJ_ud]
      refine ⟨fun x hx ↦ (hg_step m hm_lt x hx).differentiableWithinAt,
        htop_cont.congr fun x hx ↦ ?_⟩
      simpa [hm] using (hg_step m hm_lt x hx).derivWithin (hJ_ud x hx)
    | succ d ih =>
      intro m hm
      have hm_lt : m < p := by omega
      have hne : m + 1 ≠ p := by omega
      rw [show ((d + 1 + 1 : ℕ) : ℕ∞ω) = (d + 1 : ℕ) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hJ_ud]
      refine ⟨fun x hx ↦ (hg_step m hm_lt x hx).differentiableWithinAt, by simp,
        (ih (m + 1) (by omega)).congr fun x hx ↦ ?_⟩
      simpa [hne] using (hg_step m hm_lt x hx).derivWithin (hJ_ud x hx)
  have hu_p_eq_g0 : u_p = g 0 := by ext x; simp [u_p, g, v]
  have hu_p_cd : ContDiffOn ℝ p u_p J := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'; exact hu_p_eq_g0 ▸ hg_cd d 0 (by omega)
  have hu_p_iter_lt : ∀ m : ℕ, m < p → ∀ x ∈ J, iteratedDerivWithin m u_p J x = g m x := by
    intro m
    induction m with
    | zero => intro _ x _; simp [hu_p_eq_g0]
    | succ m ih =>
      intro hm x hx
      have hm_lt : m < p := Nat.lt_of_succ_lt hm
      rw [iteratedDerivWithin_succ, derivWithin_congr (fun s hs ↦ ih hm_lt s hs) (ih hm_lt x hx)]
      simpa [ne_of_lt hm] using (hg_step m hm_lt x hx).derivWithin (hJ_ud x hx)
  have hu_p_iter_top : ∀ x ∈ J,
      iteratedDerivWithin p u_p J x = g p x + b x / a (Fin.last p) x := fun x hx ↦ by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hq_lt : q < q + 1 := Nat.lt_succ_self q
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun s hs ↦ hu_p_iter_lt q hq_lt s hs)
      (hu_p_iter_lt q hq_lt x hx)]
    simpa using (hg_step q hq_lt x hx).derivWithin (hJ_ud x hx)
  refine ⟨hu_p_cd, hu_p_iter_lt, hu_p_iter_top, fun j hj ↦ by simp [hu_p_iter_lt j hj x₀ hx₀, g, v],
    fun x hx ↦ ?_⟩
  rw [nthOrderLinearOpOn_apply, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
  have hsub : (∑ j : Fin p, a j.castSucc x * iteratedDerivWithin (j : ℕ) u_p J x) =
      ∑ j : Fin p, a j.castSucc x * g (j : ℕ) x :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hu_p_iter_lt j j.isLt x hx]
  rw [hsub, hu_p_iter_top x hx, mul_add]
  have hhom_part : (∑ j : Fin p, a j.castSucc x * g (j : ℕ) x) + a (Fin.last p) x * g p x =
      ∑ k : Fin p, nthOrderLinearOpOn p a J (φ k) x * v k x := by
    simp only [g, Finset.mul_sum, nthOrderLinearOpOn_apply, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  rw [← add_assoc, hhom_part, Finset.sum_eq_zero fun k _ ↦ by rw [hφ_sol k x hx, zero_mul],
    zero_add, mul_div_cancel₀ _ (hap x hx)]

private lemma existsUnique_general_solution_Icc (hp : 0 < p) (hαβ : α < β)
    (hx₀ : x₀ ∈ Set.Icc α β) (ha : ∀ i, ContinuousOn (a i) (Set.Icc α β))
    (hap : ∀ x ∈ Set.Icc α β, a (Fin.last p) x ≠ 0) {φ : Fin p → ℝ → ℝ}
    (hφ_cd : ∀ k, ContDiffOn ℝ p (φ k) (Set.Icc α β))
    (hφ_sol : ∀ k, ∀ x ∈ Set.Icc α β, nthOrderLinearOpOn p a (Set.Icc α β) (φ k) x = 0)
    (hWx₀ : wronskian (Set.Icc α β) φ x₀ ≠ 0) {u_p u : ℝ → ℝ}
    (hu_p_cd : ContDiffOn ℝ p u_p (Set.Icc α β))
    (hu_p_sol : ∀ x ∈ Set.Icc α β, nthOrderLinearOpOn p a (Set.Icc α β) u_p x = b x)
    (hu_cd : ContDiffOn ℝ p u (Set.Icc α β))
    (hu_sol : ∀ x ∈ Set.Icc α β, nthOrderLinearOpOn p a (Set.Icc α β) u x = b x) :
    ∃! c : Fin p → ℝ, ∀ x ∈ Set.Icc α β, u x = u_p x + ∑ k : Fin p, c k * φ k x := by
  let J : Set ℝ := Set.Icc α β
  have hJ_ud : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hαβ
  let C_ext : ℝ → Matrix (Fin p) (Fin p) ℝ :=
    companionMatrix fun i x ↦ a i (Set.projIcc α β hαβ.le x)
  have hC_eq : ∀ x ∈ J, C_ext x = companionMatrix a x := fun x hx ↦ by
    ext i j; simp [C_ext, companionMatrix, Set.projIcc_of_mem hαβ.le hx]
  let M : ℝ → (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := fun t ↦ matrixMulVecCLM (C_ext t)
  have hM_cont : Continuous M :=
    continuous_matrixMulVecCLM (continuous_companionMatrix_projIcc hαβ ha hap)
  let w : ℝ → ℝ := u - u_p
  have hw_cd : ContDiffOn ℝ p w J := hu_cd.sub hu_p_cd
  have hw_sol : ∀ x ∈ J, nthOrderLinearOpOn p a J w x = 0 := fun x hx ↦ by
    rw [nthOrderLinearOpOn_sub a hJ_ud hx hu_cd hu_p_cd, hu_sol x hx, hu_p_sol x hx, sub_self]
  let w₀ : Fin p → ℝ := fun i ↦ iteratedDerivWithin (i : ℕ) w J x₀
  have hW_unit : IsUnit (wronskianMatrix J φ x₀).det := isUnit_iff_ne_zero.mpr hWx₀
  let c₀ : Fin p → ℝ := ((wronskianMatrix J φ x₀)⁻¹).mulVec w₀
  have hWc₀ : (wronskianMatrix J φ x₀).mulVec c₀ = w₀ := by
    dsimp only [c₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hW_unit, Matrix.one_mulVec]
  refine ⟨c₀, ?_, ?_⟩
  · let z : ℝ → ℝ := fun x ↦ w x - ∑ k : Fin p, c₀ k * φ k x
    have hcomb_cd : ContDiffOn ℝ p (fun x ↦ ∑ k : Fin p, c₀ k * φ k x) J :=
      ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hφ_cd k)
    have hz_cd : ContDiffOn ℝ p z J := hw_cd.sub hcomb_cd
    have hz_sol : ∀ x ∈ J, nthOrderLinearOpOn p a J z x = 0 := fun x hx ↦ by
      change nthOrderLinearOpOn p a J (w - fun s ↦ ∑ k : Fin p, c₀ k * φ k s) x = 0
      rw [nthOrderLinearOpOn_sub a hJ_ud hx hw_cd hcomb_cd, hw_sol x hx,
        nthOrderLinearOpOn_linearComb a hJ_ud c₀ hφ_cd hx, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hφ_sol k x hx, mul_zero]
    have hz_init : ∀ i : Fin p, iteratedDerivWithin (i : ℕ) z J x₀ = 0 := fun i ↦ by
      have hi_le : ((i : ℕ) : ℕ∞ω) ≤ (p : ℕ∞ω) := by exact_mod_cast le_of_lt i.isLt
      change iteratedDerivWithin (i : ℕ) (w - fun s ↦ ∑ k : Fin p, c₀ k * φ k s) J x₀ = 0
      rw [iteratedDerivWithin_sub hx₀ hJ_ud ((hw_cd.of_le hi_le) x₀ hx₀)
        ((hcomb_cd.of_le hi_le) x₀ hx₀),
        ← wronskianMatrix_mulVec_eq_iteratedDerivWithin_sum hJ_ud hx₀ hφ_cd c₀ i,
        congrFun hWc₀ i, sub_self]
    let Z : ℝ → (Fin p → ℝ) := fun s i ↦ iteratedDerivWithin (i : ℕ) z J s
    have hZ_deriv : ∀ s ∈ J, HasDerivWithinAt Z (M s (Z s)) J s := fun s hs ↦ by
      rw [hasDerivWithinAt_pi]; intro i
      have hd : HasDerivWithinAt (fun τ ↦ Z τ i) (iteratedDerivWithin ((i : ℕ) + 1) z J s) J s := by
        rw [iteratedDerivWithin_succ]
        exact (hz_cd.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast i.isLt) hJ_ud s hs).hasDerivWithinAt
      refine hd.congr_deriv ?_
      rw [show M s (Z s) = (companionMatrix a s).mulVec (Z s) by
        dsimp only [M]; rw [matrixMulVecCLM_apply, hC_eq s hs]]
      by_cases hlt : (i : ℕ) + 1 < p
      · rw [companionMatrix_mulVec_lt a s (Z s) hlt]
      · have hip : (i : ℕ) + 1 = p := by omega
        rw [companionMatrix_mulVec_last a s (Z s) hlt, hip]
        have hzs := hz_sol s hs
        rw [nthOrderLinearOpOn_apply, Fin.sum_univ_castSucc] at hzs
        simp only [Fin.val_castSucc, Fin.val_last] at hzs
        have htop_eq : iteratedDerivWithin p z J s =
            -(∑ j : Fin p, a j.castSucc s * Z s j) / a (Fin.last p) s :=
          eq_div_of_mul_eq (hap s hs) (by linarith)
        rw [htop_eq, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    intro x hx
    have hZx : Z x = 0 :=
      eq_zero_of_hasDerivWithinAt_clm hM_cont (convex_Icc α β) hx₀ (funext hz_init) hZ_deriv hx
    have hzx : z x = 0 := by simpa [Z] using congrFun hZx ⟨0, hp⟩
    dsimp only [z, w, Pi.sub_apply] at hzx; linarith
  · intro c hc
    have hsum_eq : Set.EqOn (fun x ↦ ∑ k : Fin p, c k * φ k x) w J := fun x hx ↦ by
      simp only [w, Pi.sub_apply]; linarith [hc x hx]
    have hmulVec_c : (wronskianMatrix J φ x₀).mulVec c = w₀ := by
      ext i
      rw [wronskianMatrix_mulVec_eq_iteratedDerivWithin_sum hJ_ud hx₀ hφ_cd c i,
        iteratedDerivWithin_congr hsum_eq hx₀]
    have hmulVec_diff : (wronskianMatrix J φ x₀).mulVec (c - c₀) = 0 := by
      rw [Matrix.mulVec_sub, hmulVec_c, hWc₀, sub_self]
    have hdiff0 := Matrix.eq_zero_of_mulVec_eq_zero hWx₀ hmulVec_diff
    exact funext fun k ↦ sub_eq_zero.mp (congrFun hdiff0 k)

end CompactIntervalHelpers

/-- **Sharp Coddington variation-of-parameters and general-solution theorem.** Let $p > 0$,
$\alpha < \beta$, $J = [\alpha, \beta]$, $x_0 \in J$, and let $a_0, \dots, a_p, b : \mathbb{R} \to
\mathbb{R}$ be continuous on $J$ with $a_p(x) \ne 0$ for all $x \in J$. Then:
1. There exists a $p$-element homogeneous basis $\varphi : \mathrm{Fin}\,p \to \mathbb{R} \to
   \mathbb{R}$ of class $C^p(J)$ solving $L(\varphi_k) = 0$ on $J$, whose domain restrictions to $J$
   are $\mathbb{R}$-linearly independent and whose Wronskian $W(\varphi)(x)$ is nonzero on $J$.
2. For every $p$-element $C^p(J)$ homogeneous family $\varphi$ with $W(\varphi)(x) \ne 0$ on $J$,
   its domain restrictions to $J$ are $\mathbb{R}$-linearly independent, the particular integral
   $u_p(x) := \sum_{k=0}^{p-1} \varphi_k(x) \int_{x_0}^x \frac{W_k(\varphi)(t) b(t)}{a_p(t)
   W(\varphi)(t)}\,dt$ belongs to $C^p(J)$, satisfies $u_p^{(j)}(x_0) = 0$ for all $j < p$, and
   solves $L(u_p) = b$ on $J$, and every $u \in C^p(J)$ solving $L(u) = b$ on $J$ admits a unique
   coefficient tuple $c : \mathrm{Fin}\,p \to \mathbb{R}$ such that
   $u(x) = u_p(x) + \sum_{k=0}^{p-1} c_k \varphi_k(x)$ for all $x \in J$. -/
theorem coddington_variation_of_parameters {p : ℕ} (hp : 0 < p) {α β x₀ : ℝ}
    (hαβ : α < β) (hx₀ : x₀ ∈ Set.Icc α β) {a : Fin (p + 1) → ℝ → ℝ} {b : ℝ → ℝ}
    (ha : ∀ i, ContinuousOn (a i) (Set.Icc α β)) (hb : ContinuousOn b (Set.Icc α β))
    (hap : ∀ x ∈ Set.Icc α β, a (Fin.last p) x ≠ 0) :
    let J : Set ℝ := Set.Icc α β
    (∃ φ : Fin p → ℝ → ℝ, (∀ k, ContDiffOn ℝ p (φ k) J) ∧
      (∀ k, ∀ x ∈ J, nthOrderLinearOpOn p a J (φ k) x = 0) ∧
      LinearIndependent ℝ (fun k ↦ J.domRestrict (φ k)) ∧ ∀ x ∈ J, wronskian J φ x ≠ 0) ∧
    (∀ φ : Fin p → ℝ → ℝ, (∀ k, ContDiffOn ℝ p (φ k) J) →
      (∀ k, ∀ x ∈ J, nthOrderLinearOpOn p a J (φ k) x = 0) →
      (∀ x ∈ J, wronskian J φ x ≠ 0) →
      let u_p : ℝ → ℝ := fun x ↦
        ∑ k : Fin p, φ k x * ∫ t in x₀..x,
          (wronskianReplaced J φ k t * b t) / (a (Fin.last p) t * wronskian J φ t)
      LinearIndependent ℝ (fun k ↦ J.domRestrict (φ k)) ∧ ContDiffOn ℝ p u_p J ∧
      (∀ j < p, iteratedDerivWithin j u_p J x₀ = 0) ∧
      (∀ x ∈ J, nthOrderLinearOpOn p a J u_p x = b x) ∧
      ∀ u : ℝ → ℝ, ContDiffOn ℝ p u J → (∀ x ∈ J, nthOrderLinearOpOn p a J u x = b x) →
        ∃! c : Fin p → ℝ, ∀ x ∈ J, u x = u_p x + ∑ k : Fin p, c k * φ k x) := by
  refine ⟨exists_fundamental_basis_Icc hp hαβ hx₀ ha hap, ?_⟩
  intro φ hφ_cd hφ_sol hW_ne u_p
  obtain ⟨hu_p_cd, -, -, hu_p_init, hu_p_sol⟩ :=
    variationOfParameters_particular_Icc hp hαβ hx₀ ha hb hap hφ_cd hφ_sol hW_ne
  exact ⟨linearIndependent_domRestrict_of_wronskian_ne_zero (uniqueDiffOn_Icc hαβ) hx₀ hφ_cd
      (hW_ne x₀ hx₀),
    hu_p_cd, hu_p_init, hu_p_sol,
    fun u hu_cd hu_sol ↦ existsUnique_general_solution_Icc hp hαβ hx₀ ha hap hφ_cd hφ_sol
      (hW_ne x₀ hx₀) hu_p_cd hu_p_sol hu_cd hu_sol⟩

end CoddingtonVariationOfParameters

/-! ### 4. Second-Order Zero-Jet Specialization on $[0, \varepsilon]$ -/

section SecondOrderZeroJetRepresentation

@[simp high]
theorem wronskian_two_apply (S : Set ℝ) (Φ : Fin 2 → ℝ → ℝ) (x : ℝ) :
    wronskian S Φ x = Φ 0 x * derivWithin (Φ 1) S x - derivWithin (Φ 0) S x * Φ 1 x := by
  simp only [wronskian_apply, wronskianMatrix_def, Matrix.det_fin_two, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, iteratedDerivWithin_zero, iteratedDerivWithin_one]
  ring

@[simp high]
theorem wronskianReplaced_two_zero (S : Set ℝ) (Φ : Fin 2 → ℝ → ℝ) (x : ℝ) :
    wronskianReplaced S Φ 0 x = -Φ 1 x := by
  simp only [wronskianReplaced_apply, Matrix.det_fin_two, Matrix.updateCol_apply, Fin.val_zero,
    Fin.val_one, ↓reduceIte, one_ne_zero, Nat.reduceEqDiff, wronskianMatrix_apply,
    iteratedDerivWithin_zero]
  ring

@[simp high]
theorem wronskianReplaced_two_one (S : Set ℝ) (Φ : Fin 2 → ℝ → ℝ) (x : ℝ) :
    wronskianReplaced S Φ 1 x = Φ 0 x := by
  simp only [wronskianReplaced_apply, Matrix.det_fin_two, Matrix.updateCol_apply, Fin.val_zero,
    Fin.val_one, ↓reduceIte, zero_ne_one, Nat.reduceEqDiff, wronskianMatrix_apply,
    iteratedDerivWithin_zero]
  ring

/-- Pointwise orthogonality $\Phi_0(x) W_0(x) + \Phi_1(x) W_1(x) = 0$ for any pair
$\Phi : \mathrm{Fin}\,2 \to \mathbb{R} \to \mathbb{R}$. -/
theorem sum_mul_wronskianReplaced_two_eq_zero (S : Set ℝ) (Φ : Fin 2 → ℝ → ℝ) (x : ℝ) :
    Φ 0 x * wronskianReplaced S Φ 0 x + Φ 1 x * wronskianReplaced S Φ 1 x = 0 := by
  rw [wronskianReplaced_two_zero, wronskianReplaced_two_one]
  ring

/-- Existence of a $C^2[0, \varepsilon]$ homogeneous fundamental pair $\Phi = (\Phi_0, \Phi_1)$
with nonvanishing Wronskian for the second-order operator $d u'' + \gamma u = 0$ on
$J = [0, \varepsilon]$ ($0 < \varepsilon$, $d \ne 0$). -/
theorem exists_secondOrder_fundamentalPair {ε d : ℝ} (hε : 0 < ε) (hd : d ≠ 0)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Set.Icc 0 ε)) :
    let J : Set ℝ := Set.Icc 0 ε
    ∃ Φ : Fin 2 → ℝ → ℝ, (∀ k, ContDiffOn ℝ 2 (Φ k) J) ∧
      (∀ k, ∀ θ ∈ J, d * iteratedDerivWithin 2 (Φ k) J θ + γ θ * Φ k θ = 0) ∧
      LinearIndependent ℝ (fun k ↦ J.domRestrict (Φ k)) ∧ ∀ θ ∈ J, wronskian J Φ θ ≠ 0 := by
  let J : Set ℝ := Set.Icc 0 ε
  let a : Fin 3 → ℝ → ℝ := ![γ, 0, fun _ ↦ d]
  have ha : ∀ i, ContinuousOn (a i) J := fun i ↦ by
    fin_cases i <;> [exact hγ; exact continuousOn_const; exact continuousOn_const]
  obtain ⟨Φ, hΦ_cd, hΦ_sol, hΦ_li, hW⟩ :=
    exists_fundamental_basis_Icc (p := 2) Nat.zero_lt_two hε ⟨le_refl 0, hε.le⟩ ha
      (fun _ _ ↦ by simpa [a] using hd)
  refine ⟨Φ, hΦ_cd, fun k θ hθ ↦ ?_, hΦ_li, hW⟩
  have h := hΦ_sol k θ hθ
  rw [nthOrderLinearOpOn_two] at h
  simpa [a, add_comm] using h

/-- **Second-order zero-jet variation-of-parameters representation on $[0, \varepsilon]$.**
For $0 < \varepsilon$, $d \ne 0$, $\gamma, g : \mathbb{R} \to \mathbb{R}$ continuous on
$J = [0, \varepsilon]$, and any $C^2(J)$ homogeneous fundamental pair
$\Phi : \mathrm{Fin}\,2 \to \mathbb{R} \to \mathbb{R}$ of $d u'' + \gamma u = 0$ with
$W(\Phi)(\theta) \ne 0$ on $J$, the particular integral
$u_p(\theta) := \sum_{k=0}^1 \Phi_k(\theta) \int_0^\theta
\frac{W_k(\Phi)(s) g(s)}{d\,W(\Phi)(s)}\,ds$
belongs to $C^2(J)$, satisfies $u_p(0) = 0$ and $u_p'(0) = 0$, solves
$d u_p''(\theta) + \gamma(\theta) u_p(\theta) = g(\theta)$ on $J$, is the unique $C^2(J)$ solution
with vanishing value and first derivative at $0$, and satisfies the explicit first- and
second-derivative formulas on $J$. -/
theorem coddington_secondOrder_zeroJet_representation {ε d : ℝ} (hε : 0 < ε) (hd : d ≠ 0)
    {γ g : ℝ → ℝ} (hγ : ContinuousOn γ (Set.Icc 0 ε)) (hg : ContinuousOn g (Set.Icc 0 ε))
    {Φ : Fin 2 → ℝ → ℝ} (hΦ : ∀ k, ContDiffOn ℝ 2 (Φ k) (Set.Icc 0 ε))
    (hΦ_sol : ∀ k, ∀ θ ∈ Set.Icc 0 ε,
      d * iteratedDerivWithin 2 (Φ k) (Set.Icc 0 ε) θ + γ θ * Φ k θ = 0)
    (hW : ∀ θ ∈ Set.Icc 0 ε, wronskian (Set.Icc 0 ε) Φ θ ≠ 0) :
    let J : Set ℝ := Set.Icc 0 ε
    let u_p : ℝ → ℝ := fun θ ↦
      ∑ k : Fin 2, Φ k θ * ∫ s in (0 : ℝ)..θ,
        (wronskianReplaced J Φ k s * g s) / (d * wronskian J Φ s)
    ContDiffOn ℝ 2 u_p J ∧ u_p 0 = 0 ∧ derivWithin u_p J 0 = 0 ∧
    (∀ θ ∈ J, d * iteratedDerivWithin 2 u_p J θ + γ θ * u_p θ = g θ) ∧
    (∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u J → u 0 = 0 → derivWithin u J 0 = 0 →
      (∀ θ ∈ J, d * iteratedDerivWithin 2 u J θ + γ θ * u θ = g θ) → Set.EqOn u u_p J) ∧
    (∀ θ ∈ J, derivWithin u_p J θ =
      ∑ k : Fin 2, derivWithin (Φ k) J θ * ∫ s in (0 : ℝ)..θ,
        (wronskianReplaced J Φ k s * g s) / (d * wronskian J Φ s)) ∧
    (∀ θ ∈ J, iteratedDerivWithin 2 u_p J θ =
      ∑ k : Fin 2, (iteratedDerivWithin 2 (Φ k) J θ *
        (∫ s in (0 : ℝ)..θ, (wronskianReplaced J Φ k s * g s) / (d * wronskian J Φ s)) +
        (derivWithin (Φ k) J θ * wronskianReplaced J Φ k θ * g θ) /
          (d * wronskian J Φ θ))) := by
  intro J u_p
  have h0J : (0 : ℝ) ∈ J := ⟨le_refl 0, hε.le⟩
  let a : Fin 3 → ℝ → ℝ := ![γ, 0, fun _ ↦ d]
  have ha : ∀ i, ContinuousOn (a i) J := fun i ↦ by
    fin_cases i <;> [exact hγ; exact continuousOn_const; exact continuousOn_const]
  have ha2 : a (Fin.last 2) = fun _ ↦ d := rfl
  have hap : ∀ θ ∈ J, a (Fin.last 2) θ ≠ 0 := fun _ _ ↦ by rw [ha2]; exact hd
  have hL_eq : ∀ (u : ℝ → ℝ) (θ : ℝ),
      nthOrderLinearOpOn 2 a J u θ = d * iteratedDerivWithin 2 u J θ + γ θ * u θ := fun u θ ↦ by
    rw [nthOrderLinearOpOn_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply, zero_mul, add_zero]
    ring
  have hΦ_op : ∀ k, ∀ θ ∈ J, nthOrderLinearOpOn 2 a J (Φ k) θ = 0 := fun k θ hθ ↦ by
    rw [hL_eq, hΦ_sol k θ hθ]
  obtain ⟨hu_p_cd, hu_p_lt, hu_p_top, hu_p_init, hu_p_op⟩ :=
    variationOfParameters_particular_Icc Nat.zero_lt_two hε h0J ha hg hap hΦ hΦ_op hW
  change ContDiffOn ℝ 2 u_p J at hu_p_cd
  have hu_p0 : u_p 0 = 0 := by simp [u_p]
  have hdu_p0 : derivWithin u_p J 0 = 0 := by
    rw [← iteratedDerivWithin_one]; exact hu_p_init 1 one_lt_two
  refine ⟨hu_p_cd, hu_p0, hdu_p0, fun θ hθ ↦ by rw [← hL_eq]; exact hu_p_op θ hθ, ?_, ?_, ?_⟩
  · intro u hu_cd hu0 hdu0 hu_sol
    obtain ⟨c, hc, -⟩ := existsUnique_general_solution_Icc Nat.zero_lt_two hε h0J ha hap
      hΦ hΦ_op (hW 0 h0J) hu_p_cd hu_p_op hu_cd (fun θ hθ ↦ by rw [hL_eq, hu_sol θ hθ])
    have hsum_eq : Set.EqOn (fun θ ↦ ∑ k : Fin 2, c k * Φ k θ) (u - u_p) J := fun θ hθ ↦ by
      simp only [Pi.sub_apply]; linarith [hc θ hθ]
    have hWc : (wronskianMatrix J Φ 0).mulVec c = 0 := by
      ext i
      rw [wronskianMatrix_mulVec_eq_iteratedDerivWithin_sum (uniqueDiffOn_Icc hε) h0J hΦ c i,
        iteratedDerivWithin_congr hsum_eq h0J]
      fin_cases i
      · simp [hu0, hu_p0]
      · simp only [iteratedDerivWithin_one, Pi.zero_apply]
        change derivWithin (u - u_p) J 0 = 0
        rw [derivWithin_sub ((hu_cd.differentiableOn (by norm_num)) 0 h0J)
          ((hu_p_cd.differentiableOn (by norm_num)) 0 h0J), hdu0, hdu_p0, sub_self]
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hW 0 h0J) hWc
    exact fun θ hθ ↦ by simpa [hc0] using hc θ hθ
  · intro θ hθ
    have h1 := hu_p_lt 1 one_lt_two θ hθ
    rw [iteratedDerivWithin_one] at h1
    simpa only [J, u_p, ha2, iteratedDerivWithin_one] using h1
  · intro θ hθ
    have htop := hu_p_top θ hθ
    have hcramer := sum_iteratedDerivWithin_mul_wronskianReplaced_div
      (a := a) (b := g) (hap θ hθ) (hW θ hθ) ⟨1, one_lt_two⟩
    simp only [ha2, Nat.reduceAdd, ↓reduceIte, iteratedDerivWithin_one] at htop hcramer
    change iteratedDerivWithin 2 u_p J θ =
      (∑ k : Fin 2, iteratedDerivWithin 2 (Φ k) J θ *
        ∫ s in (0 : ℝ)..θ, (wronskianReplaced J Φ k s * g s) / (d * wronskian J Φ s)) +
      g θ / d at htop
    change (∑ k : Fin 2, derivWithin (Φ k) J θ *
      ((wronskianReplaced J Φ k θ * g θ) / (d * wronskian J Φ θ))) = g θ / d at hcramer
    rw [htop, ← hcramer, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring

end SecondOrderZeroJetRepresentation

end Papers.arxiv_2506_08016

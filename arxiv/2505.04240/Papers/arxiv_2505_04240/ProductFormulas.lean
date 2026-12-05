module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A Lane, Dan E Browne, "Ordering
   Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas",
   arXiv:2505.04240, https://arxiv.org/abs/2505.04240. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04240.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Filter

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Lie–Trotter, Strang Splitting, and Sharp Second-Order Commutator Error Bounds

Analytical product-formula theorems for Matthew A Lane and Dan E Browne,
*Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas*
(`arXiv:2505.04240`), covering the Lie–Trotter and simple Suzuki product formulas in Section 1
(`eq:lie-trotter`, `eq:simple_suzuki`, `main.tex:46-75`) and the local commutator error bound in
Section 2.2 (`eq:step_error`, `main.tex:157-162`).

## Main results

* `Papers.arxiv_2505_04240.norm_pow_sub_pow_le_of_mem_unitary`: linear telescoping bound
  `‖U^r - V^r‖ ≤ r * ‖U - V‖` for unitary operators (`main.tex:54`, `75`).
* `Papers.arxiv_2505_04240.norm_lieTrotterStep₂_sub_timeEvol_le` and
  `norm_lieTrotterStep₂_pow_sub_timeEvol_le`: sharp `O(δt^2)` local and `O(t^2 / r)` global
  Lie–Trotter commutator bounds (`main.tex:53-54`).
* `Papers.arxiv_2505_04240.tendsto_lieTrotter`: Lie–Trotter product formula
  `e^{A+B} = lim_{r→∞} (e^{A/r} e^{B/r})^r` (`eq:lie-trotter`, `main.tex:46-48`).
* `Papers.arxiv_2505_04240.norm_timeEvol_add_sub_strangStep_le_sharp` and
  `norm_timeEvol_add_sub_strangStep_le`: sharp `(δt^3 / 24) (‖[A,[A,B]]‖ + 2‖[B,[A,B]]‖)`
  bound and verbatim `eq:step_error` (`main.tex:158-161`).
* `Papers.arxiv_2505_04240.norm_strangStep_pow_sub_timeEvol_le`: global `O(t^3 / r^2)` bound
  for symmetric Strang splitting (`main.tex:75`).
* `Papers.arxiv_2505_04240.tendsto_simple_suzuki`: symmetric Strang splitting product formula
  `e^{A+B} = lim_{r→∞} (e^{A/(2r)} e^{B/r} e^{A/(2r)})^r` (`eq:simple_suzuki`, `main.tex:62-64`).
-/

public section

namespace Papers.arxiv_2505_04240

open NormedSpace Filter
open scoped Topology

section NormHelpers

variable {𝔸 : Type*}

/-- In any C⋆-algebra, `‖1‖ ≤ 1` (covering both nontrivial and subsingleton algebras). -/
theorem norm_one_le_one [CStarAlgebra 𝔸] : ‖(1 : 𝔸)‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := (1 : 𝔸))
  simp only [star_one, mul_one] at h
  nlinarith [norm_nonneg (1 : 𝔸)]

/-- General telescoping bound for powers in a normed ring:
if `‖U‖ ≤ M` and `‖V‖ ≤ M` with `0 ≤ M`, then `‖U^r - V^r‖ ≤ r * M^(r - 1) * ‖U - V‖`. -/
theorem norm_pow_sub_pow_le [NormedRing 𝔸] {U V : 𝔸} {M : ℝ} (hM : 0 ≤ M)
    (hU : ‖U‖ ≤ M) (hV : ‖V‖ ≤ M) (r : ℕ) :
    ‖U ^ r - V ^ r‖ ≤ (r : ℝ) * M ^ (r - 1) * ‖U - V‖ := by
  induction r with
  | zero =>
    simp only [pow_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [zero_add, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, le_refl]
    | succ m =>
      have hsplit : U ^ (m + 2) - V ^ (m + 2) =
          U * (U ^ (m + 1) - V ^ (m + 1)) + (U - V) * V ^ (m + 1) := by
        rw [pow_succ' U (m + 1), pow_succ' V (m + 1)]
        noncomm_ring
      have hVn : ‖V ^ (m + 1)‖ ≤ M ^ (m + 1) := by
        calc
          ‖V ^ (m + 1)‖ ≤ ‖V‖ ^ (m + 1) := norm_pow_le' V (Nat.succ_pos m)
          _ ≤ M ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg V) hV (m + 1)
      have h1 : ‖U * (U ^ (m + 1) - V ^ (m + 1))‖ ≤
          M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖U - V‖) := by
        calc
          ‖U * (U ^ (m + 1) - V ^ (m + 1))‖ ≤ ‖U‖ * ‖U ^ (m + 1) - V ^ (m + 1)‖ :=
            norm_mul_le _ _
          _ ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖U - V‖) :=
            mul_le_mul hU (by simpa only [Nat.add_sub_cancel] using ih)
              (norm_nonneg _) hM
      have h2 : ‖(U - V) * V ^ (m + 1)‖ ≤ ‖U - V‖ * M ^ (m + 1) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hVn (norm_nonneg _))
      have hsub : m + 2 - 1 = m + 1 := by omega
      calc
        ‖U ^ (m + 2) - V ^ (m + 2)‖
          = ‖U * (U ^ (m + 1) - V ^ (m + 1)) + (U - V) * V ^ (m + 1)‖ := by rw [hsplit]
        _ ≤ ‖U * (U ^ (m + 1) - V ^ (m + 1))‖ + ‖(U - V) * V ^ (m + 1)‖ := norm_add_le _ _
        _ ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖U - V‖) + ‖U - V‖ * M ^ (m + 1) :=
          add_le_add h1 h2
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 2 - 1) * ‖U - V‖ := by
          rw [hsub]
          push_cast
          ring

/-- Linear telescoping error accumulation for unitary operators (`main.tex:54`, `75`):
`‖U^r - V^r‖ ≤ r * ‖U - V‖`. -/
theorem norm_pow_sub_pow_le_of_mem_unitary [CStarAlgebra 𝔸] {U V : 𝔸}
    (hU : U ∈ unitary 𝔸) (hV : V ∈ unitary 𝔸) (r : ℕ) :
    ‖U ^ r - V ^ r‖ ≤ (r : ℝ) * ‖U - V‖ := by
  induction r with
  | zero =>
    simp only [pow_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    have hsplit : U ^ (n + 1) - V ^ (n + 1) = U * (U ^ n - V ^ n) + (U - V) * V ^ n := by
      rw [pow_succ' U n, pow_succ' V n]
      noncomm_ring
    have hVn : V ^ n ∈ unitary 𝔸 := Submonoid.pow_mem (unitary 𝔸) hV n
    calc
      ‖U ^ (n + 1) - V ^ (n + 1)‖
        = ‖U * (U ^ n - V ^ n) + (U - V) * V ^ n‖ := by rw [hsplit]
      _ ≤ ‖U * (U ^ n - V ^ n)‖ + ‖(U - V) * V ^ n‖ := norm_add_le _ _
      _ = ‖U ^ n - V ^ n‖ + ‖U - V‖ := by
        rw [CStarRing.norm_mem_unitary_mul _ hU, CStarRing.norm_mul_mem_unitary _ hVn]
      _ ≤ (n : ℝ) * ‖U - V‖ + ‖U - V‖ := add_le_add ih le_rfl
      _ = ((n + 1 : ℕ) : ℝ) * ‖U - V‖ := by
        push_cast
        ring

end NormHelpers

/-! ### Exponential Calculus, Duhamel Variation of Constants, and Adjoint Taylor Expansions -/

section ExponentialCalculus

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

private lemma real_smul_eq_ofReal_smul (t : ℝ) (X : 𝔸) :
    let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
    t • X = (t : ℂ) • X := by
  rfl

/-- Derivative of `u ↦ exp (u • X)` with `X` on the right. -/
theorem hasDerivAt_exp_real_smul (X : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp ((u : ℂ) • X)) (exp ((t : ℂ) • X) * X) t := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) X t

/-- Derivative of `u ↦ exp (u • X)` with `X` on the left. -/
theorem hasDerivAt_exp_real_smul' (X : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp ((u : ℂ) • X)) (X * exp ((t : ℂ) • X)) t := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t

private lemma hasDerivAt_const_sub_id (b s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ b - u) (-1) s := by
  have h : HasDerivAt (fun u : ℝ ↦ b - u) (0 - 1) s :=
    (hasDerivAt_const s b).sub (hasDerivAt_id' s)
  simpa only [zero_sub] using h

private lemma integral_zero_id (a : ℝ) : ∫ x in (0 : ℝ)..a, x = a ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun u : ℝ ↦ u * u / 2) x x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ u * u) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have h2 := h1.div_const 2
    convert h2 using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id.intervalIntegrable 0 a)
  rw [hftc]
  ring

private lemma integral_zero_sub_id (a : ℝ) : ∫ x in (0 : ℝ)..a, (a - x) = a ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun u : ℝ ↦ a * u - u * u / 2) (a - x) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ a * u) a x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
    have h2 : HasDerivAt (fun u : ℝ ↦ u * u / 2) x x := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u * u) (1 * x + x * 1) x :=
        (hasDerivAt_id' x).mul (hasDerivAt_id' x)
      convert hsq.div_const 2 using 1
      ring
    exact h1.sub h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 a)
  rw [hftc]
  ring

private lemma integral_zero_sq (a : ℝ) : ∫ x in (0 : ℝ)..a, x ^ 2 = a ^ 3 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun u : ℝ ↦ u * (u * u) / 3) (x ^ 2) x := by
    intro x _
    have hsq : HasDerivAt (fun u : ℝ ↦ u * u) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have hcb := (hasDerivAt_id' x).mul hsq
    convert hcb.div_const 3 using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 2).intervalIntegrable 0 a)
  rw [hftc]
  ring

private lemma hasDerivAt_exp_sub_real_smul (G : 𝔸) (b s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp (((b - u : ℝ) : ℂ) • G))
      (-(exp (((b - s : ℝ) : ℂ) • G) * G)) s := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  have h1 : HasDerivAt (fun u : ℝ ↦ b - u) (-1) s := hasDerivAt_const_sub_id b s
  have h2 : HasDerivAt (fun u : ℝ ↦ exp ((u : ℂ) • G)) (exp (((b - s : ℝ) : ℂ) • G) * G) (b - s) :=
    hasDerivAt_exp_real_smul G (b - s)
  have hcomp := h2.scomp s h1
  simpa only [Function.comp_def, neg_smul, one_smul] using hcomp

/-- Continuity of `u ↦ exp (u • X)` as a function `ℝ → 𝔸`. -/
theorem continuous_exp_real_smul (X : 𝔸) :
    Continuous (fun u : ℝ ↦ exp ((u : ℂ) • X)) := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  exact (differentiable_exp_smul_const ℝ X).continuous

/-- Norm bound `‖exp (t • X)‖ ≤ Real.exp (|t| * ‖X‖)` in a C⋆-algebra. -/
theorem norm_exp_real_smul_le (X : 𝔸) (t : ℝ) :
    ‖exp ((t : ℂ) • X)‖ ≤ Real.exp (|t| * ‖X‖) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have h := TauCeti.norm_exp_le_exp_norm norm_one_le_one ((t : ℂ) • X)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using h

/-- Duhamel variation-of-constants identity on `[a, b]`:
`f b - exp ((b - a) G) * f a = ∫ s in a..b, exp ((b - s) G) * (f' s - G * f s)`. -/
theorem duhamel_identity {f f' : ℝ → 𝔸} {G : 𝔸} {a b : ℝ}
    (hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt f (f' s) s)
    (hcont : ContinuousOn f' (Set.uIcc a b)) :
    f b - exp (((b - a : ℝ) : ℂ) • G) * f a =
      ∫ s in a..b, exp (((b - s : ℝ) : ℂ) • G) * (f' s - G * f s) := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  have hφderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ exp (((b - u : ℝ) : ℂ) • G) * f u)
        (exp (((b - s : ℝ) : ℂ) • G) * (f' s - G * f s)) s := by
    intro s hs
    have hmul := (hasDerivAt_exp_sub_real_smul G b s).mul (hderiv s hs)
    convert hmul using 1
    noncomm_ring
  have hfcont : ContinuousOn f (Set.uIcc a b) := fun s hs ↦
    (hderiv s hs).continuousAt.continuousWithinAt
  have hexpcont : Continuous (fun s : ℝ ↦ exp (((b - s : ℝ) : ℂ) • G)) :=
    (continuous_exp_real_smul G).comp (continuous_const.sub continuous_id)
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ exp (((b - s : ℝ) : ℂ) • G) * (f' s - G * f s)) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact hexpcont.continuousOn.mul (hcont.sub (continuousOn_const.mul hfcont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφderiv hint
  rw [hftc]
  simp only [sub_self, Complex.ofReal_zero, zero_smul, exp_zero, one_mul]

/-- Adjoint conjugation flow `u ↦ exp (u • U) * V * exp (-u • U)`. -/
private noncomputable def conjExp (U V : 𝔸) (u : ℝ) : 𝔸 :=
  exp ((u : ℂ) • U) * V * exp (((-u : ℝ) : ℂ) • U)

private lemma hasDerivAt_conjExp (U V : 𝔸) (t : ℝ) :
    HasDerivAt (conjExp U V) (conjExp U (comm U V) t) t := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  have hL : HasDerivAt (fun u : ℝ ↦ exp ((u : ℂ) • U) * V)
      ((exp ((t : ℂ) • U) * U) * V) t :=
    (hasDerivAt_exp_real_smul U t).mul_const V
  have hR : HasDerivAt (fun u : ℝ ↦ exp (((-u : ℝ) : ℂ) • U))
      (-(U * exp (((-t : ℝ) : ℂ) • U))) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
    have h2 := (hasDerivAt_exp_real_smul' U (-t)).scomp t h1
    simpa only [Function.comp_def, neg_smul, one_smul] using h2
  have hmul : HasDerivAt (conjExp U V)
      (exp ((t : ℂ) • U) * U * V * exp (((-t : ℝ) : ℂ) • U) +
        exp ((t : ℂ) • U) * V * -(U * exp (((-t : ℝ) : ℂ) • U))) t :=
    hL.mul hR
  convert hmul using 1
  unfold conjExp
  rw [comm_eq]
  noncomm_ring

private lemma continuous_conjExp (U V : 𝔸) : Continuous (conjExp U V) :=
  (((continuous_exp_real_smul U).mul continuous_const).mul
    ((continuous_exp_real_smul U).comp continuous_neg))

private lemma conjExp_sub_self (U V : 𝔸) (a : ℝ) :
    conjExp U V a - V = ∫ u in (0 : ℝ)..a, conjExp U (comm U V) u := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_conjExp U V s)
    ((continuous_conjExp U (comm U V)).intervalIntegrable 0 a)
  rw [hftc]
  simp only [conjExp, Complex.ofReal_zero, zero_smul, exp_zero, neg_zero, one_mul, mul_one]

private lemma conjExp_taylor_two (U V : 𝔸) (a : ℝ) :
    conjExp U V a - V - (a : ℂ) • comm U V =
      ∫ u in (0 : ℝ)..a, ((a - u : ℝ) : ℂ) • conjExp U (comm U (comm U V)) u := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ ↦ conjExp U V s + (a - s) • conjExp U (comm U V) s)
        (((a - u : ℝ) : ℂ) • conjExp U (comm U (comm U V)) u) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ ↦ a - s) (-1) u := hasDerivAt_const_sub_id a u
    have h2 := h1.smul (hasDerivAt_conjExp U (comm U V) u)
    have hsum := (hasDerivAt_conjExp U V u).add h2
    convert hsum using 1
    rw [neg_smul, one_smul, real_smul_eq_ofReal_smul]
    abel
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ ((a - u : ℝ) : ℂ) • conjExp U (comm U (comm U V)) u)
      MeasureTheory.volume 0 a := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      (continuous_conjExp U (comm U (comm U V)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  simp only [sub_self, zero_smul, add_zero, sub_zero, conjExp, Complex.ofReal_zero,
    exp_zero, neg_zero, one_mul, mul_one, real_smul_eq_ofReal_smul]
  abel

private lemma norm_conjExp_le (U V : 𝔸) (u : ℝ) :
    ‖conjExp U V u‖ ≤ Real.exp (2 * |u| * ‖U‖) * ‖V‖ := by
  unfold conjExp
  have h1 := norm_exp_real_smul_le U u
  have h2 := norm_exp_real_smul_le U (-u)
  rw [abs_neg] at h2
  calc
    ‖exp ((u : ℂ) • U) * V * exp (((-u : ℝ) : ℂ) • U)‖
      ≤ ‖exp ((u : ℂ) • U) * V‖ * ‖exp (((-u : ℝ) : ℂ) • U)‖ := norm_mul_le _ _
    _ ≤ (‖exp ((u : ℂ) • U)‖ * ‖V‖) * ‖exp (((-u : ℝ) : ℂ) • U)‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (Real.exp (|u| * ‖U‖) * ‖V‖) * Real.exp (|u| * ‖U‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg V)) h2
        (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg V))
    _ = Real.exp (2 * |u| * ‖U‖) * ‖V‖ := by
      have hexp : Real.exp (|u| * ‖U‖) * Real.exp (|u| * ‖U‖) = Real.exp (2 * |u| * ‖U‖) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (|u| * ‖U‖) * ‖V‖ * Real.exp (|u| * ‖U‖)
          = (Real.exp (|u| * ‖U‖) * Real.exp (|u| * ‖U‖)) * ‖V‖ := by ring
        _ = Real.exp (2 * |u| * ‖U‖) * ‖V‖ := by rw [hexp]

private lemma norm_conjExp_of_skewAdjoint {U : 𝔸} (hU : U ∈ skewAdjoint 𝔸) (V : 𝔸) (u : ℝ) :
    ‖conjExp U V u‖ = ‖V‖ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hskew1 : ((u : ℂ) • U) ∈ skewAdjoint 𝔸 := by
    rw [skewAdjoint.mem_iff, star_smul, skewAdjoint.mem_iff.mp hU,
      Complex.star_def, Complex.conj_ofReal, smul_neg]
  have hskew2 : (((-u : ℝ) : ℂ) • U) ∈ skewAdjoint 𝔸 := by
    rw [skewAdjoint.mem_iff, star_smul, skewAdjoint.mem_iff.mp hU,
      Complex.star_def, Complex.conj_ofReal, smul_neg]
  have hu1 : exp ((u : ℂ) • U) ∈ unitary 𝔸 := exp_mem_unitary_of_mem_skewAdjoint hskew1
  have hu2 : exp (((-u : ℝ) : ℂ) • U) ∈ unitary 𝔸 := exp_mem_unitary_of_mem_skewAdjoint hskew2
  unfold conjExp
  rw [CStarRing.norm_mul_mem_unitary _ hu2, CStarRing.norm_mem_unitary_mul _ hu1]

private lemma exp_real_smul_mem_unitary {U : 𝔸} (hU : U ∈ skewAdjoint 𝔸) (t : ℝ) :
    exp ((t : ℂ) • U) ∈ unitary 𝔸 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hskew : ((t : ℂ) • U) ∈ skewAdjoint 𝔸 := by
    rw [skewAdjoint.mem_iff, star_smul, skewAdjoint.mem_iff.mp hU,
      Complex.star_def, Complex.conj_ofReal, smul_neg]
  exact exp_mem_unitary_of_mem_skewAdjoint hskew

end ExponentialCalculus

/-! ### Lie–Trotter Error Bounds and Product Formula (`eq:lie-trotter`) -/

section LieTrotter

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

private lemma lieTrotter_duhamel (X Y : 𝔸) (t : ℝ) :
    exp ((t : ℂ) • X) * exp ((t : ℂ) • Y) - exp ((t : ℂ) • (X + Y)) =
      ∫ s in (0 : ℝ)..t,
        exp (((t - s : ℝ) : ℂ) • (X + Y)) *
          ((conjExp X Y s - Y) * exp ((s : ℂ) • X) * exp ((s : ℂ) • Y)) := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  let f : ℝ → 𝔸 := fun s ↦ exp ((s : ℂ) • X) * exp ((s : ℂ) • Y)
  let f' : ℝ → 𝔸 := fun s ↦
    X * exp ((s : ℂ) • X) * exp ((s : ℂ) • Y) + exp ((s : ℂ) • X) * (Y * exp ((s : ℂ) • Y))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (f' s) s := fun s _ ↦
    (hasDerivAt_exp_real_smul' X s).mul (hasDerivAt_exp_real_smul' Y s)
  have hcont : ContinuousOn f' (Set.uIcc (0 : ℝ) t) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_const.mul (continuous_exp_real_smul X)).mul
      (continuous_exp_real_smul Y)).add
      ((continuous_exp_real_smul X).mul (continuous_const.mul (continuous_exp_real_smul Y)))
  have hduh := duhamel_identity (G := X + Y) hderiv hcont
  simp only [f, Complex.ofReal_zero, zero_smul, exp_zero, mul_one, sub_zero] at hduh
  rw [hduh]
  congr 1
  ext s
  have hinv : exp (((-s : ℝ) : ℂ) • X) * exp ((s : ℂ) • X) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl X).smul_left _ |>.smul_right _),
      ← add_smul, Complex.ofReal_neg, neg_add_cancel, zero_smul, exp_zero]
  have hdiff : f' s - (X + Y) * (exp ((s : ℂ) • X) * exp ((s : ℂ) • Y)) =
      (conjExp X Y s - Y) * exp ((s : ℂ) • X) * exp ((s : ℂ) • Y) := by
    simp only [f', conjExp]
    calc
      X * exp ((s : ℂ) • X) * exp ((s : ℂ) • Y) +
          exp ((s : ℂ) • X) * (Y * exp ((s : ℂ) • Y)) -
          (X + Y) * (exp ((s : ℂ) • X) * exp ((s : ℂ) • Y))
        = exp ((s : ℂ) • X) * Y * exp ((s : ℂ) • Y) -
            Y * exp ((s : ℂ) • X) * exp ((s : ℂ) • Y) := by noncomm_ring
      _ = exp ((s : ℂ) • X) * Y * (exp (((-s : ℝ) : ℂ) • X) * exp ((s : ℂ) • X)) *
            exp ((s : ℂ) • Y) - Y * exp ((s : ℂ) • X) * exp ((s : ℂ) • Y) := by
          rw [hinv, mul_one]
      _ = (exp ((s : ℂ) • X) * Y * exp (((-s : ℝ) : ℂ) • X) - Y) *
            exp ((s : ℂ) • X) * exp ((s : ℂ) • Y) := by noncomm_ring
  rw [hdiff]

/-- Sharp one-step Lie–Trotter commutator error bound (`main.tex:53`) for self-adjoint
Hamiltonians `A, B` and timestep `δt ≥ 0`:
`‖exp (-i δt A) exp (-i δt B) - exp (-i δt (A + B))‖ ≤ (δt^2 / 2) * ‖[A, B]‖`. -/
theorem norm_lieTrotterStep₂_sub_timeEvol_le {A B : 𝔸}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {δt : ℝ} (hδt : 0 ≤ δt) :
    ‖lieTrotterStep₂ A B (-Complex.I * (δt : ℂ)) - timeEvol (A + B) δt‖ ≤
      (δt ^ 2 / 2) * ‖comm A B‖ := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  let X : 𝔸 := (-Complex.I) • A
  let Y : 𝔸 := (-Complex.I) • B
  have hX : X ∈ skewAdjoint 𝔸 := by
    have h := neg_I_mul_real_smul_mem_skewAdjoint hA 1
    simpa only [X, Complex.ofReal_one, mul_one] using h
  have hY : Y ∈ skewAdjoint 𝔸 := by
    have h := neg_I_mul_real_smul_mem_skewAdjoint hB 1
    simpa only [Y, Complex.ofReal_one, mul_one] using h
  have hXY : X + Y ∈ skewAdjoint 𝔸 := AddSubgroup.add_mem (skewAdjoint 𝔸) hX hY
  have heq : lieTrotterStep₂ A B (-Complex.I * (δt : ℂ)) - timeEvol (A + B) δt =
      exp ((δt : ℂ) • X) * exp ((δt : ℂ) • Y) - exp ((δt : ℂ) • (X + Y)) := by
    rw [lieTrotterStep₂_eq, timeEvol_eq]
    simp only [X, Y, smul_add, smul_smul, mul_comm (δt : ℂ) (-Complex.I)]
  have hcomm_norm : ‖comm X Y‖ = ‖comm A B‖ := by
    simp only [X, Y, comm_smul_left, comm_smul_right, smul_smul, neg_mul_neg,
      Complex.I_mul_I, neg_one_smul, norm_neg]
  rw [heq, lieTrotter_duhamel]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) δt,
      ‖exp (((δt - s : ℝ) : ℂ) • (X + Y)) *
        ((conjExp X Y s - Y) * exp ((s : ℂ) • X) * exp ((s : ℂ) • Y))‖ ≤
        s * ‖comm A B‖ := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    rw [CStarRing.norm_mem_unitary_mul _ (exp_real_smul_mem_unitary hXY _),
      CStarRing.norm_mul_mem_unitary _ (exp_real_smul_mem_unitary hY _),
      CStarRing.norm_mul_mem_unitary _ (exp_real_smul_mem_unitary hX _),
      conjExp_sub_self]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := conjExp X (comm X Y)) (a := (0 : ℝ)) (b := s) (C := ‖comm A B‖)
      (fun u _ ↦ by rw [norm_conjExp_of_skewAdjoint hX, hcomm_norm])
    simpa only [sub_zero, abs_of_nonneg hs0, mul_comm] using hint
  have hint_g : IntervalIntegrable (fun s : ℝ ↦ s * ‖comm A B‖) MeasureTheory.volume 0 δt :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 δt
  have hle := intervalIntegral.norm_integral_le_of_norm_le hδt
    (Filter.Eventually.of_forall hbound) hint_g
  refine hle.trans ?_
  have hint_id : ∫ s in (0 : ℝ)..δt, s * ‖comm A B‖ = (δt ^ 2 / 2) * ‖comm A B‖ := by
    rw [intervalIntegral.integral_mul_const, integral_zero_id]
  rw [hint_id]

/-- Global Lie–Trotter error bound over `r ≥ 1` timesteps (`main.tex:54`):
`‖(exp (-i (t/r) A) exp (-i (t/r) B))^r - exp (-i t (A + B))‖ ≤ (t^2 / (2 r)) * ‖[A, B]‖`. -/
theorem norm_lieTrotterStep₂_pow_sub_timeEvol_le {A B : 𝔸}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (hr : 0 < r) :
    ‖lieTrotterStep₂ A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) ^ r -
        timeEvol (A + B) t‖ ≤
      (t ^ 2 / (2 * (r : ℝ))) * ‖comm A B‖ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hδt : 0 ≤ t / (r : ℝ) := div_nonneg ht hr_pos.le
  have hU : lieTrotterStep₂ A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) ∈ unitary 𝔸 := by
    rw [lieTrotterStep₂_eq, ← timeEvol_eq A, ← timeEvol_eq B]
    exact Submonoid.mul_mem (unitary 𝔸)
      (timeEvol_mem_unitary hA (t / r)) (timeEvol_mem_unitary hB (t / r))
  have hV : timeEvol (A + B) (t / r) ∈ unitary 𝔸 :=
    timeEvol_mem_unitary (hA.add hB) (t / r)
  have hpow : timeEvol (A + B) (t / r) ^ r = timeEvol (A + B) t := by
    rw [timeEvol_pow, mul_div_cancel₀ t hr_pos.ne']
  rw [← hpow]
  calc
    ‖lieTrotterStep₂ A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) ^ r -
        timeEvol (A + B) (t / r) ^ r‖
      ≤ (r : ℝ) * ‖lieTrotterStep₂ A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) -
          timeEvol (A + B) (t / r)‖ :=
        norm_pow_sub_pow_le_of_mem_unitary hU hV r
    _ ≤ (r : ℝ) * (((t / (r : ℝ)) ^ 2 / 2) * ‖comm A B‖) :=
        mul_le_mul_of_nonneg_left (norm_lieTrotterStep₂_sub_timeEvol_le hA hB hδt) hr_pos.le
    _ = (t ^ 2 / (2 * (r : ℝ))) * ‖comm A B‖ := by
        field_simp [hr_pos.ne']

/-- General one-step Lie–Trotter norm bound for arbitrary (not necessarily self-adjoint)
elements `A, B` of a C⋆-algebra at `t ≥ 0`. -/
theorem norm_lieTrotter_general_step_le (A B : 𝔸) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A) * exp ((t : ℂ) • B) - exp ((t : ℂ) • (A + B))‖ ≤
      (t ^ 2 / 2) * Real.exp (4 * t * (‖A‖ + ‖B‖)) * ‖comm A B‖ := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  rw [lieTrotter_duhamel]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖exp (((t - s : ℝ) : ℂ) • (A + B)) *
        ((conjExp A B s - B) * exp ((s : ℂ) • A) * exp ((s : ℂ) • B))‖ ≤
        s * (Real.exp (4 * t * (‖A‖ + ‖B‖)) * ‖comm A B‖) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hconj : ‖conjExp A B s - B‖ ≤ s * Real.exp (2 * t * ‖A‖) * ‖comm A B‖ := by
      rw [conjExp_sub_self]
      have h1 : ∀ u ∈ Set.uIoc (0 : ℝ) s,
          ‖conjExp A (comm A B) u‖ ≤ Real.exp (2 * t * ‖A‖) * ‖comm A B‖ := by
        intro u hu
        rw [Set.uIoc_of_le hs0] at hu
        have huabs : |u| ≤ t := by rw [abs_of_nonneg hu.1.le]; linarith [hu.2]
        refine (norm_conjExp_le A (comm A B) u).trans ?_
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A])) (norm_nonneg _)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [sub_zero, abs_of_nonneg hs0] at hint
      linarith [hint]
    have hE1 : ‖exp (((t - s : ℝ) : ℂ) • (A + B))‖ ≤ Real.exp (t * (‖A‖ + ‖B‖)) := by
      refine (norm_exp_real_smul_le (A + B) (t - s)).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hts]
      have hAB : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
      nlinarith [norm_nonneg A, norm_nonneg B]
    have hE2 : ‖exp ((s : ℂ) • A)‖ ≤ Real.exp (t * ‖A‖) := by
      refine (norm_exp_real_smul_le A s).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hs0]
      nlinarith [norm_nonneg A]
    have hE3 : ‖exp ((s : ℂ) • B)‖ ≤ Real.exp (t * ‖B‖) := by
      refine (norm_exp_real_smul_le B s).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hs0]
      nlinarith [norm_nonneg B]
    have hprod_le :
        ‖exp (((t - s : ℝ) : ℂ) • (A + B)) *
          ((conjExp A B s - B) * exp ((s : ℂ) • A) * exp ((s : ℂ) • B))‖ ≤
        Real.exp (t * (‖A‖ + ‖B‖)) *
          ((s * Real.exp (2 * t * ‖A‖) * ‖comm A B‖) *
            Real.exp (t * ‖A‖) * Real.exp (t * ‖B‖)) := by
      calc
        _ ≤ ‖exp (((t - s : ℝ) : ℂ) • (A + B))‖ *
            (‖conjExp A B s - B‖ * ‖exp ((s : ℂ) • A)‖ * ‖exp ((s : ℂ) • B)‖) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ _ := by
          have hnn1 : 0 ≤ s * Real.exp (2 * t * ‖A‖) * ‖comm A B‖ := by positivity
          gcongr
    refine hprod_le.trans ?_
    have hexp_comb : Real.exp (t * (‖A‖ + ‖B‖)) * Real.exp (2 * t * ‖A‖) *
        Real.exp (t * ‖A‖) * Real.exp (t * ‖B‖) ≤ Real.exp (4 * t * (‖A‖ + ‖B‖)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A, norm_nonneg B])
    have hmul_eq :
        Real.exp (t * (‖A‖ + ‖B‖)) *
          (s * Real.exp (2 * t * ‖A‖) * ‖comm A B‖ *
            Real.exp (t * ‖A‖) * Real.exp (t * ‖B‖)) =
        (Real.exp (t * (‖A‖ + ‖B‖)) * Real.exp (2 * t * ‖A‖) *
          Real.exp (t * ‖A‖) * Real.exp (t * ‖B‖)) * (s * ‖comm A B‖) := by ring
    rw [hmul_eq]
    have hnonneg : 0 ≤ s * ‖comm A B‖ := mul_nonneg hs0 (norm_nonneg _)
    calc
      _ ≤ Real.exp (4 * t * (‖A‖ + ‖B‖)) * (s * ‖comm A B‖) :=
        mul_le_mul_of_nonneg_right hexp_comb hnonneg
      _ = s * (Real.exp (4 * t * (‖A‖ + ‖B‖)) * ‖comm A B‖) := by ring
  have hint_g : IntervalIntegrable
      (fun s : ℝ ↦ s * (Real.exp (4 * t * (‖A‖ + ‖B‖)) * ‖comm A B‖))
      MeasureTheory.volume 0 t :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 t
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall hbound) hint_g
  refine hle.trans ?_
  rw [intervalIntegral.integral_mul_const, integral_zero_id]
  ring_nf
  exact le_rfl

/-- Lie's 1875 / Lie–Trotter product formula (`eq:lie-trotter`, `main.tex:46-48`):
`e^{A+B} = lim_{r → ∞} (e^{A/r} e^{B/r})^r` for arbitrary elements `A, B` of a C⋆-algebra
(in particular for arbitrary complex matrices under the operator norm). -/
theorem tendsto_lieTrotter (A B : 𝔸) :
    Tendsto (fun r : ℕ ↦
        (exp (((1 / (r : ℝ) : ℝ) : ℂ) • A) * exp (((1 / (r : ℝ) : ℝ) : ℂ) • B)) ^ r)
      atTop (𝓝 (exp (A + B))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  let C : ℝ := Real.exp (5 * (‖A‖ + ‖B‖)) * ‖comm A B‖ / 2
  have hC : ∀ r : ℕ, 1 ≤ r →
      ‖(exp (((1 / (r : ℝ) : ℝ) : ℂ) • A) * exp (((1 / (r : ℝ) : ℝ) : ℂ) • B)) ^ r -
          exp (A + B)‖ ≤ C / (r : ℝ) := by
    intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (r : ℝ) := div_nonneg zero_le_one hr_pos.le
    have hinv_le : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hr) hr_pos.le
    let M : ℝ := Real.exp ((‖A‖ + ‖B‖) / (r : ℝ))
    have hM_nonneg : 0 ≤ M := (Real.exp_pos _).le
    have hU_le : ‖exp (((1 / (r : ℝ) : ℝ) : ℂ) • A) * exp (((1 / (r : ℝ) : ℝ) : ℂ) • B)‖ ≤ M := by
      calc
        _ ≤ ‖exp (((1 / (r : ℝ) : ℝ) : ℂ) • A)‖ * ‖exp (((1 / (r : ℝ) : ℝ) : ℂ) • B)‖ :=
          norm_mul_le _ _
        _ ≤ Real.exp (|(1 : ℝ) / (r : ℝ)| * ‖A‖) * Real.exp (|(1 : ℝ) / (r : ℝ)| * ‖B‖) :=
          mul_le_mul (norm_exp_real_smul_le A _) (norm_exp_real_smul_le B _)
            (norm_nonneg _) (Real.exp_pos _).le
        _ = M := by
          rw [← Real.exp_add, abs_of_nonneg hinv_nonneg]
          congr 1
          ring
    have hV_le : ‖exp (((1 / (r : ℝ) : ℝ) : ℂ) • (A + B))‖ ≤ M := by
      refine (norm_exp_real_smul_le (A + B) _).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hinv_nonneg]
      have hAB : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
      calc
        1 / (r : ℝ) * ‖A + B‖ ≤ 1 / (r : ℝ) * (‖A‖ + ‖B‖) :=
          mul_le_mul_of_nonneg_left hAB hinv_nonneg
        _ = (‖A‖ + ‖B‖) / (r : ℝ) := by ring
    have hpow : exp (((1 / (r : ℝ) : ℝ) : ℂ) • (A + B)) ^ r = exp (A + B) := by
      rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have h1 : (r : ℂ) * ((1 / (r : ℝ) : ℝ) : ℂ) = 1 := by
        push_cast
        have hne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
        field_simp [hne]
      rw [h1, one_smul]
    have hMpow : M ^ (r - 1) ≤ Real.exp (‖A‖ + ‖B‖) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hsub : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      calc
        ((r - 1 : ℕ) : ℝ) * ((‖A‖ + ‖B‖) / (r : ℝ))
          ≤ (r : ℝ) * ((‖A‖ + ‖B‖) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub
              (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hr_pos.le)
        _ = ‖A‖ + ‖B‖ := mul_div_cancel₀ _ hr_pos.ne'
    have hstep := norm_lieTrotter_general_step_le A B hinv_nonneg
    have hexp4 : Real.exp (4 * (1 / (r : ℝ)) * (‖A‖ + ‖B‖)) ≤ Real.exp (4 * (‖A‖ + ‖B‖)) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ ‖A‖ + ‖B‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    have hexp5 : Real.exp (‖A‖ + ‖B‖) * Real.exp (4 * (‖A‖ + ‖B‖)) =
        Real.exp (5 * (‖A‖ + ‖B‖)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hpow]
    calc
      _ ≤ (r : ℝ) * M ^ (r - 1) *
            ‖exp (((1 / (r : ℝ) : ℝ) : ℂ) • A) * exp (((1 / (r : ℝ) : ℝ) : ℂ) • B) -
              exp (((1 / (r : ℝ) : ℝ) : ℂ) • (A + B))‖ :=
          norm_pow_sub_pow_le hM_nonneg hU_le hV_le r
      _ ≤ (r : ℝ) * Real.exp (‖A‖ + ‖B‖) *
            (((1 / (r : ℝ)) ^ 2 / 2) * Real.exp (4 * (‖A‖ + ‖B‖)) * ‖comm A B‖) := by
          gcongr
          exact hstep.trans (by gcongr)
      _ = (Real.exp (‖A‖ + ‖B‖) * Real.exp (4 * (‖A‖ + ‖B‖))) *
            (‖comm A B‖ / 2 / (r : ℝ)) := by
          field_simp [hr_pos.ne']
      _ = C / (r : ℝ) := by
          rw [hexp5]
          simp only [C]
          ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun r : ℕ ↦ C / (r : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC r hr
  · simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

end LieTrotter

/-! ### Sharp Second-Order Strang / Simple Suzuki Bounds (`eq:step_error`, `eq:simple_suzuki`) -/

section StrangSplitting

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

private lemma strang_duhamel (X Y : 𝔸) (t : ℝ) :
    exp (((t / 2 : ℝ) : ℂ) • X) * exp ((t : ℂ) • Y) * exp (((t / 2 : ℝ) : ℂ) • X) -
        exp ((t : ℂ) • (X + Y)) =
      ∫ s in (0 : ℝ)..t,
        exp (((t - s : ℝ) : ℂ) • (X + Y)) *
          (exp (((s / 2 : ℝ) : ℂ) • X) *
            (((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X) - (conjExp (-X) Y (s / 2) - Y)) *
            exp ((s : ℂ) • Y) * exp (((s / 2 : ℝ) : ℂ) • X)) := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  let eX : ℝ → 𝔸 := fun s ↦ exp (((s / 2 : ℝ) : ℂ) • X)
  let eY : ℝ → 𝔸 := fun s ↦ exp ((s : ℂ) • Y)
  let f : ℝ → 𝔸 := fun s ↦ eX s * eY s * eX s
  have heX_derivL : ∀ s : ℝ, HasDerivAt eX (((1 / 2 : ℝ) : ℂ) • (X * eX s)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have h2 := (hasDerivAt_exp_real_smul' X (s / 2)).scomp s h1
    simpa only [Function.comp_def, eX, real_smul_eq_ofReal_smul] using h2
  have heX_derivR : ∀ s : ℝ, HasDerivAt eX (((1 / 2 : ℝ) : ℂ) • (eX s * X)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have h2 := (hasDerivAt_exp_real_smul X (s / 2)).scomp s h1
    simpa only [Function.comp_def, eX, real_smul_eq_ofReal_smul] using h2
  let f' : ℝ → 𝔸 := fun s ↦
    (((1 / 2 : ℝ) : ℂ) • (X * eX s) * eY s + eX s * (Y * eY s)) * eX s +
      (eX s * eY s) * ((1 / 2 : ℝ) : ℂ) • (eX s * X)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (f' s) s := fun s _ ↦
    ((heX_derivL s).mul (hasDerivAt_exp_real_smul' Y s)).mul (heX_derivR s)
  have heX_cont : Continuous eX := (continuous_exp_real_smul X).comp (continuous_id.div_const 2)
  have heY_cont : Continuous eY := continuous_exp_real_smul Y
  have hcont : ContinuousOn f' (Set.uIcc (0 : ℝ) t) := by
    refine Continuous.continuousOn ?_
    exact ((((continuous_const.mul heX_cont).const_smul _).mul heY_cont).add
      (heX_cont.mul (continuous_const.mul heY_cont))).mul heX_cont |>.add
      ((heX_cont.mul heY_cont).mul ((heX_cont.mul continuous_const).const_smul _))
  have hduh := duhamel_identity (G := X + Y) hderiv hcont
  simp only [f, eX, eY, zero_div, Complex.ofReal_zero, zero_smul, exp_zero, mul_one,
    sub_zero] at hduh
  rw [hduh]
  congr 1
  ext s
  have hcommX : X * eX s = eX s * X := by
    have h := (Commute.refl X).smul_left ((s / 2 : ℝ) : ℂ)
    exact (h.exp_left).symm
  have hinvY : exp (((-s : ℝ) : ℂ) • Y) * eY s = 1 := by
    simp only [eY]
    rw [← exp_add_of_commute ((Commute.refl Y).smul_left _ |>.smul_right _),
      ← add_smul, Complex.ofReal_neg, neg_add_cancel, zero_smul, exp_zero]
  have hinvX : eX s * exp (((s / 2 : ℝ) : ℂ) • (-X)) = 1 := by
    simp only [eX, smul_neg]
    rw [← exp_add_of_commute ((Commute.refl X).smul_left _ |>.smul_right _ |>.neg_right),
      add_neg_cancel, exp_zero]
  have hinvX' : exp (((-(s / 2) : ℝ) : ℂ) • (-X)) = eX s := by
    simp only [eX, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
  have hdiff : f' s - (X + Y) * f s =
      eX s * (((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X) - (conjExp (-X) Y (s / 2) - Y)) *
        eY s * eX s := by
    have hconjY : eX s * (((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X)) * eY s * eX s =
        ((1 / 2 : ℝ) : ℂ) • (eX s * eY s * eX s * X) -
          ((1 / 2 : ℝ) : ℂ) • (X * eX s * eY s * eX s) := by
      simp only [conjExp, smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      have h1 : eX s * (eY s * X * exp (((-s : ℝ) : ℂ) • Y)) * eY s * eX s =
          eX s * eY s * eX s * X := by
        calc
          eX s * (eY s * X * exp (((-s : ℝ) : ℂ) • Y)) * eY s * eX s
            = eX s * eY s * X * (exp (((-s : ℝ) : ℂ) • Y) * eY s) * eX s := by
              simp only [mul_assoc]
          _ = eX s * eY s * (X * eX s) := by rw [hinvY, mul_one]; simp only [mul_assoc]
          _ = eX s * eY s * eX s * X := by rw [hcommX]; simp only [mul_assoc]
      have h2 : eX s * X * eY s * eX s = X * eX s * eY s * eX s := by rw [hcommX]
      rw [h1, h2]
    have hconjX : eX s * (conjExp (-X) Y (s / 2) - Y) * eY s * eX s =
        Y * eX s * eY s * eX s - eX s * Y * eY s * eX s := by
      simp only [conjExp, hinvX', mul_sub, sub_mul]
      have h1 : eX s * (exp (((s / 2 : ℝ) : ℂ) • (-X)) * Y * eX s) * eY s * eX s =
          Y * eX s * eY s * eX s := by
        calc
          eX s * (exp (((s / 2 : ℝ) : ℂ) • (-X)) * Y * eX s) * eY s * eX s
            = (eX s * exp (((s / 2 : ℝ) : ℂ) • (-X))) * Y * eX s * eY s * eX s := by
              simp only [mul_assoc]
          _ = Y * eX s * eY s * eX s := by rw [hinvX, one_mul]
      rw [h1]
    have hhalf : ((1 / 2 : ℝ) : ℂ) • (X * eX s * eY s * eX s) - X * eX s * eY s * eX s =
        -(((1 / 2 : ℝ) : ℂ) • (X * eX s * eY s * eX s)) := by
      have h0 : (((1 / 2 : ℝ) : ℂ) - (1 : ℂ)) • (X * eX s * eY s * eX s) =
          -(((1 / 2 : ℝ) : ℂ) • (X * eX s * eY s * eX s)) := by
        rw [← neg_smul]
        congr 1
        norm_num
      simpa only [sub_smul, one_smul] using h0
    calc
      f' s - (X + Y) * f s
        = ((1 / 2 : ℝ) : ℂ) • (X * eX s * eY s * eX s) - X * eX s * eY s * eX s +
            eX s * Y * eY s * eX s - Y * eX s * eY s * eX s +
            ((1 / 2 : ℝ) : ℂ) • (eX s * eY s * eX s * X) := by
          simp only [f', f, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
          abel
      _ = ((1 / 2 : ℝ) : ℂ) • (eX s * eY s * eX s * X) -
            ((1 / 2 : ℝ) : ℂ) • (X * eX s * eY s * eX s) -
            (Y * eX s * eY s * eX s - eX s * Y * eY s * eX s) := by
          rw [hhalf]
          abel
      _ = eX s * (((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X)) * eY s * eX s -
            eX s * (conjExp (-X) Y (s / 2) - Y) * eY s * eX s := by
          rw [← hconjY, ← hconjX]
      _ = eX s * (((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X) - (conjExp (-X) Y (s / 2) - Y)) *
            eY s * eX s := by
          simp only [mul_sub, sub_mul]
  rw [hdiff]

private lemma strang_inner_cancel (X Y : 𝔸) (s : ℝ) :
    ((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X) - (conjExp (-X) Y (s / 2) - Y) =
      ((1 / 2 : ℝ) : ℂ) •
          (∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) • conjExp Y (comm Y (comm Y X)) u) -
        ∫ u in (0 : ℝ)..(s / 2),
          ((s / 2 - u : ℝ) : ℂ) • conjExp (-X) (comm X (comm X Y)) u := by
  have h1 := conjExp_taylor_two Y X s
  have h2 := conjExp_taylor_two (-X) Y (s / 2)
  have hc1 : comm (-X) Y = comm Y X := by rw [comm_neg_left, comm_antisymm X Y, neg_neg]
  have hc2 : comm (-X) (comm (-X) Y) = comm X (comm X Y) := by
    rw [comm_neg_left, comm_neg_left, comm_neg_right, neg_neg]
  rw [hc2, hc1] at h2
  have hlin : ((1 / 2 : ℝ) : ℂ) • ((s : ℂ) • comm Y X) = ((s / 2 : ℝ) : ℂ) • comm Y X := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  calc
    ((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X) - (conjExp (-X) Y (s / 2) - Y)
      = ((1 / 2 : ℝ) : ℂ) • ((conjExp Y X s - X - (s : ℂ) • comm Y X) + (s : ℂ) • comm Y X) -
          ((conjExp (-X) Y (s / 2) - Y - ((s / 2 : ℝ) : ℂ) • comm Y X) +
            ((s / 2 : ℝ) : ℂ) • comm Y X) := by
        simp only [sub_add_cancel]
    _ = ((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X - (s : ℂ) • comm Y X) -
          (conjExp (-X) Y (s / 2) - Y - ((s / 2 : ℝ) : ℂ) • comm Y X) := by
        rw [smul_add, hlin]
        abel
    _ = _ := by rw [h1, h2]

/-- Sharp Childs–Su–Tran–Wiebe–Zhu commutator error bound for two-term symmetric Strang
splitting on self-adjoint Hamiltonians `A, B` and `δt ≥ 0`:
`‖exp (-i δt (A + B)) - exp (-i δt A/2) exp (-i δt B) exp (-i δt A/2)‖ ≤
  (δt^3 / 24) * (‖[A, [A, B]]‖ + 2 * ‖[B, [A, B]]‖)`. -/
theorem norm_timeEvol_add_sub_strangStep_le_sharp {A B : 𝔸}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {δt : ℝ} (hδt : 0 ≤ δt) :
    ‖timeEvol (A + B) δt - strangStep A B (-Complex.I * (δt : ℂ))‖ ≤
      (δt ^ 3 / 24) * localCommutatorBound A B := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  let X : 𝔸 := (-Complex.I) • A
  let Y : 𝔸 := (-Complex.I) • B
  have hX : X ∈ skewAdjoint 𝔸 := by
    have h := neg_I_mul_real_smul_mem_skewAdjoint hA 1
    simpa only [X, Complex.ofReal_one, mul_one] using h
  have hnegX : -X ∈ skewAdjoint 𝔸 := AddSubgroup.neg_mem (skewAdjoint 𝔸) hX
  have hY : Y ∈ skewAdjoint 𝔸 := by
    have h := neg_I_mul_real_smul_mem_skewAdjoint hB 1
    simpa only [Y, Complex.ofReal_one, mul_one] using h
  have hXY : X + Y ∈ skewAdjoint 𝔸 := AddSubgroup.add_mem (skewAdjoint 𝔸) hX hY
  have heq : strangStep A B (-Complex.I * (δt : ℂ)) - timeEvol (A + B) δt =
      exp (((δt / 2 : ℝ) : ℂ) • X) * exp ((δt : ℂ) • Y) * exp (((δt / 2 : ℝ) : ℂ) • X) -
        exp ((δt : ℂ) • (X + Y)) := by
    rw [strangStep_eq, timeEvol_eq]
    have hdiv : (-Complex.I * (δt : ℂ)) / 2 = ((δt / 2 : ℝ) : ℂ) * (-Complex.I) := by
      push_cast
      ring
    simp only [X, Y, smul_add, smul_smul, hdiv, mul_comm (δt : ℂ) (-Complex.I)]
  have hnorm_XXY : ‖comm X (comm X Y)‖ = ‖comm A (comm A B)‖ := by
    simp only [X, Y, comm_smul_left, comm_smul_right, smul_smul]
    have hI3 : (-Complex.I) * (-Complex.I) * (-Complex.I) = Complex.I := by
      calc
        (-Complex.I) * (-Complex.I) * (-Complex.I) = (Complex.I * Complex.I) * (-Complex.I) := by
          ring
        _ = (-1) * (-Complex.I) := by rw [Complex.I_mul_I]
        _ = Complex.I := by ring
    rw [hI3, norm_smul, Complex.norm_I, one_mul]
  have hnorm_YYX : ‖comm Y (comm Y X)‖ = ‖comm B (comm A B)‖ := by
    simp only [X, Y, comm_smul_left, comm_smul_right, smul_smul, comm_nested_swap_right A B]
    have hI3 : (-Complex.I) * (-Complex.I) * (-Complex.I) = Complex.I := by
      calc
        (-Complex.I) * (-Complex.I) * (-Complex.I) = (Complex.I * Complex.I) * (-Complex.I) := by
          ring
        _ = (-1) * (-Complex.I) := by rw [Complex.I_mul_I]
        _ = Complex.I := by ring
    rw [hI3, norm_smul, Complex.norm_I, one_mul, norm_neg]
  rw [norm_sub_rev, heq, strang_duhamel]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) δt,
      ‖exp (((δt - s : ℝ) : ℂ) • (X + Y)) *
        (exp (((s / 2 : ℝ) : ℂ) • X) *
          (((1 / 2 : ℝ) : ℂ) • (conjExp Y X s - X) - (conjExp (-X) Y (s / 2) - Y)) *
          exp ((s : ℂ) • Y) * exp (((s / 2 : ℝ) : ℂ) • X))‖ ≤
        (s ^ 2 / 8) * localCommutatorBound A B := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    rw [CStarRing.norm_mem_unitary_mul _ (exp_real_smul_mem_unitary hXY _),
      CStarRing.norm_mul_mem_unitary _ (exp_real_smul_mem_unitary hX _),
      CStarRing.norm_mul_mem_unitary _ (exp_real_smul_mem_unitary hY _),
      CStarRing.norm_mem_unitary_mul _ (exp_real_smul_mem_unitary hX _),
      strang_inner_cancel]
    have hI1 : ‖∫ u in (0 : ℝ)..s,
        ((s - u : ℝ) : ℂ) • conjExp Y (comm Y (comm Y X)) u‖ ≤
        (s ^ 2 / 2) * ‖comm B (comm A B)‖ := by
      have hb : ∀ u ∈ Set.Ioc (0 : ℝ) s,
          ‖((s - u : ℝ) : ℂ) • conjExp Y (comm Y (comm Y X)) u‖ ≤
            (s - u) * ‖comm B (comm A B)‖ := by
        intro u hu
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2),
          norm_conjExp_of_skewAdjoint hY, hnorm_YYX]
      have hint_g : IntervalIntegrable (fun u : ℝ ↦ (s - u) * ‖comm B (comm A B)‖)
          MeasureTheory.volume 0 s :=
        ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 s
      have hle := intervalIntegral.norm_integral_le_of_norm_le hs0
        (Filter.Eventually.of_forall hb) hint_g
      refine hle.trans ?_
      rw [intervalIntegral.integral_mul_const, integral_zero_sub_id]
    have hI2 : ‖∫ u in (0 : ℝ)..(s / 2),
        ((s / 2 - u : ℝ) : ℂ) • conjExp (-X) (comm X (comm X Y)) u‖ ≤
        (s ^ 2 / 8) * ‖comm A (comm A B)‖ := by
      have hs2 : 0 ≤ s / 2 := by linarith
      have hb : ∀ u ∈ Set.Ioc (0 : ℝ) (s / 2),
          ‖((s / 2 - u : ℝ) : ℂ) • conjExp (-X) (comm X (comm X Y)) u‖ ≤
            (s / 2 - u) * ‖comm A (comm A B)‖ := by
        intro u hu
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2),
          norm_conjExp_of_skewAdjoint hnegX, hnorm_XXY]
      have hint_g : IntervalIntegrable (fun u : ℝ ↦ (s / 2 - u) * ‖comm A (comm A B)‖)
          MeasureTheory.volume 0 (s / 2) :=
        ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 (s / 2)
      have hle := intervalIntegral.norm_integral_le_of_norm_le hs2
        (Filter.Eventually.of_forall hb) hint_g
      refine hle.trans ?_
      rw [intervalIntegral.integral_mul_const, integral_zero_sub_id]
      ring_nf
      exact le_rfl
    calc
      ‖((1 / 2 : ℝ) : ℂ) •
            (∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) • conjExp Y (comm Y (comm Y X)) u) -
          ∫ u in (0 : ℝ)..(s / 2),
            ((s / 2 - u : ℝ) : ℂ) • conjExp (-X) (comm X (comm X Y)) u‖
        ≤ ‖((1 / 2 : ℝ) : ℂ) •
            (∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) • conjExp Y (comm Y (comm Y X)) u)‖ +
          ‖∫ u in (0 : ℝ)..(s / 2),
            ((s / 2 - u : ℝ) : ℂ) • conjExp (-X) (comm X (comm X Y)) u‖ := norm_sub_le _ _
      _ = (1 / 2 : ℝ) *
            ‖∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) • conjExp Y (comm Y (comm Y X)) u‖ +
          ‖∫ u in (0 : ℝ)..(s / 2),
            ((s / 2 - u : ℝ) : ℂ) • conjExp (-X) (comm X (comm X Y)) u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ((s ^ 2 / 2) * ‖comm B (comm A B)‖) +
            (s ^ 2 / 8) * ‖comm A (comm A B)‖ := by gcongr
      _ = (s ^ 2 / 8) * localCommutatorBound A B := by
        rw [localCommutatorBound_eq]
        ring
  have hint_g : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2 / 8) * localCommutatorBound A B)
      MeasureTheory.volume 0 δt :=
    (((continuous_pow 2).div_const 8).mul continuous_const).intervalIntegrable 0 δt
  have hle := intervalIntegral.norm_integral_le_of_norm_le hδt
    (Filter.Eventually.of_forall hbound) hint_g
  refine hle.trans ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_zero_sq]
  ring_nf
  exact le_rfl

/-- Local two-term Suzuki error bound (`eq:step_error`, `main.tex:158-161`):
`‖exp (-i δt (A + B)) - exp (-i δt A/2) exp (-i δt B) exp (-i δt A/2)‖ ≤
  δt^3 * (‖[A, [A, B]]‖ + 2 * ‖[B, [A, B]]‖)`. -/
theorem norm_timeEvol_add_sub_strangStep_le {A B : 𝔸}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {δt : ℝ} (hδt : 0 ≤ δt) :
    ‖timeEvol (A + B) δt - strangStep A B (-Complex.I * (δt : ℂ))‖ ≤
      δt ^ 3 * (‖comm A (comm A B)‖ + 2 * ‖comm B (comm A B)‖) := by
  have hsharp := norm_timeEvol_add_sub_strangStep_le_sharp hA hB hδt
  rw [localCommutatorBound_eq] at hsharp
  have hnn : 0 ≤ ‖comm A (comm A B)‖ + 2 * ‖comm B (comm A B)‖ := by positivity
  have hpow : 0 ≤ δt ^ 3 := pow_nonneg hδt 3
  nlinarith

/-- Global `O(t^3 / r^2)` error bound for two-term symmetric Strang splitting over `r ≥ 1`
timesteps (`main.tex:75`). -/
theorem norm_strangStep_pow_sub_timeEvol_le {A B : 𝔸}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (hr : 0 < r) :
    ‖strangStep A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) ^ r -
        timeEvol (A + B) t‖ ≤
      (t ^ 3 / (24 * (r : ℝ) ^ 2)) * localCommutatorBound A B := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hδt : 0 ≤ t / (r : ℝ) := div_nonneg ht hr_pos.le
  have hU : strangStep A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) ∈ unitary 𝔸 := by
    rw [strangStep_eq]
    have hdiv : (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) / 2 =
        -Complex.I * (((t / (r : ℝ)) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, ← timeEvol_eq A, ← timeEvol_eq B]
    exact Submonoid.mul_mem (unitary 𝔸)
      (Submonoid.mul_mem (unitary 𝔸) (timeEvol_mem_unitary hA _) (timeEvol_mem_unitary hB _))
      (timeEvol_mem_unitary hA _)
  have hV : timeEvol (A + B) (t / r) ∈ unitary 𝔸 :=
    timeEvol_mem_unitary (hA.add hB) (t / r)
  have hpow : timeEvol (A + B) (t / r) ^ r = timeEvol (A + B) t := by
    rw [timeEvol_pow, mul_div_cancel₀ t hr_pos.ne']
  rw [← hpow]
  calc
    ‖strangStep A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) ^ r -
        timeEvol (A + B) (t / r) ^ r‖
      ≤ (r : ℝ) * ‖strangStep A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) -
          timeEvol (A + B) (t / r)‖ :=
        norm_pow_sub_pow_le_of_mem_unitary hU hV r
    _ = (r : ℝ) * ‖timeEvol (A + B) (t / r) -
          strangStep A B (-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ))‖ := by rw [norm_sub_rev]
    _ ≤ (r : ℝ) * (((t / (r : ℝ)) ^ 3 / 24) * localCommutatorBound A B) :=
        mul_le_mul_of_nonneg_left (norm_timeEvol_add_sub_strangStep_le_sharp hA hB hδt) hr_pos.le
    _ = (t ^ 3 / (24 * (r : ℝ) ^ 2)) * localCommutatorBound A B := by
        field_simp [hr_pos.ne']

/-- General one-step Strang splitting error bound for arbitrary elements `A, B` of a C⋆-algebra
at `t ≥ 0`. -/
theorem norm_strang_general_step_le (A B : 𝔸) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (((t / 2 : ℝ) : ℂ) • A) * exp ((t : ℂ) • B) * exp (((t / 2 : ℝ) : ℂ) • A) -
        exp ((t : ℂ) • (A + B))‖ ≤
      (t ^ 3 / 24) * Real.exp (5 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  rw [strang_duhamel]
  have hlc_nn : 0 ≤ localCommutatorBound A B := localCommutatorBound_nonneg A B
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖exp (((t - s : ℝ) : ℂ) • (A + B)) *
        (exp (((s / 2 : ℝ) : ℂ) • A) *
          (((1 / 2 : ℝ) : ℂ) • (conjExp B A s - A) - (conjExp (-A) B (s / 2) - B)) *
          exp ((s : ℂ) • B) * exp (((s / 2 : ℝ) : ℂ) • A))‖ ≤
        (s ^ 2 / 8) * (Real.exp (5 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hinner :
        ‖((1 / 2 : ℝ) : ℂ) • (conjExp B A s - A) - (conjExp (-A) B (s / 2) - B)‖ ≤
          (s ^ 2 / 8) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B := by
      rw [strang_inner_cancel]
      have hI1 : ‖∫ u in (0 : ℝ)..s,
          ((s - u : ℝ) : ℂ) • conjExp B (comm B (comm B A)) u‖ ≤
          (s ^ 2 / 2) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm B (comm A B)‖ := by
        have hb : ∀ u ∈ Set.Ioc (0 : ℝ) s,
            ‖((s - u : ℝ) : ℂ) • conjExp B (comm B (comm B A)) u‖ ≤
              (s - u) * (Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm B (comm A B)‖) := by
          intro u hu
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have hc : ‖conjExp B (comm B (comm B A)) u‖ ≤
              Real.exp (2 * |u| * ‖B‖) * ‖comm B (comm A B)‖ := by
            have h0 := norm_conjExp_le B (comm B (comm B A)) u
            have hcn : ‖comm B (comm B A)‖ = ‖comm B (comm A B)‖ := by
              rw [comm_nested_swap_right A B, norm_neg]
            rwa [hcn] at h0
          have huabs : |u| ≤ t := by rw [abs_of_nonneg hu.1.le]; linarith [hu.2]
          have hexp : Real.exp (2 * |u| * ‖B‖) ≤ Real.exp (2 * t * (‖A‖ + ‖B‖)) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A, norm_nonneg B])
          exact mul_le_mul_of_nonneg_left
            (hc.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))) (sub_nonneg.mpr hu.2)
        have hint_g : IntervalIntegrable
            (fun u : ℝ ↦ (s - u) * (Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm B (comm A B)‖))
            MeasureTheory.volume 0 s :=
          ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 s
        have hle := intervalIntegral.norm_integral_le_of_norm_le hs0
          (Filter.Eventually.of_forall hb) hint_g
        refine hle.trans ?_
        rw [intervalIntegral.integral_mul_const, integral_zero_sub_id]
        ring_nf
        exact le_rfl
      have hI2 : ‖∫ u in (0 : ℝ)..(s / 2),
          ((s / 2 - u : ℝ) : ℂ) • conjExp (-A) (comm A (comm A B)) u‖ ≤
          (s ^ 2 / 8) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm A (comm A B)‖ := by
        have hs2 : 0 ≤ s / 2 := by linarith
        have hb : ∀ u ∈ Set.Ioc (0 : ℝ) (s / 2),
            ‖((s / 2 - u : ℝ) : ℂ) • conjExp (-A) (comm A (comm A B)) u‖ ≤
              (s / 2 - u) * (Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm A (comm A B)‖) := by
          intro u hu
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          have hc := norm_conjExp_le (-A) (comm A (comm A B)) u
          rw [norm_neg] at hc
          have huabs : |u| ≤ t := by rw [abs_of_nonneg hu.1.le]; linarith [hu.2]
          have hexp : Real.exp (2 * |u| * ‖A‖) ≤ Real.exp (2 * t * (‖A‖ + ‖B‖)) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A, norm_nonneg B])
          exact mul_le_mul_of_nonneg_left
            (hc.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))) (sub_nonneg.mpr hu.2)
        have hint_g : IntervalIntegrable
            (fun u : ℝ ↦ (s / 2 - u) * (Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm A (comm A B)‖))
            MeasureTheory.volume 0 (s / 2) :=
          ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 (s / 2)
        have hle := intervalIntegral.norm_integral_le_of_norm_le hs2
          (Filter.Eventually.of_forall hb) hint_g
        refine hle.trans ?_
        rw [intervalIntegral.integral_mul_const, integral_zero_sub_id]
        ring_nf
        exact le_rfl
      calc
        _ ≤ ‖((1 / 2 : ℝ) : ℂ) •
              (∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) • conjExp B (comm B (comm B A)) u)‖ +
            ‖∫ u in (0 : ℝ)..(s / 2),
              ((s / 2 - u : ℝ) : ℂ) • conjExp (-A) (comm A (comm A B)) u‖ := norm_sub_le _ _
        _ = (1 / 2 : ℝ) *
              ‖∫ u in (0 : ℝ)..s, ((s - u : ℝ) : ℂ) • conjExp B (comm B (comm B A)) u‖ +
            ‖∫ u in (0 : ℝ)..(s / 2),
              ((s / 2 - u : ℝ) : ℂ) • conjExp (-A) (comm A (comm A B)) u‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * ((s ^ 2 / 2) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm B (comm A B)‖) +
            (s ^ 2 / 8) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * ‖comm A (comm A B)‖ := by gcongr
        _ = (s ^ 2 / 8) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B := by
          rw [localCommutatorBound_eq]
          ring
    have hE1 : ‖exp (((t - s : ℝ) : ℂ) • (A + B))‖ ≤ Real.exp (t * (‖A‖ + ‖B‖)) := by
      refine (norm_exp_real_smul_le (A + B) (t - s)).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hts]
      have hAB : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
      nlinarith [norm_nonneg A, norm_nonneg B]
    have hE2 : ‖exp (((s / 2 : ℝ) : ℂ) • A)‖ ≤ Real.exp (t * ‖A‖) := by
      refine (norm_exp_real_smul_le A (s / 2)).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg A]
    have hE3 : ‖exp ((s : ℂ) • B)‖ ≤ Real.exp (t * ‖B‖) := by
      refine (norm_exp_real_smul_le B s).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hs0]
      nlinarith [norm_nonneg B]
    have hnn_inner : 0 ≤ (s ^ 2 / 8) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B :=
      by positivity
    have hprod_le :
        ‖exp (((t - s : ℝ) : ℂ) • (A + B)) *
          (exp (((s / 2 : ℝ) : ℂ) • A) *
            (((1 / 2 : ℝ) : ℂ) • (conjExp B A s - A) - (conjExp (-A) B (s / 2) - B)) *
            exp ((s : ℂ) • B) * exp (((s / 2 : ℝ) : ℂ) • A))‖ ≤
        Real.exp (t * (‖A‖ + ‖B‖)) *
          (Real.exp (t * ‖A‖) *
            ((s ^ 2 / 8) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B) *
            Real.exp (t * ‖B‖) * Real.exp (t * ‖A‖)) := by
      calc
        _ ≤ ‖exp (((t - s : ℝ) : ℂ) • (A + B))‖ *
            (‖exp (((s / 2 : ℝ) : ℂ) • A)‖ *
              ‖((1 / 2 : ℝ) : ℂ) • (conjExp B A s - A) - (conjExp (-A) B (s / 2) - B)‖ *
              ‖exp ((s : ℂ) • B)‖ * ‖exp (((s / 2 : ℝ) : ℂ) • A)‖) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact norm_mul_le _ _
        _ ≤ _ := by gcongr
    refine hprod_le.trans ?_
    have hexp_comb : Real.exp (t * (‖A‖ + ‖B‖)) * Real.exp (t * ‖A‖) *
        Real.exp (2 * t * (‖A‖ + ‖B‖)) * Real.exp (t * ‖B‖) * Real.exp (t * ‖A‖) ≤
        Real.exp (5 * t * (‖A‖ + ‖B‖)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A, norm_nonneg B])
    have hmul_eq :
        Real.exp (t * (‖A‖ + ‖B‖)) *
          (Real.exp (t * ‖A‖) *
            ((s ^ 2 / 8) * Real.exp (2 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B) *
            Real.exp (t * ‖B‖) * Real.exp (t * ‖A‖)) =
        (Real.exp (t * (‖A‖ + ‖B‖)) * Real.exp (t * ‖A‖) *
          Real.exp (2 * t * (‖A‖ + ‖B‖)) * Real.exp (t * ‖B‖) * Real.exp (t * ‖A‖)) *
          ((s ^ 2 / 8) * localCommutatorBound A B) := by ring
    rw [hmul_eq]
    have hnonneg : 0 ≤ (s ^ 2 / 8) * localCommutatorBound A B := by positivity
    calc
      _ ≤ Real.exp (5 * t * (‖A‖ + ‖B‖)) * ((s ^ 2 / 8) * localCommutatorBound A B) :=
        mul_le_mul_of_nonneg_right hexp_comb hnonneg
      _ = (s ^ 2 / 8) * (Real.exp (5 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B) := by ring
  have hint_g : IntervalIntegrable
      (fun s : ℝ ↦ (s ^ 2 / 8) * (Real.exp (5 * t * (‖A‖ + ‖B‖)) * localCommutatorBound A B))
      MeasureTheory.volume 0 t :=
    (((continuous_pow 2).div_const 8).mul continuous_const).intervalIntegrable 0 t
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall hbound) hint_g
  refine hle.trans ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_zero_sq]
  ring_nf
  exact le_rfl

/-- Symmetric Strang splitting / simple second-order Suzuki product formula (`eq:simple_suzuki`,
`main.tex:62-64`):
`e^{A+B} = lim_{r → ∞} (e^{A/(2r)} e^{B/r} e^{A/(2r)})^r` for arbitrary `A, B` in a C⋆-algebra. -/
theorem tendsto_simple_suzuki (A B : 𝔸) :
    Tendsto (fun r : ℕ ↦
        (exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A) *
          exp (((1 / (r : ℝ) : ℝ) : ℂ) • B) *
          exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A)) ^ r)
      atTop (𝓝 (exp (A + B))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  let C : ℝ := Real.exp (6 * (‖A‖ + ‖B‖)) * localCommutatorBound A B / 24
  have hC : ∀ r : ℕ, 1 ≤ r →
      ‖(exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A) *
          exp (((1 / (r : ℝ) : ℝ) : ℂ) • B) *
          exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A)) ^ r -
        exp (A + B)‖ ≤ C / (r : ℝ) ^ 2 := by
    intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (r : ℝ) := div_nonneg zero_le_one hr_pos.le
    have hinv_le : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hr) hr_pos.le
    have hhalf_eq : (1 : ℝ) / (2 * (r : ℝ)) = (1 / (r : ℝ)) / 2 := by ring
    let M : ℝ := Real.exp ((‖A‖ + ‖B‖) / (r : ℝ))
    have hM_nonneg : 0 ≤ M := (Real.exp_pos _).le
    have hU_le : ‖exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A) *
        exp (((1 / (r : ℝ) : ℝ) : ℂ) • B) *
        exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A)‖ ≤ M := by
      have hhalf_nn : (0 : ℝ) ≤ 1 / (2 * (r : ℝ)) := by positivity
      calc
        _ ≤ (‖exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A)‖ *
              ‖exp (((1 / (r : ℝ) : ℝ) : ℂ) • B)‖) *
            ‖exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (Real.exp (|(1 : ℝ) / (2 * (r : ℝ))| * ‖A‖) *
              Real.exp (|(1 : ℝ) / (r : ℝ)| * ‖B‖)) *
            Real.exp (|(1 : ℝ) / (2 * (r : ℝ))| * ‖A‖) := by
          gcongr <;> apply norm_exp_real_smul_le
        _ = M := by
          rw [← Real.exp_add, ← Real.exp_add, abs_of_nonneg hhalf_nn, abs_of_nonneg hinv_nonneg]
          congr 1
          ring
    have hV_le : ‖exp (((1 / (r : ℝ) : ℝ) : ℂ) • (A + B))‖ ≤ M := by
      refine (norm_exp_real_smul_le (A + B) _).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hinv_nonneg]
      have hAB : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
      calc
        1 / (r : ℝ) * ‖A + B‖ ≤ 1 / (r : ℝ) * (‖A‖ + ‖B‖) :=
          mul_le_mul_of_nonneg_left hAB hinv_nonneg
        _ = (‖A‖ + ‖B‖) / (r : ℝ) := by ring
    have hpow : exp (((1 / (r : ℝ) : ℝ) : ℂ) • (A + B)) ^ r = exp (A + B) := by
      rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have h1 : (r : ℂ) * ((1 / (r : ℝ) : ℝ) : ℂ) = 1 := by
        push_cast
        have hne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
        field_simp [hne]
      rw [h1, one_smul]
    have hMpow : M ^ (r - 1) ≤ Real.exp (‖A‖ + ‖B‖) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hsub : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      calc
        ((r - 1 : ℕ) : ℝ) * ((‖A‖ + ‖B‖) / (r : ℝ))
          ≤ (r : ℝ) * ((‖A‖ + ‖B‖) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub
              (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hr_pos.le)
        _ = ‖A‖ + ‖B‖ := mul_div_cancel₀ _ hr_pos.ne'
    have hstep := norm_strang_general_step_le A B hinv_nonneg
    rw [← hhalf_eq] at hstep
    have hexp5 : Real.exp (5 * (1 / (r : ℝ)) * (‖A‖ + ‖B‖)) ≤ Real.exp (5 * (‖A‖ + ‖B‖)) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ ‖A‖ + ‖B‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    have hexp6 : Real.exp (‖A‖ + ‖B‖) * Real.exp (5 * (‖A‖ + ‖B‖)) =
        Real.exp (6 * (‖A‖ + ‖B‖)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← hpow]
    calc
      _ ≤ (r : ℝ) * M ^ (r - 1) *
            ‖exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A) *
              exp (((1 / (r : ℝ) : ℝ) : ℂ) • B) *
              exp (((1 / (2 * (r : ℝ)) : ℝ) : ℂ) • A) -
              exp (((1 / (r : ℝ) : ℝ) : ℂ) • (A + B))‖ :=
          norm_pow_sub_pow_le hM_nonneg hU_le hV_le r
      _ ≤ (r : ℝ) * Real.exp (‖A‖ + ‖B‖) *
            (((1 / (r : ℝ)) ^ 3 / 24) * Real.exp (5 * (‖A‖ + ‖B‖)) *
              localCommutatorBound A B) := by
          gcongr
          exact hstep.trans (by
            have hlc : 0 ≤ localCommutatorBound A B := localCommutatorBound_nonneg A B
            gcongr)
      _ = (Real.exp (‖A‖ + ‖B‖) * Real.exp (5 * (‖A‖ + ‖B‖))) *
            (localCommutatorBound A B / 24 / (r : ℝ) ^ 2) := by
          field_simp [hr_pos.ne']
      _ = C / (r : ℝ) ^ 2 := by
          rw [hexp6]
          simp only [C]
          ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun r : ℕ ↦ C / (r : ℝ) ^ 2) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC r hr
  · have hsq : Tendsto (fun r : ℕ ↦ ((r : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℕ ↦ (r : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [inv_pow, zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := C)).mul hsq

end StrangSplitting

end Papers.arxiv_2505_04240

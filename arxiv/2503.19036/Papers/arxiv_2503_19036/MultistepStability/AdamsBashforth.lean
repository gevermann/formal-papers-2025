module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.ComplexRoot
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.FejerRiesz
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.GStability
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Adams--Bashforth Quadrature Weights, Exactness, and Multistep Convergence

Formalization of the explicit $s$-step Adams--Bashforth quadrature weights, Lagrange exactness,
consistency of order $s$, zero-stability, and $O(h_t^{s+1})$ local / $O(h_t^s)$ global Banach-space
convergence from Section 4 of *Observations on Recurrent Loss in the Neural Network Model of a
Partial Differential Equation: the Advection-Diffusion Equation* (`arXiv:2503.19036`) under standard
Lean axioms.

## Main declarations

- `adamsBashforthWeight`, `adamsBashforthWeight_eq_integral_lagrangeBasis`,
  `adamsBashforth_quadrature_exact`, `sum_adamsBashforthWeight_eq_one`,
  `adamsBashforthWeight_one`, `adamsBashforthWeight_two_zero`, `adamsBashforthWeight_two_one`,
  `adamsBashforthWeight_three_zero`, `adamsBashforthWeight_three_one`,
  `adamsBashforthWeight_three_two`.
- `adamsBashforthLM`, `adamsBashforthLM_one_eq_forwardEuler`, `isNormalized_adamsBashforthLM`,
  `isExplicit_adamsBashforthLM`, `aeval_rhoPoly_adamsBashforthLM`, `isZeroStable_adamsBashforthLM`,
  `isConsistentOfOrder_adamsBashforthLM`, `norm_adamsBashforth_local_error_le`,
  `norm_adamsBashforth_global_error_le`.
- `paperLiteralABWeight`, `paperLiteralABWeight_two_fails_const`.

## Source correspondence

- Section 4 (`arXiv:2503.19036`): Adams--Bashforth weights, Lagrange exactness, order-$s$
  consistency, $O(h_t^{s+1})$ local truncation error, and $O(h_t^s)$ global convergence.

## Formalization Notes

- **Section 4, Eq. (12) (`arXiv:2503.19036`, line 200)**: writes `j \ne (s - l)` and `s - l - j`
  instead of `j \ne s - 1 - l` and `s - 1 - l - j` (`paperLiteralABWeight_two_fails_const`).
-/

@[expose] public section

namespace Papers.arxiv_2503_19036

open Polynomial

section AdamsBashforth

/-- The $l$-th explicit $s$-step Adams--Bashforth quadrature weight ($0 \le l < s$). -/
noncomputable def adamsBashforthWeight (s : ℕ) (l : Fin s) : ℝ :=
  ∫ τ in (0 : ℝ)..1,
    ∏ j ∈ Finset.univ.erase (Fin.rev l),
      (τ + (s : ℝ) - ((j.1 : ℝ) + 1)) / (((s - 1 - l.1 : ℕ) : ℝ) - (j.1 : ℝ))

/-- Definitional unfolding of `adamsBashforthWeight`. -/
theorem adamsBashforthWeight_def (s : ℕ) (l : Fin s) :
    adamsBashforthWeight s l =
      ∫ τ in (0 : ℝ)..1,
        ∏ j ∈ Finset.univ.erase (Fin.rev l),
          (τ + (s : ℝ) - ((j.1 : ℝ) + 1)) / (((s - 1 - l.1 : ℕ) : ℝ) - (j.1 : ℝ)) := rfl

/-- Mis-indexed Adams--Bashforth quadrature integral using filter `j ≠ s - l` and denominator
`s - l - j` for discrepancy witnessing. -/
noncomputable def paperLiteralABWeight (s : ℕ) (l : Fin s) : ℝ :=
  ∫ τ in (0 : ℝ)..1,
    ∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 ≠ s - l.1),
      (τ + (s : ℝ) - ((j.1 : ℝ) + 1)) / ((s : ℝ) - (l.1 : ℝ) - (j.1 : ℝ))

/-- Definitional unfolding of `paperLiteralABWeight`. -/
theorem paperLiteralABWeight_def (s : ℕ) (l : Fin s) :
    paperLiteralABWeight s l =
      ∫ τ in (0 : ℝ)..1,
        ∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 ≠ s - l.1),
          (τ + (s : ℝ) - ((j.1 : ℝ) + 1)) / ((s : ℝ) - (l.1 : ℝ) - (j.1 : ℝ)) := rfl

private def abNodes (s : ℕ) (m : Fin s) : ℝ := -(m.1 : ℝ)

private lemma abNodes_injOn (s : ℕ) : Set.InjOn (abNodes s) (Finset.univ : Finset (Fin s)) :=
  fun a _ b _ h ↦ Fin.ext <| by
    have h' : (a.1 : ℝ) = (b.1 : ℝ) := by simpa [abNodes] using h
    exact_mod_cast h'

private lemma ab_integrand_eq_eval_lagrangeBasis (s : ℕ) (l : Fin s) (τ : ℝ) :
    (∏ j ∈ Finset.univ.erase (Fin.rev l),
        (τ + (s : ℝ) - ((j.1 : ℝ) + 1)) / (((s - 1 - l.1 : ℕ) : ℝ) - (j.1 : ℝ))) =
      (Lagrange.basis (Finset.univ : Finset (Fin s)) (abNodes s) l).eval τ := by
  rw [Lagrange.basis, eval_prod]
  refine Finset.prod_bij (fun j _ ↦ Fin.rev j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun m hm ↦ ⟨Fin.rev m, ?_, Fin.rev_rev m⟩)
    (fun j _ ↦ ?_)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hj ⊢
    exact fun hrev ↦ hj (by simpa [Fin.rev_rev] using congrArg Fin.rev hrev)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hm ⊢
    exact fun hrev ↦ hm (by simpa [Fin.rev_rev] using congrArg Fin.rev hrev)
  · rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
      mul_comm, ← div_eq_mul_inv]
    have hs1 : 1 ≤ s := Nat.succ_le_of_lt l.pos
    have hj_nat : j.1 + (Fin.rev j).1 + 1 = s := by have := Fin.val_rev j; omega
    have hj_cast : ((j.1 : ℝ)) = (s : ℝ) - 1 - ((Fin.rev j).1 : ℝ) := by
      have : j.1 = s - 1 - (Fin.rev j).1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_sub hs1, Nat.cast_one]
    have hl_cast : ((s - 1 - l.1 : ℕ) : ℝ) = (s : ℝ) - 1 - (l.1 : ℝ) := by
      have hl1 : l.1 + 1 ≤ s := l.isLt
      rw [Nat.cast_sub (by omega), Nat.cast_sub hs1, Nat.cast_one]
    simp only [abNodes]; rw [hj_cast, hl_cast]; congr 1 <;> ring

/-- Each Adams--Bashforth weight equals the integral over $[0, 1]$ of the corresponding Lagrange
basis polynomial on the nodes $\{0, -1, \dots, -(s-1)\}$. -/
theorem adamsBashforthWeight_eq_integral_lagrangeBasis (s : ℕ) (l : Fin s) :
    adamsBashforthWeight s l =
      ∫ τ in (0 : ℝ)..1,
        (Lagrange.basis (Finset.univ : Finset (Fin s)) (fun m : Fin s ↦ -(m.1 : ℝ)) l).eval τ :=
  intervalIntegral.integral_congr fun τ _ ↦ ab_integrand_eq_eval_lagrangeBasis s l τ

private lemma continuous_sum_finset {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ l ∈ S, Continuous (g l)) : Continuous (fun u ↦ ∑ l ∈ S, g l u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).add
      (ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl))

/-- Exactness of the $s$-step Adams--Bashforth quadrature rule on $[t, t + h_t]$ for every real
polynomial of degree strictly less than $s$. -/
theorem adamsBashforth_quadrature_exact {s : ℕ} (P : ℝ[X]) (hP : P.degree < s) (t h_t : ℝ) :
    ∫ τ in t..(t + h_t), P.eval τ =
      h_t * ∑ l : Fin s, adamsBashforthWeight s l * P.eval (t - (l.1 : ℝ) * h_t) := by
  by_cases hh : h_t = 0
  · subst hh; simp
  · have hdeg : (P.comp (C t + C h_t * X)).degree < (Finset.univ : Finset (Fin s)).card := by
      rw [Finset.card_fin]
      rcases eq_or_ne P 0 with rfl | hP0
      · simp
      · have hcomp_deg : (C t + C h_t * X).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
        have hcomp_nat : (P.comp (C t + C h_t * X)).natDegree ≤ P.natDegree := by
          simpa using natDegree_comp_le.trans (Nat.mul_le_mul_left P.natDegree hcomp_deg)
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          (hcomp_nat.trans_lt (natDegree_lt_iff_degree_lt hP0 |>.mpr hP)))
    let R : ℝ[X] := P.comp (C t + C h_t * X)
    have hR_interp : R = Lagrange.interpolate Finset.univ (abNodes s)
        (fun l ↦ R.eval (abNodes s l)) := Lagrange.eq_interpolate (abNodes_injOn s) hdeg
    have hint_sum : ∀ (S : Finset (Fin s)) (g : Fin s → ℝ → ℝ),
        (∀ l ∈ S, Continuous (g l)) →
        ∫ u in (0 : ℝ)..1, ∑ l ∈ S, g l u = ∑ l ∈ S, ∫ u in (0 : ℝ)..1, g l u := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [← ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl)]
        have hc1 : Continuous (g a) := hg a (Finset.mem_insert_self _ _)
        have hc2 : Continuous (fun u ↦ ∑ l ∈ S, g l u) :=
          continuous_sum_finset S g fun l hl ↦ hg l (Finset.mem_insert_of_mem hl)
        exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1)
          (hc2.intervalIntegrable 0 1)
    have hint_R : ∫ u in (0 : ℝ)..1, R.eval u =
        ∑ l : Fin s, R.eval (abNodes s l) * adamsBashforthWeight s l := by
      have hcongr : ∀ u : ℝ, R.eval u = ∑ l : Fin s, R.eval (abNodes s l) *
          (Lagrange.basis (Finset.univ : Finset (Fin s)) (abNodes s) l).eval u := fun u ↦ by
        conv_lhs => rw [hR_interp]
        rw [Lagrange.interpolate_apply, eval_finsetSum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [eval_mul, eval_C]
      rw [intervalIntegral.integral_congr fun u _ ↦ hcongr u,
        hint_sum Finset.univ _ fun _ _ ↦ by fun_prop]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [intervalIntegral.integral_const_mul, adamsBashforthWeight_eq_integral_lagrangeBasis]
        rfl
    have hsub : ∫ τ in t..(t + h_t), P.eval τ = h_t * ∫ u in (0 : ℝ)..1, R.eval u := by
      have hmul := intervalIntegral.mul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
        (f := fun τ ↦ P.eval τ) h_t t
      simp only [mul_zero, add_zero, mul_one] at hmul
      rw [← hmul]
      exact congrArg (h_t * ·) (intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [R]; rw [eval_comp]; simp [eval_add, eval_mul, eval_C, eval_X])
    rw [hsub, hint_R]
    refine congrArg (h_t * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [mul_comm]; congr 1; dsimp only [R]; rw [eval_comp]
    simp only [abNodes, eval_add, eval_mul, eval_C, eval_X]; congr 1; ring

/-- For $1 \le s$, the Adams--Bashforth weights sum to $1$. -/
theorem sum_adamsBashforthWeight_eq_one {s : ℕ} (hs : 1 ≤ s) :
    ∑ l : Fin s, adamsBashforthWeight s l = 1 := by
  have h := adamsBashforth_quadrature_exact (s := s) (1 : ℝ[X])
    (by rw [degree_one]; exact WithBot.coe_lt_coe.mpr hs) 0 1
  simpa using h.symm

private lemma integral_quad_01 (a b c : ℝ) :
    ∫ τ in (0 : ℝ)..1, a * τ ^ 2 + b * τ + c = a / 3 + b / 2 + c := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 1 :=
    fun f hf ↦ hf.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp; ring

/-- Closed-form weight of the 1-step Adams--Bashforth method (Forward Euler): $\alpha_0 = 1$. -/
theorem adamsBashforthWeight_one : adamsBashforthWeight 1 0 = 1 := by
  simpa [Fin.sum_univ_one] using sum_adamsBashforthWeight_eq_one (s := 1) le_rfl

/-- First weight of the 2-step Adams--Bashforth method: $\alpha_0 = 3/2$. -/
theorem adamsBashforthWeight_two_zero : adamsBashforthWeight 2 0 = 3 / 2 := by
  rw [adamsBashforthWeight_def]
  have h0 : Fin.rev (0 : Fin 2) = 1 := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans
    (by rw [integral_quad_01 0 1 1]; norm_num)
  rw [h0, h1, Finset.prod_singleton]; norm_num; ring

/-- Second weight of the 2-step Adams--Bashforth method: $\alpha_1 = -1/2$. -/
theorem adamsBashforthWeight_two_one : adamsBashforthWeight 2 1 = -1 / 2 := by
  have h := sum_adamsBashforthWeight_eq_one (s := 2) (by decide)
  rw [Fin.sum_univ_two, adamsBashforthWeight_two_zero] at h; linarith

/-- First weight of the 3-step Adams--Bashforth method: $\alpha_0 = 23/12$. -/
theorem adamsBashforthWeight_three_zero : adamsBashforthWeight 3 0 = 23 / 12 := by
  rw [adamsBashforthWeight_def]
  have h0 : Fin.rev (0 : Fin 3) = 2 := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans
    (by rw [integral_quad_01 (1 / 2) (3 / 2) 1]; norm_num)
  rw [h0, h1, Finset.prod_pair (by decide)]; norm_num; ring

/-- Second weight of the 3-step Adams--Bashforth method: $\alpha_1 = -4/3$. -/
theorem adamsBashforthWeight_three_one : adamsBashforthWeight 3 1 = -4 / 3 := by
  rw [adamsBashforthWeight_def]
  have h0 : Fin.rev (1 : Fin 3) = 1 := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans
    (by rw [integral_quad_01 (-1) (-2) 0]; norm_num)
  rw [h0, h1, Finset.prod_pair (by decide)]; norm_num; ring

/-- Third weight of the 3-step Adams--Bashforth method: $\alpha_2 = 5/12$. -/
theorem adamsBashforthWeight_three_two : adamsBashforthWeight 3 2 = 5 / 12 := by
  have h := sum_adamsBashforthWeight_eq_one (s := 3) (by decide)
  rw [Fin.sum_univ_three, adamsBashforthWeight_three_zero, adamsBashforthWeight_three_one] at h
  linarith

/-- Discrepancy witness for `paperLiteralABWeight`: at $s = 2$, it evaluates to $5/12$ and
$3/2$, summing to $23/12 \ne 1$. -/
theorem paperLiteralABWeight_two_fails_const :
    paperLiteralABWeight 2 0 = 5 / 12 ∧ paperLiteralABWeight 2 1 = 3 / 2 ∧
      ∑ l : Fin 2, paperLiteralABWeight 2 l ≠ 1 := by
  have hw0 : paperLiteralABWeight 2 0 = 5 / 12 := by
    rw [paperLiteralABWeight_def]
    have hf : (Finset.univ : Finset (Fin 2)).filter (fun j : Fin 2 ↦ j.1 ≠ 2 - 0) = {0, 1} := by
      decide
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans
      (by rw [integral_quad_01 (1 / 2) (1 / 2) 0]; norm_num)
    rw [show ((0 : Fin 2).1 : ℕ) = 0 from rfl, hf, Finset.prod_pair (by decide)]; norm_num; ring
  have hw1 : paperLiteralABWeight 2 1 = 3 / 2 := by
    rw [paperLiteralABWeight_def]
    have hf : (Finset.univ : Finset (Fin 2)).filter (fun j : Fin 2 ↦ j.1 ≠ 2 - 1) = {0} := by
      decide
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans
      (by rw [integral_quad_01 0 1 1]; norm_num)
    rw [show ((1 : Fin 2).1 : ℕ) = 1 from rfl, hf, Finset.prod_singleton]; norm_num; ring
  refine ⟨hw0, hw1, ?_⟩; rw [Fin.sum_univ_two, hw0, hw1]; norm_num

/-- Realization of the explicit $s$-step Adams--Bashforth method as a `LinearMultistep s`. -/
noncomputable def adamsBashforthLM (s : ℕ) : LinearMultistep s where
  alpha j := if j.1 = s then 1 else if j.1 = s - 1 then -1 else 0
  beta j := if hj : j.1 < s then adamsBashforthWeight s (Fin.rev ⟨j.1, hj⟩) else 0

/-- Definitional unfolding of `adamsBashforthLM`. -/
theorem adamsBashforthLM_def (s : ℕ) :
    adamsBashforthLM s =
      ⟨fun j ↦ if j.1 = s then 1 else if j.1 = s - 1 then -1 else 0,
       fun j ↦ if hj : j.1 < s then adamsBashforthWeight s (Fin.rev ⟨j.1, hj⟩) else 0⟩ := rfl

/-- Evaluation formula for the $\alpha$-coefficients of `adamsBashforthLM s`. -/
@[simp, grind =]
theorem adamsBashforthLM_alpha_apply (s : ℕ) (j : Fin (s + 1)) :
    (adamsBashforthLM s).alpha j = if j.1 = s then 1 else if j.1 = s - 1 then -1 else 0 := rfl

/-- Evaluation formula for the $\beta$-coefficients of `adamsBashforthLM s`. -/
@[simp, grind =]
theorem adamsBashforthLM_beta_apply (s : ℕ) (j : Fin (s + 1)) :
    (adamsBashforthLM s).beta j =
      if hj : j.1 < s then adamsBashforthWeight s (Fin.rev ⟨j.1, hj⟩) else 0 := rfl

/-- `adamsBashforthLM 1` coincides with `LinearMultistep.forwardEuler`. -/
theorem adamsBashforthLM_one_eq_forwardEuler :
    adamsBashforthLM 1 = LinearMultistep.forwardEuler := by
  ext j <;> fin_cases j
  · rfl
  · rfl
  · change adamsBashforthWeight 1 (Fin.rev ⟨0, by decide⟩) = 1
    rw [show Fin.rev ⟨0, by decide⟩ = (0 : Fin 1) from rfl, adamsBashforthWeight_one]
  · rfl

/-- Every $s$-step Adams--Bashforth method ($1 \le s$) is normalized ($\alpha_s = 1$). -/
theorem isNormalized_adamsBashforthLM {s : ℕ} (_hs : 1 ≤ s) :
    (adamsBashforthLM s).IsNormalized := by
  rw [LinearMultistep.isNormalized_iff]; simp

/-- Every $s$-step Adams--Bashforth method is explicit ($\beta_s = 0$). -/
theorem isExplicit_adamsBashforthLM (s : ℕ) : (adamsBashforthLM s).IsExplicit := by
  rw [LinearMultistep.isExplicit_iff]; simp

/-- Over $\mathbb{C}$, the first generating polynomial of `adamsBashforthLM s` ($1 \le s$)
evaluates to $\zeta^{s-1}(\zeta - 1)$. -/
theorem aeval_rhoPoly_adamsBashforthLM {s : ℕ} (hs : 1 ≤ s) (ζ : ℂ) :
    aeval ζ (adamsBashforthLM s).rhoPoly = ζ ^ (s - 1) * (ζ - 1) := by
  rw [LinearMultistep.rhoPoly_def, map_sum]
  have h1 : Fin.last s ≠ ⟨s - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  rw [Finset.sum_eq_add (Fin.last s) ⟨s - 1, by omega⟩ h1 (fun j _ ⟨hj1, hj2⟩ ↦ by
    simp [show j.1 ≠ s from fun h ↦ hj1 (Fin.ext h),
      show j.1 ≠ s - 1 from fun h ↦ hj2 (Fin.ext h)])
    (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [Fin.val_last, show s - 1 ≠ s by omega,
    show ζ ^ s = ζ ^ (s - 1 + 1) by congr 1; omega, pow_succ]
  ring

/-- Every $s$-step Adams--Bashforth method ($1 \le s$) is zero-stable. -/
theorem isZeroStable_adamsBashforthLM {s : ℕ} (hs : 1 ≤ s) :
    (adamsBashforthLM s).IsZeroStable := by
  rw [LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition hs
    (isNormalized_adamsBashforthLM hs)]
  intro ζ hζ; rw [aeval_rhoPoly_adamsBashforthLM hs] at hζ
  rcases mul_eq_zero.mp hζ with h0 | h1
  · rcases eq_or_ne (s - 1) 0 with hs0 | _
    · rw [hs0, pow_zero] at h0; exact absurd h0 one_ne_zero
    · obtain rfl : ζ = 0 := eq_zero_of_pow_eq_zero h0
      exact ⟨by simp, fun hnorm ↦ by simp at hnorm⟩
  · obtain rfl : ζ = 1 := sub_eq_zero.mp h1
    refine ⟨by simp, fun _ ↦ ?_⟩
    have hpoly : (adamsBashforthLM s).rhoPoly = X ^ s - X ^ (s - 1) := by
      rw [LinearMultistep.rhoPoly_def]
      have hne1 : Fin.last s ≠ ⟨s - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [Finset.sum_eq_add (Fin.last s) ⟨s - 1, by omega⟩ hne1 (fun j _ ⟨hj1, hj2⟩ ↦ by
        simp [show j.1 ≠ s from fun h ↦ hj1 (Fin.ext h),
          show j.1 ≠ s - 1 from fun h ↦ hj2 (Fin.ext h)])
        (fun h ↦ False.elim (h (Finset.mem_univ _))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [Fin.val_last, show s - 1 ≠ s by omega, sub_eq_add_neg]
    rw [hpoly, derivative_sub, derivative_X_pow, derivative_X_pow]
    simp only [map_sub, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul,
      mul_one, map_pow, aeval_X, one_pow]
    have hs1 : (((s : ℝ) : ℂ) - (((s - 1 : ℕ) : ℝ) : ℂ)) = 1 := by
      exact_mod_cast (by rw [Nat.cast_sub hs, Nat.cast_one]; ring : (s : ℝ) - (s - 1 : ℕ) = 1)
    rw [hs1]; exact one_ne_zero

private lemma sum_ab_alpha_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ} (hs : 1 ≤ s) (g : ℕ → E) :
    ∑ x : Fin s, (if x.1 = s then (1 : ℝ) else if x.1 = s - 1 then -1 else 0) • g x.1 =
      -g (s - 1) := by
  rw [Finset.sum_eq_single ⟨s - 1, by omega⟩]
  · simp [show s - 1 ≠ s by omega]
  · intro j _ hj; simp [show j.1 ≠ s by omega, show j.1 ≠ s - 1 from fun h ↦ hj (Fin.ext h)]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_ab_beta_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (h_t : ℝ) (g : ℕ → E) :
    ∑ x : Fin s,
        (h_t * (if h : x.1 < s then adamsBashforthWeight s (Fin.rev ⟨x.1, h⟩) else 0)) • g x.1 =
      h_t • ∑ l : Fin s, adamsBashforthWeight s l • g (s - 1 - l.1) := by
  rw [Finset.smul_sum]; refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  have hj_lt : j.1 < s := j.isLt
  simp only [hj_lt, ↓reduceDIte, Fin.revPerm_apply, smul_smul]
  congr 2; have := Fin.val_rev j; omega

/-- Every $s$-step Adams--Bashforth method ($1 \le s$) is consistent of order $s$. -/
theorem isConsistentOfOrder_adamsBashforthLM {s : ℕ} (hs : 1 ≤ s) :
    (adamsBashforthLM s).IsConsistentOfOrder s := by
  rw [LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  intro P hPdeg
  have hQdeg : P.derivative.degree < s := by
    rcases eq_or_ne P.derivative 0 with h0 | hne
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe s
    · have hnat_pos : 0 < P.natDegree := by
        by_contra h0
        exact hne (by rw [eq_C_of_natDegree_eq_zero (p := P) (by omega), derivative_C])
      have hnat : P.natDegree ≤ s := natDegree_le_of_degree_le hPdeg
      have hd := natDegree_derivative_le P
      rw [degree_eq_natDegree hne]; exact Nat.cast_lt.mpr (by omega)
  have hquad := adamsBashforth_quadrature_exact (s := s) P.derivative hQdeg ((s - 1 : ℕ) : ℝ) 1
  have hftc : ∫ τ in ((s - 1 : ℕ) : ℝ)..(((s - 1 : ℕ) : ℝ) + 1), P.derivative.eval τ =
      P.eval (s : ℝ) - P.eval ((s - 1 : ℕ) : ℝ) := by
    rw [show ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) by rw [Nat.cast_sub hs, Nat.cast_one]; ring]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ P.hasDerivAt x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hftc, one_mul] at hquad
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, zero_add, mul_one, smul_eq_mul,
    adamsBashforthLM_alpha_apply, adamsBashforthLM_beta_apply, ↓reduceIte, lt_self_iff_false,
    one_mul]
  rw [Finset.sum_sub_distrib]
  simp_rw [← smul_eq_mul (α := ℝ)]
  rw [sum_ab_alpha_smul hs (fun n ↦ P.eval (n : ℝ)),
    show (∑ x : Fin s, (if h : x.1 < s then adamsBashforthWeight s (Fin.rev ⟨x.1, h⟩) else 0) •
      P.derivative.eval (x.1 : ℝ)) =
      ∑ x : Fin s, (1 * (if h : x.1 < s then adamsBashforthWeight s (Fin.rev ⟨x.1, h⟩) else 0)) •
        P.derivative.eval (x.1 : ℝ) by simp,
    sum_ab_beta_smul s 1 (fun n ↦ P.derivative.eval (n : ℝ)), one_smul]
  have harg : (∑ l : Fin s, adamsBashforthWeight s l •
      P.derivative.eval ((s - 1 - l.1 : ℕ) : ℝ)) =
      ∑ l : Fin s, adamsBashforthWeight s l *
        P.derivative.eval (((s - 1 : ℕ) : ℝ) - (l.1 : ℝ) * 1) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [smul_eq_mul, mul_one, Nat.cast_sub (by omega)]
  rw [harg, ← hquad]; simp; ring

/-- Shifted identity expressing the $s$-step Adams--Bashforth local truncation defect at step $t$
as `LinearMultistep.multistepDefect` anchored at $t - (s - 1) h_t$. -/
theorem adamsBashforthLM_multistepDefect_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ} (hs : 1 ≤ s) (y y' : ℝ → E) (t h_t : ℝ) :
    (adamsBashforthLM s).multistepDefect y y' (t - ((s - 1 : ℕ) : ℝ) * h_t) h_t =
      y (t + h_t) -
        (y t + h_t • ∑ l : Fin s, adamsBashforthWeight s l • y' (t - (l.1 : ℝ) * h_t)) := by
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, adamsBashforthLM_alpha_apply,
    adamsBashforthLM_beta_apply, ↓reduceIte, lt_self_iff_false, dite_false, mul_zero, zero_smul,
    sub_zero, one_smul]
  rw [show t - ((s - 1 : ℕ) : ℝ) * h_t + (s : ℝ) * h_t = t + h_t by
    rw [Nat.cast_sub hs, Nat.cast_one]; ring]
  rw [Finset.sum_sub_distrib,
    sum_ab_alpha_smul hs (fun n ↦ y (t - ((s - 1 : ℕ) : ℝ) * h_t + n * h_t)),
    sum_ab_beta_smul s h_t (fun n ↦ y' (t - ((s - 1 : ℕ) : ℝ) * h_t + n * h_t))]
  have harg1 : t - ((s - 1 : ℕ) : ℝ) * h_t + ((s - 1 : ℕ) : ℝ) * h_t = t := by ring
  have harg2 : ∀ l : Fin s,
      t - ((s - 1 : ℕ) : ℝ) * h_t + ((s - 1 - l.1 : ℕ) : ℝ) * h_t = t - (l.1 : ℝ) * h_t :=
    fun l ↦ by rw [Nat.cast_sub (show l.1 ≤ s - 1 by omega), Nat.cast_sub hs, Nat.cast_one]; ring
  simp only [harg1, harg2]; abel

/-- Local truncation error $O(h_t^{s+1})$ for the explicit $s$-step Adams--Bashforth method on any
real Banach space $E$ when $y \in C^{s+1}(\mathbb{R}; E)$. -/
theorem norm_adamsBashforth_local_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : ℕ} (hs : 1 ≤ s) {y : ℝ → E} (hy : ContDiff ℝ (s + 1 : ℕ) y)
    {t h_t M_bound : ℝ} (hh : 0 ≤ h_t)
    (hy_bound : ∀ τ ∈ Set.Icc (t - ((s - 1 : ℕ) : ℝ) * h_t) (t + h_t),
      ‖iteratedDeriv (s + 1) y τ‖ ≤ M_bound) :
    ‖y (t + h_t) -
        (y t + h_t • ∑ l : Fin s, adamsBashforthWeight s l • deriv y (t - (l.1 : ℝ) * h_t))‖ ≤
      M_bound * h_t ^ (s + 1) *
        ∑ j : Fin (s + 1),
          ((((j : ℕ) : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * |(adamsBashforthLM s).alpha j| +
            (((j : ℕ) : ℝ) ^ s / (s.factorial : ℝ)) * |(adamsBashforthLM s).beta j|) := by
  rw [← adamsBashforthLM_multistepDefect_eq hs y (deriv y) t h_t]
  refine (adamsBashforthLM s).norm_multistepDefect_le_of_isConsistentOfOrder hs
    (isConsistentOfOrder_adamsBashforthLM hs) hy hh fun τ hτ ↦ hy_bound τ ?_
  rwa [show t - ((s - 1 : ℕ) : ℝ) * h_t + (s : ℝ) * h_t = t + h_t by
    rw [Nat.cast_sub hs, Nat.cast_one]; ring] at hτ

/-- Global $O(h_t^s)$ Banach-space error bound for the explicit $s$-step Adams--Bashforth method
without any implicit contraction restriction on $h_t$. -/
theorem norm_adamsBashforth_global_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : ℕ} (hs : 1 ≤ s) {f : E → E} {L : NNReal} (hf : LipschitzWith L f)
    {y : ℝ → E} (hy : ContDiff ℝ (s + 1 : ℕ) y) (hy_ode : ∀ τ : ℝ, deriv y τ = f (y τ))
    {ySeq : ℕ → E} {h_t M_bound : ℝ} {N : ℕ} (hh : 0 < h_t)
    (hy_bound : ∀ τ ∈ Set.Icc (0 : ℝ) ((N : ℝ) * h_t + (s : ℝ) * h_t),
      ‖iteratedDeriv (s + 1) y τ‖ ≤ M_bound)
    (hsol : ∀ n < N,
      ySeq (n + s) = ySeq (n + (s - 1)) +
        h_t • ∑ l : Fin s, adamsBashforthWeight s l • f (ySeq (n + (s - 1 - l.1)))) :
    ∃ K ≥ (1 : ℝ),
      let C_loc : ℝ := M_bound * ∑ j : Fin (s + 1),
        ((((j : ℕ) : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * |(adamsBashforthLM s).alpha j| +
          (((j : ℕ) : ℝ) ^ s / (s.factorial : ℝ)) * |(adamsBashforthLM s).beta j|)
      let B : ℝ := ∑ j : Fin s, |(adamsBashforthLM s).beta (Fin.castSucc j)|
      let Λ_star : ℝ := 2 * K * B * (L : ℝ)
      ∀ n ≤ N, ∀ r : Fin s,
        ‖ySeq (n + r.1) - y (((n + r.1 : ℕ) : ℝ) * h_t)‖ ≤
          K * Real.exp (Λ_star * (n : ℝ) * h_t) *
              ‖fun j : Fin s ↦ ySeq j.1 - y ((j.1 : ℝ) * h_t)‖ +
            2 * K * C_loc * h_t ^ s * gronwallEnvelope Λ_star ((n : ℝ) * h_t) := by
  obtain ⟨K, hK1, hK⟩ := isZeroStable_adamsBashforthLM hs
  refine ⟨K, hK1, ?_⟩
  intro C_loc B Λ_star n hn r
  have hM0 : 0 ≤ M_bound := (norm_nonneg _).trans (hy_bound 0 ⟨le_rfl, by positivity⟩)
  have hCloc0 : 0 ≤ C_loc := mul_nonneg hM0 (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hstep : K * h_t * |(adamsBashforthLM s).beta (Fin.last s)| * (L : ℝ) ≤ 1 / 2 := by
    rw [isExplicit_adamsBashforthLM s, abs_zero, mul_zero, zero_mul]; norm_num
  have hsol' : ∀ m < N,
      ∑ j : Fin (s + 1), (adamsBashforthLM s).alpha j • ySeq (m + j.1) =
        ∑ j : Fin (s + 1), (h_t * (adamsBashforthLM s).beta j) • f (ySeq (m + j.1)) :=
    fun m hm ↦ by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, adamsBashforthLM_alpha_apply,
        adamsBashforthLM_beta_apply, ↓reduceIte, lt_self_iff_false, dite_false, mul_zero,
        zero_smul, add_zero, one_smul]
      rw [sum_ab_alpha_smul hs (fun x ↦ ySeq (m + x)),
        sum_ab_beta_smul s h_t (fun x ↦ f (ySeq (m + x))), hsol m hm]
      abel
  have hdef : ∀ m < N,
      ‖(adamsBashforthLM s).multistepDefect y (f ∘ y) ((m : ℝ) * h_t) h_t‖ ≤
        C_loc * h_t ^ (s + 1) := fun m hm ↦ by
    rw [show f ∘ y = deriv y from funext fun τ ↦ (hy_ode τ).symm]
    refine ((adamsBashforthLM s).norm_multistepDefect_le_of_isConsistentOfOrder hs
      (isConsistentOfOrder_adamsBashforthLM hs) hy hh.le fun τ hτ ↦ hy_bound τ
      ⟨le_trans (by positivity) hτ.1, hτ.2.trans ?_⟩).trans_eq (by dsimp [C_loc]; ring)
    have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.le
    nlinarith [hh.le]
  have hglob := LinearMultistep.global_error_bound_of_isZeroStable hs
    (isNormalized_adamsBashforthLM hs) hK1 hK hf hh hstep hCloc0 hsol' hdef n hn r
  have hbeta_last : |(adamsBashforthLM s).beta (Fin.last s)| = 0 := by
    rw [isExplicit_adamsBashforthLM s, abs_zero]
  simpa [B, Λ_star, hbeta_last] using hglob

end AdamsBashforth

end Papers.arxiv_2503_19036

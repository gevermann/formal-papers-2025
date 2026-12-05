module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wisdom Kwame Attipoe, Andreas Kleefeld,
   Emmanuel Asante-Asamani, "A fourth-order exponential time differencing scheme with real and
   distinct poles rational approximation for solving non-linear reaction-diffusion systems",
   arXiv:2507.01245 (v1), https://arxiv.org/abs/2507.01245v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Fourth-Order 1D Spatial Stencils and Taylor Consistency Bounds

Formalization of the uniform 1D grid, fourth-order finite-difference stencils, ghost-node
derivations, polynomial exactness, and analytic Taylor truncation bounds from Section 2 of
Attipoe, Kleefeld, and Asante-Asamani (`arXiv:2507.01245v1`).

## Main declarations

* Grid: `meshStep`, `gridNode`, `meshStep_pos`, `meshStep_ne_zero`, `gridNode_zero`,
  `gridNode_succ`, `gridNode_last`.
* Stencils & ghost nodes: `fdInteriorSecondDeriv`, `fdDirichletLeftSecondDeriv`,
  `fdDirichletRightSecondDeriv`, `fdNeumannLeftInnerSecondDeriv`,
  `fdNeumannRightInnerSecondDeriv`, `fdNeumannLeftBdySecondDeriv`,
  `fdNeumannRightBdySecondDeriv`, `dirichletLeftGhostExtrap_poly_exact`,
  `dirichletRightGhostExtrap_poly_exact`, and `fdInteriorSecondDeriv_*_eq_*` derivations.
* Consistency: `fdInteriorSecondDeriv_poly_exact`, `fdInteriorSecondDeriv_pow_six_error`,
  `fdDirichletLeftSecondDeriv_poly_exact`, `fdDirichletLeftSecondDeriv_pow_five_error`,
  `fdDirichletRightSecondDeriv_poly_exact`, `fdInteriorSecondDeriv_taylor_bound`,
  `fdDirichletLeftSecondDeriv_taylor_bound`, `fdDirichletRightSecondDeriv_taylor_bound`,
  `fdNeumannLeftBdySecondDeriv_taylor_bound_order3`, `fdNeumannLeftBdySecondDeriv_taylor_bound`,
  `fdNeumannRightBdySecondDeriv_taylor_bound`,
  `fdNeumannLeftInnerSecondDeriv_taylor_bound_order3`,
  `fdNeumannLeftInnerSecondDeriv_taylor_bound`, `fdNeumannRightInnerSecondDeriv_taylor_bound`,
  `fdNeumannLeftBdySecondDeriv_cubic_counterexample`,
  `fdNeumannLeftBdySecondDeriv_quintic_counterexample`.

## Source correspondence & errata

Corresponds to `ETDRK4RDP_Scheme_Paper.tex`
(`arXiv:2507.01245v1`), Section 2 (`\label{eqn1.411}`–`\label{eqn2.2221}`).
Eliminating `w_{m+2} = w_m` yields `fdNeumannRightInnerSecondDeriv`, repairing the printed
`-30 w_m = 16 w_{m=1} - w_{m+2}`. Neumann boundary stencils need `f'(a)=f'''(a)=f^{(5)}(a)=0`
for `O(h^4)` accuracy (`fdNeumannLeftBdySecondDeriv_*_counterexample`).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2507_01245

/-! ### 1. Uniform 1D Grid -/

/-- Uniform mesh step size `h = (b - a) / (m + 1)` on `[a, b]` with `m` interior points. -/
noncomputable def meshStep (a b : ℝ) (m : ℕ) : ℝ := (b - a) / ((m : ℝ) + 1)
theorem meshStep_def (a b : ℝ) (m : ℕ) : meshStep a b m = (b - a) / ((m : ℝ) + 1) := rfl
theorem meshStep_pos {a b : ℝ} (hab : a < b) (m : ℕ) : 0 < meshStep a b m :=
  div_pos (sub_pos.mpr hab) (by positivity)
theorem meshStep_ne_zero {a b : ℝ} (hab : a ≠ b) (m : ℕ) : meshStep a b m ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hab.symm) (by positivity)
/-- The `j`-th grid node `x_j = a + j * meshStep a b m` for `j : ℤ`. -/
noncomputable def gridNode (a b : ℝ) (m : ℕ) (j : ℤ) : ℝ := a + (j : ℝ) * meshStep a b m
theorem gridNode_def (a b : ℝ) (m : ℕ) (j : ℤ) :
    gridNode a b m j = a + (j : ℝ) * meshStep a b m := rfl
@[simp, grind =] theorem gridNode_zero (a b : ℝ) (m : ℕ) : gridNode a b m 0 = a := by
  simp [gridNode_def]
theorem gridNode_succ (a b : ℝ) (m : ℕ) (j : ℤ) :
    gridNode a b m (j + 1) = gridNode a b m j + meshStep a b m := by
  simp only [gridNode_def, Int.cast_add, Int.cast_one]; ring
@[simp, grind =] theorem gridNode_last (a b : ℝ) (m : ℕ) : gridNode a b m ((m : ℤ) + 1) = b := by
  rw [gridNode_def, meshStep_def]; have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp; ring

/-! ### 2. Fourth-Order 1D Finite-Difference Stencils and Ghost-Node Derivations -/

/-- Fourth-order centered interior stencil for `w''(x_j)`. -/
noncomputable def fdInteriorSecondDeriv (h : ℝ) (w : ℤ → ℝ) (j : ℤ) : ℝ :=
  (1 / (12 * h ^ 2)) * (-w (j - 2) + 16 * w (j - 1) - 30 * w j + 16 * w (j + 1) - w (j + 2))
theorem fdInteriorSecondDeriv_def (h : ℝ) (w : ℤ → ℝ) (j : ℤ) : fdInteriorSecondDeriv h w j =
    (1 / (12 * h ^ 2)) * (-w (j - 2) + 16 * w (j - 1) - 30 * w j + 16 * w (j + 1) - w (j + 2)) :=
  rfl
/-- Fourth-order left near-boundary Dirichlet stencil at `x_1`. -/
noncomputable def fdDirichletLeftSecondDeriv (h : ℝ) (w : ℤ → ℝ) : ℝ :=
  (1 / (12 * h ^ 2)) * (11 * w 0 - 20 * w 1 + 6 * w 2 + 4 * w 3 - w 4)
theorem fdDirichletLeftSecondDeriv_def (h : ℝ) (w : ℤ → ℝ) : fdDirichletLeftSecondDeriv h w =
    (1 / (12 * h ^ 2)) * (11 * w 0 - 20 * w 1 + 6 * w 2 + 4 * w 3 - w 4) := rfl
/-- Fourth-order right near-boundary Dirichlet stencil at `x_m`. -/
noncomputable def fdDirichletRightSecondDeriv (h : ℝ) (w : ℤ → ℝ) (m : ℕ) : ℝ :=
  (1 / (12 * h ^ 2)) * (-w ((m : ℤ) - 3) + 4 * w ((m : ℤ) - 2) + 6 * w ((m : ℤ) - 1) -
    20 * w (m : ℤ) + 11 * w ((m : ℤ) + 1))
theorem fdDirichletRightSecondDeriv_def (h : ℝ) (w : ℤ → ℝ) (m : ℕ) :
    fdDirichletRightSecondDeriv h w m = (1 / (12 * h ^ 2)) * (-w ((m : ℤ) - 3) +
      4 * w ((m : ℤ) - 2) + 6 * w ((m : ℤ) - 1) - 20 * w (m : ℤ) + 11 * w ((m : ℤ) + 1)) := rfl
/-- Left near-boundary homogeneous Neumann stencil at `x_1`. -/
noncomputable def fdNeumannLeftInnerSecondDeriv (h : ℝ) (w : ℤ → ℝ) : ℝ :=
  (1 / (12 * h ^ 2)) * (16 * w 0 - 31 * w 1 + 16 * w 2 - w 3)
theorem fdNeumannLeftInnerSecondDeriv_def (h : ℝ) (w : ℤ → ℝ) : fdNeumannLeftInnerSecondDeriv h w =
    (1 / (12 * h ^ 2)) * (16 * w 0 - 31 * w 1 + 16 * w 2 - w 3) := rfl
/-- Right near-boundary homogeneous Neumann stencil at `x_m` (`w_{m+2} = w_m` eliminated). -/
noncomputable def fdNeumannRightInnerSecondDeriv (h : ℝ) (w : ℤ → ℝ) (m : ℕ) : ℝ :=
  (1 / (12 * h ^ 2)) *
    (-w ((m : ℤ) - 2) + 16 * w ((m : ℤ) - 1) - 31 * w (m : ℤ) + 16 * w ((m : ℤ) + 1))
theorem fdNeumannRightInnerSecondDeriv_def (h : ℝ) (w : ℤ → ℝ) (m : ℕ) :
    fdNeumannRightInnerSecondDeriv h w m = (1 / (12 * h ^ 2)) *
      (-w ((m : ℤ) - 2) + 16 * w ((m : ℤ) - 1) - 31 * w (m : ℤ) + 16 * w ((m : ℤ) + 1)) := rfl
/-- Left boundary homogeneous Neumann stencil at `x_0`. -/
noncomputable def fdNeumannLeftBdySecondDeriv (h : ℝ) (w : ℤ → ℝ) : ℝ :=
  (1 / (12 * h ^ 2)) * (-30 * w 0 + 32 * w 1 - 2 * w 2)
theorem fdNeumannLeftBdySecondDeriv_def (h : ℝ) (w : ℤ → ℝ) : fdNeumannLeftBdySecondDeriv h w =
    (1 / (12 * h ^ 2)) * (-30 * w 0 + 32 * w 1 - 2 * w 2) := rfl
/-- Right boundary homogeneous Neumann stencil at `x_{m+1}`. -/
noncomputable def fdNeumannRightBdySecondDeriv (h : ℝ) (w : ℤ → ℝ) (m : ℕ) : ℝ :=
  (1 / (12 * h ^ 2)) * (-2 * w ((m : ℤ) - 1) + 32 * w (m : ℤ) - 30 * w ((m : ℤ) + 1))
theorem fdNeumannRightBdySecondDeriv_def (h : ℝ) (w : ℤ → ℝ) (m : ℕ) :
    fdNeumannRightBdySecondDeriv h w m = (1 / (12 * h ^ 2)) *
      (-2 * w ((m : ℤ) - 1) + 32 * w (m : ℤ) - 30 * w ((m : ℤ) + 1)) := rfl

theorem fdInteriorSecondDeriv_one_eq_fdDirichletLeftSecondDeriv (h : ℝ) (w : ℤ → ℝ)
    (hw : w (-1) = 5 * w 0 - 10 * w 1 + 10 * w 2 - 5 * w 3 + w 4) :
    fdInteriorSecondDeriv h w 1 = fdDirichletLeftSecondDeriv h w := by
  rw [fdInteriorSecondDeriv_def, fdDirichletLeftSecondDeriv_def]
  simp only [show (1 : ℤ) - 2 = -1 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) + 2 = 3 by rfl, hw]; ring
theorem fdInteriorSecondDeriv_eq_fdDirichletRightSecondDeriv (h : ℝ) (w : ℤ → ℝ) (m : ℕ)
    (hw : w ((m : ℤ) + 2) = w ((m : ℤ) - 3) - 5 * w ((m : ℤ) - 2) + 10 * w ((m : ℤ) - 1) -
      10 * w (m : ℤ) + 5 * w ((m : ℤ) + 1)) :
    fdInteriorSecondDeriv h w (m : ℤ) = fdDirichletRightSecondDeriv h w m := by
  rw [fdInteriorSecondDeriv_def, fdDirichletRightSecondDeriv_def, hw]; ring
private lemma poly_eval_shift_eq_sum {d : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ d) (x₀ Δ : ℝ) :
    p.eval (x₀ + Δ) = ∑ r ∈ Finset.range (d + 1), (Polynomial.taylor x₀ p).coeff r * Δ ^ r := by
  have ht : (Polynomial.taylor x₀ p).natDegree < d + 1 := by
    rw [Polynomial.natDegree_taylor]; exact Nat.lt_succ_of_le hp
  rw [add_comm, ← Polynomial.taylor_eval x₀ p Δ, Polynomial.eval_eq_sum_range' ht Δ]
theorem dirichletLeftGhostExtrap_poly_exact (p : ℝ[X]) (hp : p.natDegree ≤ 4) (x₀ h : ℝ) :
    p.eval (x₀ + (-1 : ℤ) * h) = 5 * p.eval (x₀ + (0 : ℤ) * h) - 10 * p.eval (x₀ + (1 : ℤ) * h) +
      10 * p.eval (x₀ + (2 : ℤ) * h) - 5 * p.eval (x₀ + (3 : ℤ) * h) +
      p.eval (x₀ + (4 : ℤ) * h) := by
  simp only [poly_eval_shift_eq_sum p hp x₀, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]; norm_num; ring
theorem dirichletRightGhostExtrap_poly_exact (p : ℝ[X]) (hp : p.natDegree ≤ 4) (m : ℕ)
    (x₀ h : ℝ) : p.eval (x₀ + (((m : ℤ) + 2 : ℤ) : ℝ) * h) =
      p.eval (x₀ + (((m : ℤ) - 3 : ℤ) : ℝ) * h) - 5 * p.eval (x₀ + (((m : ℤ) - 2 : ℤ) : ℝ) * h) +
        10 * p.eval (x₀ + (((m : ℤ) - 1 : ℤ) : ℝ) * h) - 10 * p.eval (x₀ + (m : ℝ) * h) +
        5 * p.eval (x₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * h) := by
  have hshift := dirichletLeftGhostExtrap_poly_exact p hp (x₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * h) (-h)
  have hc : ∀ k : ℤ, x₀ + ((m : ℤ) + k : ℤ) * h =
      (x₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * h) + ((1 - k : ℤ) : ℝ) * (-h) := fun k ↦ by push_cast; ring
  have hm0 : x₀ + (m : ℝ) * h = (x₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * h) + ((1 : ℤ) : ℝ) * (-h) := by
    push_cast; ring
  simp only [sub_eq_add_neg]; rw [hc 2, hc (-3), hc (-2), hc (-1), hm0, hc 1]
  norm_num at hshift ⊢; linarith
theorem fdInteriorSecondDeriv_one_eq_fdNeumannLeftInnerSecondDeriv (h : ℝ) (w : ℤ → ℝ)
    (hw : w (-1) = w 1) : fdInteriorSecondDeriv h w 1 = fdNeumannLeftInnerSecondDeriv h w := by
  rw [fdInteriorSecondDeriv_def, fdNeumannLeftInnerSecondDeriv_def]
  simp only [show (1 : ℤ) - 2 = -1 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) + 2 = 3 by rfl, hw]; ring
theorem fdInteriorSecondDeriv_zero_eq_fdNeumannLeftBdySecondDeriv (h : ℝ) (w : ℤ → ℝ)
    (hw1 : w (-1) = w 1) (hw2 : w (-2) = w 2) :
    fdInteriorSecondDeriv h w 0 = fdNeumannLeftBdySecondDeriv h w := by
  rw [fdInteriorSecondDeriv_def, fdNeumannLeftBdySecondDeriv_def]
  simp only [zero_sub, zero_add, hw1, hw2]; ring
theorem fdInteriorSecondDeriv_eq_fdNeumannRightInnerSecondDeriv (h : ℝ) (w : ℤ → ℝ) (m : ℕ)
    (hw : w ((m : ℤ) + 2) = w (m : ℤ)) :
    fdInteriorSecondDeriv h w (m : ℤ) = fdNeumannRightInnerSecondDeriv h w m := by
  rw [fdInteriorSecondDeriv_def, fdNeumannRightInnerSecondDeriv_def, hw]; ring
theorem fdInteriorSecondDeriv_succ_eq_fdNeumannRightBdySecondDeriv (h : ℝ) (w : ℤ → ℝ) (m : ℕ)
    (hw1 : w ((m : ℤ) + 2) = w (m : ℤ)) (hw2 : w ((m : ℤ) + 3) = w ((m : ℤ) - 1)) :
    fdInteriorSecondDeriv h w ((m : ℤ) + 1) = fdNeumannRightBdySecondDeriv h w m := by
  rw [fdInteriorSecondDeriv_def, fdNeumannRightBdySecondDeriv_def,
    show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring, show (m : ℤ) + 1 - 1 = (m : ℤ) by ring,
    show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, show (m : ℤ) + 1 + 2 = (m : ℤ) + 3 by ring,
    hw1, hw2]; ring

/-! ### 3. Polynomial Exactness and Analytic Taylor Consistency Theorems -/

private lemma two_mul_taylor_coeff_two (p : ℝ[X]) (x : ℝ) :
    2 * (Polynomial.taylor x p).coeff 2 = iteratedDeriv 2 (fun t ↦ p.eval t) x := by
  have hiter : ∀ k y, iteratedDeriv k (fun t ↦ p.eval t) y = (Polynomial.derivative^[k] p).eval y :=
    fun k ↦ by induction k with | zero => simp | succ k ih =>
      intro y; rw [iteratedDeriv_succ, show iteratedDeriv k (fun t ↦ p.eval t) =
        fun t ↦ (Polynomial.derivative^[k] p).eval t from funext ih,
        Polynomial.deriv, Function.iterate_succ_apply']
  rw [hiter, Polynomial.taylor_coeff]
  simpa [LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul, Nat.factorial] using
    congrArg (fun q : ℝ[X] ↦ q.eval x)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := 2)) p)
theorem fdInteriorSecondDeriv_poly_exact (p : ℝ[X]) (hp : p.natDegree ≤ 5) (x₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) : fdInteriorSecondDeriv h (fun j ↦ p.eval (x₀ + (j : ℝ) * h)) 0 =
      iteratedDeriv 2 (fun t ↦ p.eval t) x₀ := by
  rw [fdInteriorSecondDeriv_def, ← two_mul_taylor_coeff_two p x₀]
  simp only [zero_sub, zero_add, poly_eval_shift_eq_sum p hp x₀, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]; norm_num; field_simp [hh]; ring
theorem fdInteriorSecondDeriv_pow_six_error (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fdInteriorSecondDeriv h (fun j ↦ (x₀ + (j : ℝ) * h) ^ 6) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) x₀ = -8 * h ^ 4 := by
  rw [fdInteriorSecondDeriv_def, iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  field_simp [hh]; ring
theorem fdDirichletLeftSecondDeriv_poly_exact (p : ℝ[X]) (hp : p.natDegree ≤ 4) (x₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) : fdDirichletLeftSecondDeriv h (fun j ↦ p.eval (x₀ + (j : ℝ) * h)) =
      iteratedDeriv 2 (fun t ↦ p.eval t) (x₀ + h) := by
  rw [fdDirichletLeftSecondDeriv_def, ← two_mul_taylor_coeff_two p (x₀ + h)]
  have hs : ∀ k : ℝ, p.eval (x₀ + k * h) = p.eval ((x₀ + h) + (k - 1) * h) := fun k ↦ by
    congr 1; ring
  simp only [hs, poly_eval_shift_eq_sum p hp (x₀ + h), Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]; norm_num; field_simp [hh]; ring
theorem fdDirichletLeftSecondDeriv_pow_five_error (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fdDirichletLeftSecondDeriv h (fun j ↦ (x₀ + (j : ℝ) * h) ^ 5) -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 5) (x₀ + h) = -10 * h ^ 3 := by
  rw [fdDirichletLeftSecondDeriv_def, iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  field_simp [hh]; ring
private noncomputable def taylorPoly (n : ℕ) (f : ℝ → ℝ) (x Δ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1), ((r.factorial : ℝ)⁻¹ * Δ ^ r) * iteratedDeriv r f x
private lemma taylorPoly_zero (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : taylorPoly n f x 0 = f x := by
  rw [taylorPoly, Finset.sum_eq_single 0] <;> simp (config := { contextual := true }) [zero_pow]
private lemma contDiff_iteratedDeriv_two (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (iteratedDeriv 2 f) := by
  have hcomp : ∀ m, iteratedDeriv m (iteratedDeriv 2 f) = iteratedDeriv (m + 2) f := fun m ↦ by
    ext z; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  rw [contDiff_nat_iff_iteratedDeriv]; refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hcomp]; exact hf.continuous_iteratedDeriv (m + 2)
      (by exact_mod_cast Nat.add_le_add_right hm 2)
  · rw [hcomp]
    exact hf.differentiable_iteratedDeriv (m + 2) (by exact_mod_cast Nat.add_lt_add_right hm 2)
private lemma taylor_rem_step (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) {a b x : ℝ}
    (k h M : ℝ) (hx : x ∈ Set.Icc a b) (hy : x + k * h ∈ Set.Icc a b)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f (x + k * h) - taylorPoly n f x (k * h)| ≤
      M * (|k| * |h|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases eq_or_ne x (x + k * h) with hxy | hxy
  · have hk0 : k * h = 0 := by linarith
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
    rw [← hxy, hk0, taylorPoly_zero, sub_self, abs_zero]; positivity
  · obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxy hf.contDiffOn
    have htay : taylorWithinEval f n (Set.uIcc x (x + k * h)) x (x + k * h) =
        taylorPoly n f x (k * h) := by
      rw [taylor_within_apply, taylorPoly]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : (r : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
        exact_mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      rw [add_sub_cancel_left, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_uIcc hxy) ((hf.of_le hr_le).contDiffAt) Set.left_mem_uIcc]
    rw [← htay, hrem, add_sub_cancel_left, abs_div, abs_mul, abs_pow, abs_mul, Nat.abs_cast]
    gcongr; exact hM c (Set.uIcc_subset_Icc hx hy (Set.Ioo_subset_Icc_self hc))
private lemma abs_four_comb_le {c₁ c₂ c₃ c₄ r₁ r₂ r₃ r₄ b₁ b₂ b₃ b₄ B : ℝ}
    (h₁ : |r₁| ≤ b₁) (h₂ : |r₂| ≤ b₂) (h₃ : |r₃| ≤ b₃) (h₄ : |r₄| ≤ b₄)
    (hB : |c₁| * b₁ + |c₂| * b₂ + |c₃| * b₃ + |c₄| * b₄ ≤ B) :
    |c₁ * r₁ + c₂ * r₂ + c₃ * r₃ + c₄ * r₄| ≤ B := by
  have htri : |c₁ * r₁ + c₂ * r₂ + c₃ * r₃ + c₄ * r₄| ≤
      |c₁ * r₁| + |c₂ * r₂| + |c₃ * r₃| + |c₄ * r₄| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  simp only [abs_mul] at htri
  exact htri.trans ((add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _))).trans hB)
theorem fdInteriorSecondDeriv_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {x h M : ℝ}
    (hh : h ≠ 0) (hM : ∀ t ∈ Set.Icc (x - 2 * |h|) (x + 2 * |h|), |iteratedDeriv 6 f t| ≤ M) :
    |fdInteriorSecondDeriv h (fun j ↦ f (x + (j : ℝ) * h)) 0 - iteratedDeriv 2 f x| ≤
      (1 / 54) * M * h ^ 4 := by
  let R : ℝ → ℝ := fun k ↦ f (x + k * h) - taylorPoly 5 f x (k * h)
  have hx : x ∈ Set.Icc (x - 2 * |h|) (x + 2 * |h|) :=
    ⟨by linarith [abs_nonneg h], by linarith [abs_nonneg h]⟩
  have hm : ∀ c : ℝ, |c| ≤ 2 → x + c * h ∈ Set.Icc (x - 2 * |h|) (x + 2 * |h|) := fun c hc ↦ by
    have hab : |c * h| ≤ 2 * |h| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg h)
    exact ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩
  have hR_eq : ∀ k : ℝ, f (x + k * h) = taylorPoly 5 f x (k * h) + R k := fun k ↦ by dsimp [R]; ring
  have herr : fdInteriorSecondDeriv h (fun j ↦ f (x + (j : ℝ) * h)) 0 - iteratedDeriv 2 f x =
      (-(1 / (12 * h ^ 2))) * R (-2) + (16 / (12 * h ^ 2)) * R (-1) +
        (16 / (12 * h ^ 2)) * R 1 + (-(1 / (12 * h ^ 2))) * R 2 := by
    have hf0 : f x = taylorPoly 5 f x 0 + R 0 := by simpa using hR_eq 0
    rw [fdInteriorSecondDeriv_def]; simp only [zero_sub, zero_add, Int.cast_neg, Int.cast_ofNat,
      Int.cast_one, Int.cast_zero, zero_mul, add_zero]
    rw [hf0, hR_eq (-2), hR_eq (-1), hR_eq 1, hR_eq 2, taylorPoly_zero,
      show R 0 = 0 by simp [R, taylorPoly_zero]]
    simp only [taylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]; field_simp [hh]; ring
  rw [herr]; refine abs_four_comb_le (taylor_rem_step 5 hf (-2) h M hx (hm (-2) (by norm_num)) hM)
    (taylor_rem_step 5 hf (-1) h M hx (hm (-1) (by norm_num)) hM)
    (taylor_rem_step 5 hf 1 h M hx (hm 1 (by norm_num)) hM)
    (taylor_rem_step 5 hf 2 h M hx (hm 2 (by norm_num)) hM) ?_
  have hpos12 : 0 < 12 * h ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr hh)
  have hpow6 : |h| ^ 6 = h ^ 2 * h ^ 4 := by rw [show |h| ^ 6 = (|h| ^ 2) ^ 3 by ring, sq_abs]; ring
  simp only [abs_neg, abs_div, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos hpos12]
  norm_num [Nat.factorial]; refine le_of_eq ?_
  rw [show (2 * |h|) ^ 6 = 64 * |h| ^ 6 by ring, hpow6]; field_simp [hh]; ring
theorem fdDirichletLeftSecondDeriv_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) {x₀ h M : ℝ}
    (hh : 0 < h) (hM : ∀ t ∈ Set.Icc x₀ (x₀ + 4 * h), |iteratedDeriv 5 f t| ≤ M) :
    |fdDirichletLeftSecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) - iteratedDeriv 2 f (x₀ + h)| ≤
      (97 / 360) * M * h ^ 3 := by
  let R : ℝ → ℝ := fun k ↦ f ((x₀ + h) + k * h) - taylorPoly 4 f (x₀ + h) (k * h)
  have hx1 : x₀ + h ∈ Set.Icc x₀ (x₀ + 4 * h) := ⟨by linarith, by linarith⟩
  have hm : ∀ k : ℝ, -1 ≤ k → k ≤ 3 → (x₀ + h) + k * h ∈ Set.Icc x₀ (x₀ + 4 * h) := fun k _ _ ↦
    ⟨by nlinarith, by nlinarith⟩
  have hR_eq : ∀ k : ℝ, f (x₀ + k * h) = taylorPoly 4 f (x₀ + h) ((k - 1) * h) + R (k - 1) :=
    fun k ↦ by dsimp [R]; rw [show x₀ + k * h = x₀ + h + (k - 1) * h by ring]; ring
  have herr : fdDirichletLeftSecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) -
      iteratedDeriv 2 f (x₀ + h) = (11 / (12 * h ^ 2)) * R (-1) + (6 / (12 * h ^ 2)) * R 1 +
        (4 / (12 * h ^ 2)) * R 2 + (-(1 / (12 * h ^ 2))) * R 3 := by
    have hf0 : f x₀ = taylorPoly 4 f (x₀ + h) (-h) + R (-1) := by simpa using hR_eq 0
    have hf1 : f (x₀ + h) = taylorPoly 4 f (x₀ + h) 0 + R 0 := by simpa using hR_eq 1
    rw [fdDirichletLeftSecondDeriv_def]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_mul, add_zero, one_mul]
    rw [hf0, hf1, hR_eq 2, hR_eq 3, hR_eq 4, show (2 : ℝ) - 1 = 1 by ring,
      show (3 : ℝ) - 1 = 2 by ring, show (4 : ℝ) - 1 = 3 by ring, taylorPoly_zero,
      show R 0 = 0 by simp [R, taylorPoly_zero]]
    simp only [taylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]; field_simp [hh.ne']; ring
  rw [herr]; refine abs_four_comb_le
    (taylor_rem_step 4 hf (-1) h M hx1 (hm (-1) le_rfl (by norm_num)) hM)
    (taylor_rem_step 4 hf 1 h M hx1 (hm 1 (by norm_num) (by norm_num)) hM)
    (taylor_rem_step 4 hf 2 h M hx1 (hm 2 (by norm_num) (by norm_num)) hM)
    (taylor_rem_step 4 hf 3 h M hx1 (hm 3 (by norm_num) le_rfl) hM) ?_
  have hpos12 : 0 < 12 * h ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr hh.ne')
  simp only [abs_neg, abs_div, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 11),
    abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos hpos12, abs_of_pos hh]
  norm_num [Nat.factorial]; refine le_of_eq ?_; field_simp [hh.ne']; ring
private lemma neumannLeftBdy_taylor_aux {f : ℝ → ℝ} {n : ℕ} (hn : n = 4 ∨ n = 5)
    (hf : ContDiff ℝ (n + 1) f) {a h M : ℝ} (hh : 0 < h) (hf1 : deriv f a = 0)
    (hf3 : iteratedDeriv 3 f a = 0) (hf5 : n = 5 → iteratedDeriv 5 f a = 0)
    (hM : ∀ t ∈ Set.Icc a (a + 2 * h), |iteratedDeriv (n + 1) f t| ≤ M) :
    |fdNeumannLeftBdySecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) - iteratedDeriv 2 f a| ≤
      ((32 + 2 * 2 ^ (n + 1)) / (12 * ((n + 1).factorial : ℝ))) * M * h ^ (n - 1) := by
  let R : ℝ → ℝ := fun k ↦ f (a + k * h) - taylorPoly n f a (k * h)
  have ha : a ∈ Set.Icc a (a + 2 * h) := ⟨le_rfl, by linarith⟩
  have hf1' : iteratedDeriv 1 f a = 0 := by simpa [iteratedDeriv_one] using hf1
  have hR_eq : ∀ k : ℝ, f (a + k * h) = taylorPoly n f a (k * h) + R k := fun k ↦ by dsimp [R]; ring
  have herr : fdNeumannLeftBdySecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) - iteratedDeriv 2 f a =
      (32 / (12 * h ^ 2)) * R 1 + (-(2 / (12 * h ^ 2))) * R 2 + 0 * 0 + 0 * 0 := by
    have hf0 : f a = taylorPoly n f a 0 + R 0 := by simpa using hR_eq 0
    rw [fdNeumannLeftBdySecondDeriv_def]; simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat,
      zero_mul, add_zero]
    rw [hf0, hR_eq 1, hR_eq 2, taylorPoly_zero, show R 0 = 0 by simp [R, taylorPoly_zero]]
    rcases hn with rfl | rfl
    · simp only [taylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hf1', hf3]; norm_num [Nat.factorial]; field_simp [hh.ne']; ring
    · simp only [taylorPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hf1', hf3, hf5 rfl]; norm_num [Nat.factorial]; field_simp [hh.ne']; ring
  have hpos12 : 0 < 12 * h ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr hh.ne')
  rw [herr]; refine abs_four_comb_le (taylor_rem_step n hf 1 h M ha ⟨by linarith, by linarith⟩ hM)
    (taylor_rem_step n hf 2 h M ha ⟨by linarith, by linarith⟩ hM) (le_refl |0|) (le_refl |0|) ?_
  simp only [abs_neg, abs_div, abs_zero, zero_mul, add_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 32), abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hpos12, abs_of_pos hh]
  rcases hn with rfl | rfl <;>
    (norm_num [Nat.factorial]; refine le_of_eq ?_; field_simp [hh.ne']; ring)
theorem fdNeumannLeftBdySecondDeriv_taylor_bound_order3 {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f)
    {a h M : ℝ} (hh : 0 < h) (hf1 : deriv f a = 0) (hf3 : iteratedDeriv 3 f a = 0)
    (hM : ∀ t ∈ Set.Icc a (a + 2 * h), |iteratedDeriv 5 f t| ≤ M) :
    |fdNeumannLeftBdySecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) - iteratedDeriv 2 f a| ≤
      (1 / 15) * M * h ^ 3 := by
  have h1 := neumannLeftBdy_taylor_aux (n := 4) (Or.inl rfl) hf hh hf1 hf3
    (fun h4 ↦ absurd h4 (by decide)) hM
  norm_num [Nat.factorial] at h1; exact h1
theorem fdNeumannLeftBdySecondDeriv_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {a h M : ℝ}
    (hh : 0 < h) (hf1 : deriv f a = 0) (hf3 : iteratedDeriv 3 f a = 0)
    (hf5 : iteratedDeriv 5 f a = 0)
    (hM : ∀ t ∈ Set.Icc a (a + 2 * h), |iteratedDeriv 6 f t| ≤ M) :
    |fdNeumannLeftBdySecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) - iteratedDeriv 2 f a| ≤
      (1 / 54) * M * h ^ 4 := by
  have h1 := neumannLeftBdy_taylor_aux (n := 5) (Or.inr rfl) hf hh hf1 hf3 (fun _ ↦ hf5) hM
  norm_num [Nat.factorial] at h1; exact h1
private lemma neumannLeftInner_taylor_aux {f : ℝ → ℝ} {n : ℕ} (hn : n = 4 ∨ n = 5)
    (hf : ContDiff ℝ (n + 1) f) {a h M : ℝ} (hh : 0 < h) (hf1 : deriv f a = 0)
    (hf3 : iteratedDeriv 3 f a = 0) (hf5 : n = 5 → iteratedDeriv 5 f a = 0)
    (hM : ∀ t ∈ Set.Icc a (a + 3 * h), |iteratedDeriv (n + 1) f t| ≤ M) :
    |fdNeumannLeftInnerSecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) - iteratedDeriv 2 f (a + h)| ≤
      ((31 + 16 * 2 ^ (n + 1) + 3 ^ (n + 1)) / (12 * ((n + 1).factorial : ℝ)) +
        1 / ((n - 1).factorial : ℝ)) * M * h ^ (n - 1) := by
  let R : ℝ → ℝ := fun k ↦ f (a + k * h) - taylorPoly n f a (k * h)
  let P2 : ℝ :=
    ∑ k ∈ Finset.range (n - 1), ((k.factorial : ℝ)⁻¹ * h ^ k) * iteratedDeriv (k + 2) f a
  let R2 : ℝ := iteratedDeriv 2 f (a + h) - P2
  have ha : a ∈ Set.Icc a (a + 3 * h) := ⟨le_rfl, by linarith⟩
  have hR2d : |R2| ≤ M * h ^ (n - 1) / ((n - 1).factorial : ℝ) := by
    have hcomp : ∀ m, iteratedDeriv m (iteratedDeriv 2 f) = iteratedDeriv (m + 2) f := fun m ↦ by
      ext z; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    rcases hn with rfl | rfl
    · have hb := taylor_rem_step 2 (contDiff_iteratedDeriv_two 3 hf) 1 h M ha
        ⟨by linarith, by linarith⟩ fun t ht ↦ by rw [hcomp]; exact hM t ht
      have hs : taylorPoly 2 (iteratedDeriv 2 f) a (1 * h) = P2 := by
        rw [taylorPoly]; exact Finset.sum_congr rfl fun r _ ↦ by rw [one_mul, hcomp]
      rw [hs] at hb; simpa [R2, abs_of_pos hh] using hb
    · have hb := taylor_rem_step 3 (contDiff_iteratedDeriv_two 4 hf) 1 h M ha
        ⟨by linarith, by linarith⟩ fun t ht ↦ by rw [hcomp]; exact hM t ht
      have hs : taylorPoly 3 (iteratedDeriv 2 f) a (1 * h) = P2 := by
        rw [taylorPoly]; exact Finset.sum_congr rfl fun r _ ↦ by rw [one_mul, hcomp]
      rw [hs] at hb; simpa [R2, abs_of_pos hh] using hb
  have hf1' : iteratedDeriv 1 f a = 0 := by simpa [iteratedDeriv_one] using hf1
  have hR_eq : ∀ k : ℝ, f (a + k * h) = taylorPoly n f a (k * h) + R k := fun k ↦ by dsimp [R]; ring
  have herr : fdNeumannLeftInnerSecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) -
      iteratedDeriv 2 f (a + h) = (-(31 / (12 * h ^ 2))) * R 1 + (16 / (12 * h ^ 2)) * R 2 +
        (-(1 / (12 * h ^ 2))) * R 3 + (-1) * R2 := by
    have hf0 : f a = taylorPoly n f a 0 + R 0 := by simpa using hR_eq 0
    have hf2val : iteratedDeriv 2 f (a + h) = P2 + R2 := by dsimp [R2]; ring
    rw [fdNeumannLeftInnerSecondDeriv_def, hf2val]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_mul, add_zero]
    rw [hf0, hR_eq 1, hR_eq 2, hR_eq 3, taylorPoly_zero, show R 0 = 0 by simp [R, taylorPoly_zero]]
    rcases hn with rfl | rfl
    · simp only [taylorPoly, P2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, hf1', hf3]; norm_num [Nat.factorial]; field_simp [hh.ne']; ring
    · simp only [taylorPoly, P2, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, hf1', hf3, hf5 rfl]; norm_num [Nat.factorial]; field_simp [hh.ne']; ring
  have hpos12 : 0 < 12 * h ^ 2 := mul_pos (by norm_num) (sq_pos_iff.mpr hh.ne')
  rw [herr]; refine abs_four_comb_le (taylor_rem_step n hf 1 h M ha ⟨by linarith, by linarith⟩ hM)
    (taylor_rem_step n hf 2 h M ha ⟨by linarith, by linarith⟩ hM)
    (taylor_rem_step n hf 3 h M ha ⟨by linarith, by linarith⟩ hM) hR2d ?_
  simp only [abs_neg, abs_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 31),
    abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos hpos12, abs_of_pos hh]
  rcases hn with rfl | rfl <;>
    (norm_num [Nat.factorial]; refine le_of_eq ?_; field_simp [hh.ne']; ring)
theorem fdNeumannLeftInnerSecondDeriv_taylor_bound_order3 {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f)
    {a h M : ℝ} (hh : 0 < h) (hf1 : deriv f a = 0) (hf3 : iteratedDeriv 3 f a = 0)
    (hM : ∀ t ∈ Set.Icc a (a + 3 * h), |iteratedDeriv 5 f t| ≤ M) :
    |fdNeumannLeftInnerSecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) -
        iteratedDeriv 2 f (a + h)| ≤ (57 / 80) * M * h ^ 3 := by
  have h1 := neumannLeftInner_taylor_aux (n := 4) (Or.inl rfl) hf hh hf1 hf3
    (fun h4 ↦ absurd h4 (by decide)) hM
  norm_num [Nat.factorial] at h1; exact h1
theorem fdNeumannLeftInnerSecondDeriv_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {a h M : ℝ}
    (hh : 0 < h) (hf1 : deriv f a = 0) (hf3 : iteratedDeriv 3 f a = 0)
    (hf5 : iteratedDeriv 5 f a = 0)
    (hM : ∀ t ∈ Set.Icc a (a + 3 * h), |iteratedDeriv 6 f t| ≤ M) :
    |fdNeumannLeftInnerSecondDeriv h (fun j ↦ f (a + (j : ℝ) * h)) -
        iteratedDeriv 2 f (a + h)| ≤ (67 / 270) * M * h ^ 4 := by
  have h1 := neumannLeftInner_taylor_aux (n := 5) (Or.inr rfl) hf hh hf1 hf3 (fun _ ↦ hf5) hM
  norm_num [Nat.factorial] at h1; exact h1
theorem fdNeumannLeftBdySecondDeriv_cubic_counterexample {h : ℝ} (hh : h ≠ 0) :
    deriv (fun x : ℝ ↦ x ^ 3) 0 = 0 ∧ fdNeumannLeftBdySecondDeriv h (fun j ↦ ((j : ℝ) * h) ^ 3) -
      iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) 0 = (4 / 3) * h := by
  refine ⟨by simp, ?_⟩
  rw [fdNeumannLeftBdySecondDeriv_def, iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  field_simp [hh]; ring
theorem fdNeumannLeftBdySecondDeriv_quintic_counterexample {h : ℝ} (hh : h ≠ 0) :
    deriv (fun x : ℝ ↦ x ^ 5) 0 = 0 ∧ iteratedDeriv 3 (fun x : ℝ ↦ x ^ 5) 0 = 0 ∧
      fdNeumannLeftBdySecondDeriv h (fun j ↦ ((j : ℝ) * h) ^ 5) -
        iteratedDeriv 2 (fun x : ℝ ↦ x ^ 5) 0 = -(8 / 3) * h ^ 3 := by
  refine ⟨by simp, by rw [iteratedDeriv_pow]; simp, ?_⟩
  rw [fdNeumannLeftBdySecondDeriv_def, iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  field_simp [hh]; ring
private lemma reflect_deriv_zero {f : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hk : iteratedDeriv k f c = 0) : iteratedDeriv k (fun t ↦ f (c - t)) 0 = 0 := by
  have h := congrFun (iteratedDeriv_comp_const_sub k f c) 0
  simp only [smul_eq_mul, sub_zero] at h; rw [h, hk, mul_zero]
private lemma reflect_grid_sub (f : ℝ → ℝ) (m : ℕ) (x₀ h : ℝ) (d : ℤ) :
    f (x₀ + (((m : ℤ) - d : ℤ) : ℝ) * h) =
      (fun t ↦ f (x₀ + ((m : ℝ) + 1) * h - t)) (0 + ((d + 1 : ℤ) : ℝ) * h) := by
  dsimp; congr 1; push_cast; ring
private lemma reflect_iteratedDeriv_even (k : ℕ) (f : ℝ → ℝ) (c y : ℝ) :
    iteratedDeriv (2 * k) (fun t ↦ f (c - t)) y = iteratedDeriv (2 * k) f (c - y) := by
  have h := congrFun (iteratedDeriv_comp_const_sub (2 * k) f c) y
  simp only [smul_eq_mul, pow_mul, neg_sq, one_pow, one_mul] at h; exact h
theorem fdDirichletRightSecondDeriv_poly_exact (p : ℝ[X]) (hp : p.natDegree ≤ 4) (m : ℕ)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fdDirichletRightSecondDeriv h (fun j ↦ p.eval (x₀ + (j : ℝ) * h)) m =
      iteratedDeriv 2 (fun t ↦ p.eval t) (x₀ + (m : ℝ) * h) := by
  rw [fdDirichletRightSecondDeriv_def, ← two_mul_taylor_coeff_two p (x₀ + (m : ℝ) * h)]
  have hs : ∀ k : ℝ, p.eval (x₀ + k * h) = p.eval ((x₀ + (m : ℝ) * h) + (k - m) * h) := fun k ↦ by
    congr 1; ring
  simp only [hs, poly_eval_shift_eq_sum p hp (x₀ + (m : ℝ) * h), Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]; norm_num; field_simp [hh]; ring
theorem fdDirichletRightSecondDeriv_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f)
    (m : ℕ) {x₀ h M : ℝ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc (x₀ + ((m : ℝ) - 3) * h) (x₀ + ((m : ℝ) + 1) * h),
      |iteratedDeriv 5 f t| ≤ M) :
    |fdDirichletRightSecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) m -
        iteratedDeriv 2 f (x₀ + (m : ℝ) * h)| ≤ (97 / 360) * M * h ^ 3 := by
  let c : ℝ := x₀ + ((m : ℝ) + 1) * h
  have hg : ContDiff ℝ 5 (fun t ↦ f (c - t)) := hf.comp (contDiff_const.sub contDiff_id)
  have hsten : fdDirichletRightSecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) m =
      fdDirichletLeftSecondDeriv h (fun j ↦ (fun t ↦ f (c - t)) (0 + (j : ℝ) * h)) := by
    have h0 : f (x₀ + ((m : ℤ) : ℝ) * h) = (fun t ↦ f (c - t)) (0 + ((1 : ℤ) : ℝ) * h) := by
      dsimp [c]; congr 1; push_cast; ring
    have hm1 : f (x₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * h) =
        (fun t ↦ f (c - t)) (0 + ((0 : ℤ) : ℝ) * h) := by
      simp [c]
    rw [fdDirichletRightSecondDeriv_def, fdDirichletLeftSecondDeriv_def,
      reflect_grid_sub f m x₀ h 3, reflect_grid_sub f m x₀ h 2, reflect_grid_sub f m x₀ h 1,
      h0, hm1]
    dsimp [c]; ring
  have hd2 : iteratedDeriv 2 f (x₀ + (m : ℝ) * h) =
      iteratedDeriv 2 (fun t ↦ f (c - t)) (0 + h) := by
    rw [reflect_iteratedDeriv_even 1]; dsimp [c]; congr 1; ring
  rw [hsten, hd2]
  refine fdDirichletLeftSecondDeriv_taylor_bound hg hh fun t ht ↦ ?_
  have h5 := congrFun (iteratedDeriv_comp_const_sub 5 f c) t; simp only [smul_eq_mul] at h5
  rw [h5, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hM (c - t) ⟨by dsimp [c]; linarith [ht.2], by dsimp [c]; linarith [ht.1]⟩
private lemma reflect_neumann_aux {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (m : ℕ) {x₀ h : ℝ}
    (hf1 : deriv f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hf3 : iteratedDeriv 3 f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hf5 : iteratedDeriv 5 f (x₀ + ((m : ℝ) + 1) * h) = 0) :
    let c := x₀ + ((m : ℝ) + 1) * h
    ContDiff ℝ 6 (fun t ↦ f (c - t)) ∧ deriv (fun t ↦ f (c - t)) 0 = 0 ∧
      iteratedDeriv 3 (fun t ↦ f (c - t)) 0 = 0 ∧
      iteratedDeriv 5 (fun t ↦ f (c - t)) 0 = 0 ∧
      ∀ t, iteratedDeriv 6 (fun t ↦ f (c - t)) t = iteratedDeriv 6 f (c - t) :=
  ⟨hf.comp (contDiff_const.sub contDiff_id),
    by rw [← iteratedDeriv_one]; exact reflect_deriv_zero (by simpa [iteratedDeriv_one] using hf1),
    reflect_deriv_zero hf3, reflect_deriv_zero hf5, fun t ↦ reflect_iteratedDeriv_even 3 f _ t⟩
theorem fdNeumannRightBdySecondDeriv_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f)
    (m : ℕ) {x₀ h M : ℝ} (hh : 0 < h)
    (hf1 : deriv f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hf3 : iteratedDeriv 3 f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hf5 : iteratedDeriv 5 f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hM : ∀ t ∈ Set.Icc (x₀ + ((m : ℝ) - 1) * h) (x₀ + ((m : ℝ) + 1) * h),
      |iteratedDeriv 6 f t| ≤ M) :
    |fdNeumannRightBdySecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) m -
        iteratedDeriv 2 f (x₀ + ((m : ℝ) + 1) * h)| ≤ (1 / 54) * M * h ^ 4 := by
  let c : ℝ := x₀ + ((m : ℝ) + 1) * h
  obtain ⟨hg, hg1, hg3, hg5, hg6⟩ := reflect_neumann_aux hf m hf1 hf3 hf5
  have hsten : fdNeumannRightBdySecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) m =
      fdNeumannLeftBdySecondDeriv h (fun j ↦ (fun t ↦ f (c - t)) (0 + (j : ℝ) * h)) := by
    have h0 : f (x₀ + ((m : ℤ) : ℝ) * h) = (fun t ↦ f (c - t)) (0 + ((1 : ℤ) : ℝ) * h) := by
      dsimp [c]; congr 1; push_cast; ring
    have hm1 : f (x₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * h) =
        (fun t ↦ f (c - t)) (0 + ((0 : ℤ) : ℝ) * h) := by
      simp [c]
    rw [fdNeumannRightBdySecondDeriv_def, fdNeumannLeftBdySecondDeriv_def,
      reflect_grid_sub f m x₀ h 1, h0, hm1]; dsimp [c]; ring
  have hd2 : iteratedDeriv 2 f (x₀ + ((m : ℝ) + 1) * h) =
    iteratedDeriv 2 (fun t ↦ f (c - t)) 0 := by
    simpa [c] using (reflect_iteratedDeriv_even 1 f c 0).symm
  rw [hsten, hd2]
  exact fdNeumannLeftBdySecondDeriv_taylor_bound hg hh hg1 hg3 hg5 fun t ht ↦ by
    rw [hg6]; exact hM (c - t) ⟨by dsimp [c]; linarith [ht.2], by dsimp [c]; linarith [ht.1]⟩
theorem fdNeumannRightInnerSecondDeriv_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f)
    (m : ℕ) {x₀ h M : ℝ} (hh : 0 < h)
    (hf1 : deriv f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hf3 : iteratedDeriv 3 f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hf5 : iteratedDeriv 5 f (x₀ + ((m : ℝ) + 1) * h) = 0)
    (hM : ∀ t ∈ Set.Icc (x₀ + ((m : ℝ) - 2) * h) (x₀ + ((m : ℝ) + 1) * h),
      |iteratedDeriv 6 f t| ≤ M) :
    |fdNeumannRightInnerSecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) m -
        iteratedDeriv 2 f (x₀ + (m : ℝ) * h)| ≤ (67 / 270) * M * h ^ 4 := by
  let c : ℝ := x₀ + ((m : ℝ) + 1) * h
  obtain ⟨hg, hg1, hg3, hg5, hg6⟩ := reflect_neumann_aux hf m hf1 hf3 hf5
  have hsten : fdNeumannRightInnerSecondDeriv h (fun j ↦ f (x₀ + (j : ℝ) * h)) m =
      fdNeumannLeftInnerSecondDeriv h (fun j ↦ (fun t ↦ f (c - t)) (0 + (j : ℝ) * h)) := by
    have h0 : f (x₀ + ((m : ℤ) : ℝ) * h) = (fun t ↦ f (c - t)) (0 + ((1 : ℤ) : ℝ) * h) := by
      dsimp [c]; congr 1; push_cast; ring
    have hm1 : f (x₀ + (((m : ℤ) + 1 : ℤ) : ℝ) * h) =
        (fun t ↦ f (c - t)) (0 + ((0 : ℤ) : ℝ) * h) := by
      simp [c]
    rw [fdNeumannRightInnerSecondDeriv_def, fdNeumannLeftInnerSecondDeriv_def,
      reflect_grid_sub f m x₀ h 2, reflect_grid_sub f m x₀ h 1, h0, hm1]
    dsimp [c]; ring
  have hd2 : iteratedDeriv 2 f (x₀ + (m : ℝ) * h) =
      iteratedDeriv 2 (fun t ↦ f (c - t)) (0 + h) := by
    rw [reflect_iteratedDeriv_even 1]; dsimp [c]; congr 1; ring
  rw [hsten, hd2]
  exact fdNeumannLeftInnerSecondDeriv_taylor_bound hg hh hg1 hg3 hg5 fun t ht ↦ by
    rw [hg6]; exact hM (c - t) ⟨by dsimp [c]; linarith [ht.2], by dsimp [c]; linarith [ht.1]⟩

end Papers.arxiv_2507_01245

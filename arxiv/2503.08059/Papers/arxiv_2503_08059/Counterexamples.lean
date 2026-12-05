module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, Chengli Zhao, Xue Zhang, Xiaojun
   Duan, "Symbolic Neural Ordinary Differential Equations", arXiv:2503.08059 (v1),
   https://arxiv.org/abs/2503.08059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08059.Defs
public import Papers.arxiv_2503_08059.FourierAndSystems
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Polynomial

/-!
# Domain Counterexamples and Non-Vacuity Witnesses for SNODEs

Provides:
1. **Unbounded-Domain Counterexample (`not_unbounded_universal_approx_sin`)**: Proves that any
   1-input `SymNet 1 1` evaluates to a univariate polynomial `P : ℝ[X]` and therefore cannot
   uniformly approximate `u ↦ Real.sin (u 0)` within `ε = 1 / 2` over all unbounded inputs
   `u : Fin 1 → ℝ`. This documents why Theorem `\ref{universal}` in `arXiv:2503.08059v1`
   requires a compact jet/trajectory domain (see `README.md#formalization-notes`).
2. **Exact Symbolic Realization Witness (`riccatiExactSymNet`, `riccatiExactSymNet_spec`)**:
   Instantiates a concrete 1-layer `SymNet 2 1` that realizes the nonlinear Riccati vector field
   `riccatiRhs s u t = -s^2 + u` with zero error everywhere on `ℝ²`, confirming non-vacuity
   of `SymNet` and `IsSnodeSolution` on genuine nonlinear ODE dynamics.

## Main declarations

* `exists_polynomial_eq_symNet_eval`: Every `net : SymNet 1 1` restricts along `x ↦ (fun _ ↦ x)`
  to polynomial evaluation `P.eval x` for some `P : ℝ[X]`.
* `not_polynomial_uniform_approx_sin`: No univariate real polynomial uniformly approximates
  `Real.sin` within `1 / 2` on all of `ℝ`.
* `not_unbounded_universal_approx_sin`: No `SymNet 1 1` uniformly approximates `u ↦ Real.sin (u 0)`
  within `1 / 2` on all of `Fin 1 → ℝ`.
* `riccatiExactSymNet`, `riccatiExactSymNet_spec`: Explicit 1-layer `SymNet 2 1` realizing
  `-s^2 + u` with zero residual error.

## Source correspondence

* Section 3.3, Theorem 1 (lines 314–324, unbounded-domain boundary analysis) and Section 4.1,
  Equation `(ode)` (`\partial_t s = -s^2 + u`), in
  `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2503.08059v1`).
-/

public section

namespace Papers.arxiv_2503_08059

open NeuralNetwork Polynomial

/-- Every coordinate of a `SymNetChain k m mid` evaluated at constant input `fun _ ↦ x` is
represented by a univariate polynomial in `ℝ[X]`. -/
private lemma exists_polynomial_chain_eval {k m mid : ℕ} (c : SymNetChain k m mid) :
    ∃ Q : Fin mid → ℝ[X], ∀ (x : ℝ) (j : Fin mid), c.eval (fun _ ↦ x) j = (Q j).eval x := by
  induction c with
  | nil =>
    refine ⟨fun _ ↦ Polynomial.X, fun x j ↦ ?_⟩
    simp [SymNetChain.eval_nil]
  | snoc prev last ih =>
    rcases ih with ⟨Q, hQ⟩
    let polyRow : ∀ r, ℝ[X] := fun r ↦
      (∑ col, Polynomial.C (last.affine.weight r col) * Q col) +
        Polynomial.C (last.affine.bias r)
    have hpolyRow : ∀ (x : ℝ) (r : _),
        last.affine.eval (prev.eval (fun _ ↦ x)) r = (polyRow r).eval x := by
      intro x r
      simp only [polyRow, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Polynomial.eval_add,
        Polynomial.eval_C, hQ x]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [Polynomial.coe_evalRingHom]
    refine ⟨fun idx ↦ Fin.addCases
      (fun i ↦ polyRow (Fin.castAdd _ i) * polyRow (Fin.natAdd _ i))
      (fun j ↦ Q j) idx, fun x idx ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [SymNetChain.eval_snoc, SymNetLayer.eval_castAdd, SymNetLayer.leftFactor_apply,
        SymNetLayer.rightFactor_apply, Fin.addCases_left, Polynomial.eval_mul]
      rw [hpolyRow x (Fin.castAdd _ i), hpolyRow x (Fin.natAdd _ i)]
    · simp only [SymNetChain.eval_snoc, SymNetLayer.eval_natAdd, Fin.addCases_right, hQ x j]

/-- Every 1-input scalar `SymNet 1 1` evaluates along `x ↦ (fun _ ↦ x)` to a univariate
polynomial `P : ℝ[X]`. -/
theorem exists_polynomial_eq_symNet_eval (net : SymNet 1 1) :
    ∃ P : ℝ[X], ∀ x : ℝ, net.eval (fun _ ↦ x) 0 = P.eval x := by
  rcases exists_polynomial_chain_eval net.layers with ⟨Q, hQ⟩
  refine ⟨(∑ col, Polynomial.C (net.readout.weight 0 col) * Q col) +
    Polynomial.C (net.readout.bias 0), fun x ↦ ?_⟩
  simp only [SymNet.eval_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Polynomial.eval_add, Polynomial.eval_C, hQ x]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- No univariate real polynomial `P : ℝ[X]` uniformly approximates `Real.sin` within `1 / 2`
on all of `ℝ`. -/
theorem not_polynomial_uniform_approx_sin (P : ℝ[X]) :
    ¬ ∀ x : ℝ, |Real.sin x - P.eval x| < 1 / 2 := by
  intro h
  by_cases hdeg : P.natDegree = 0
  · have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hpos := h (Real.pi / 2)
    have hneg := h (-(Real.pi / 2))
    rw [hP, Polynomial.eval_C, Real.sin_pi_div_two] at hpos
    rw [hP, Polynomial.eval_C, Real.sin_neg, Real.sin_pi_div_two] at hneg
    have h1 := abs_lt.mp hpos
    have h2 := abs_lt.mp hneg
    linarith
  · have hposDeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
      (Nat.pos_of_ne_zero hdeg)
    have htend : Filter.Tendsto (fun x : ℝ ↦ |P.eval x|) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_abv_atTop (abv := abs) P hposDeg Filter.tendsto_abs_atTop_atTop
    have hev : ∀ᶠ x : ℝ in Filter.atTop, 2 < |P.eval x| :=
      htend.eventually (Filter.eventually_gt_atTop 2)
    rcases hev.exists with ⟨x, hx⟩
    have hsin : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have htri : |P.eval x| - |Real.sin x| ≤ |Real.sin x - P.eval x| := by
      have hsub := abs_sub_abs_le_abs_sub (P.eval x) (Real.sin x)
      rwa [abs_sub_comm] at hsub
    have hcontra := h x
    linarith

/-- Counterexample to the literal unbounded-`u` quantifier order in Theorem `\ref{universal}`:
no `SymNet 1 1` uniformly approximates `u ↦ Real.sin (u 0)` within `1 / 2` across all
`u : Fin 1 → ℝ`. -/
theorem not_unbounded_universal_approx_sin (net : SymNet 1 1) :
    ¬ ∀ u : Fin 1 → ℝ, |Real.sin (u 0) - net.eval u 0| < 1 / 2 := by
  intro h
  rcases exists_polynomial_eq_symNet_eval net with ⟨P, hP⟩
  refine not_polynomial_uniform_approx_sin P fun x ↦ ?_
  have hx := h (fun _ ↦ x)
  simpa [hP x] using hx

/-- Concrete 1-layer `SymNet 2 1` realizing the nonlinear 1D Riccati ODE right-hand side
`riccatiRhs s u t = -s^2 + u` (Equation `(ode)`) with zero approximation error everywhere on
`ℝ²`. -/
def riccatiExactSymNet : SymNet 2 1 where
  depth := 1
  topDim := 1 + 2
  layers := SymNetChain.nil.snoc ⟨{
    weight := Matrix.of fun idx col ↦
      Fin.addCases
        (fun _ ↦ if col = 0 then (1 : ℝ) else 0)
        (fun _ ↦ if col = 0 then (1 : ℝ) else 0) idx
    bias := 0
  }⟩
  readout := {
    weight := Matrix.of fun _ col ↦
      Fin.addCases
        (fun _ ↦ (-1 : ℝ))
        (fun j ↦ if j = 1 then (1 : ℝ) else 0) col
    bias := 0
  }

/-- Verification that `riccatiExactSymNet` computes `riccatiRhs (z 0) (z 1) t = -(z 0)^2 + z 1`
with zero error for all `(s, u) = (z 0, z 1) ∈ ℝ²` and all `t ∈ ℝ`. -/
theorem riccatiExactSymNet_spec (z : Fin 2 → ℝ) (t : ℝ) :
    riccatiExactSymNet.eval z 0 = riccatiRhs (z 0) (z 1) t := by
  simp only [riccatiExactSymNet, riccatiRhs_apply, SymNet.eval_apply, SymNetChain.eval_snoc,
    SymNetChain.eval_nil, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, SymNetLayer.eval_castAdd, SymNetLayer.eval_natAdd,
    SymNetLayer.leftFactor_apply, SymNetLayer.rightFactor_apply, Matrix.of_apply,
    Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one, Fin.sum_univ_two,
    Pi.zero_apply, add_zero]
  norm_num
  ring

end Papers.arxiv_2503_08059

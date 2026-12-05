module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou,
"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions",
arXiv:2505.07183 (v1), https://arxiv.org/abs/2505.07183.
Original paper copyright (c) 2025 Xiaorong Zou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Second-Order Mixed BVPs and Analytical Benchmarks

Continuous formulation and analytical benchmark theory for second-order ordinary differential
equations with two-point linear boundary conditions on compact intervals `[s, e]`, formalizing
Sections 1, 3 (cut-off restriction), and 5 (Table 1 boundary matrices, Section 5.1 homogeneous
damped oscillator benchmarks, and Section 5.3 manufactured non-homogeneous test problems) of
Xiaorong Zou, *"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed
Boundary Conditions"* (`arXiv:2505.07183v1`), under standard Lean axioms.

## Main declarations

* **Continuous BVP formulation & cut-off restriction**:
  `Papers.arxiv_2505_07183.boundaryTraceVec`,
  `Papers.arxiv_2505_07183.boundaryTraceVec_congr_of_eqOn`,
  `Papers.arxiv_2505_07183.boundaryTraceVec_of_contDiff`,
  `Papers.arxiv_2505_07183.IsSecondOrderBVPSol`,
  `Papers.arxiv_2505_07183.isSecondOrderBVPSol_of_contDiff`,
  `Papers.arxiv_2505_07183.IsLinearSecondOrderBVPSol`,
  `Papers.arxiv_2505_07183.isLinearSecondOrderBVPSol_iff_isSecondOrderBVPSol`,
  `Papers.arxiv_2505_07183.isLinearSecondOrderBVPSol_of_contDiff`,
  `Papers.arxiv_2505_07183.cutoffRHS`,
  `Papers.arxiv_2505_07183.derivWithin_cutoff_Icc_eq`,
  `Papers.arxiv_2505_07183.iteratedDerivWithin_two_cutoff_Icc_eq`,
  `Papers.arxiv_2505_07183.isSecondOrderBVPSol_of_cutoff_sol`,
  `Papers.arxiv_2505_07183.iteratedDeriv_cutoffRHS_eq_zero_endpoints`.
* **Table 1 boundary matrices**:
  `Papers.arxiv_2505_07183.neumannBoundaryMatrix`,
  `Papers.arxiv_2505_07183.dirichletBoundaryMatrix`,
  `Papers.arxiv_2505_07183.mix1BoundaryMatrix`,
  `Papers.arxiv_2505_07183.mix2BoundaryMatrix`,
  `Papers.arxiv_2505_07183.rank_neumannBoundaryMatrix`,
  `Papers.arxiv_2505_07183.rank_dirichletBoundaryMatrix`,
  `Papers.arxiv_2505_07183.rank_mix1BoundaryMatrix`,
  `Papers.arxiv_2505_07183.rank_mix2BoundaryMatrix`.
* **Section 5.1 homogeneous benchmark & dichotomies**:
  `Papers.arxiv_2505_07183.dampedBenchSol1`,
  `Papers.arxiv_2505_07183.dampedBenchSol2`, `Papers.arxiv_2505_07183.dampedBenchCombo`,
  `Papers.arxiv_2505_07183.dampedBenchBaseSol`, `Papers.arxiv_2505_07183.dampedBenchCombo_ode`,
  `Papers.arxiv_2505_07183.existsUnique_dampedBenchCombo_of_ode_on_Icc`,
  `Papers.arxiv_2505_07183.exists_unique_dampedBench_neumann`,
  `Papers.arxiv_2505_07183.not_isLinearSecondOrderBVPSol_dampedBench_neumann_paper_coeff`,
  `Papers.arxiv_2505_07183.dampedBench_dirichlet_iff`,
  `Papers.arxiv_2505_07183.infinite_dampedBench_dirichlet_solutions`,
  `Papers.arxiv_2505_07183.not_exists_dampedBench_dirichlet_of_paper_ratio`,
  `Papers.arxiv_2505_07183.exists_unique_dampedBench_mix1`,
  `Papers.arxiv_2505_07183.dampedBench_mix2_iff`,
  `Papers.arxiv_2505_07183.infinite_dampedBench_mix2_solutions`,
  `Papers.arxiv_2505_07183.not_exists_dampedBench_mix2_of_paper_ratio`,
  `Papers.arxiv_2505_07183.dampedBenchBaseAlpha`, `Papers.arxiv_2505_07183.dampedBenchBaseBeta`,
  `Papers.arxiv_2505_07183.isLinearSecondOrderBVPSol_dampedBenchBaseSol`,
  `Papers.arxiv_2505_07183.dampedBenchBaseBeta_div_alpha_dirichlet`,
  `Papers.arxiv_2505_07183.dampedBenchBaseBeta_div_alpha_mix2`.
* **Section 5.3 manufactured BVP**:
  `Papers.arxiv_2505_07183.isLinearSecondOrderBVPSol_manufactured`,
  `Papers.arxiv_2505_07183.isLinearSecondOrderBVPSol_manufactured_of_contDiff`,
  `Papers.arxiv_2505_07183.nonhomogTestFun`,
  `Papers.arxiv_2505_07183.isLinearSecondOrderBVPSol_nonhomogTestFun`,
  `Papers.arxiv_2505_07183.not_isLinearSecondOrderBVPSol_manufactured_paper_rhs`.

## Source correspondence

* `arXiv:2505.07183v1`, §1 (`\label{eq:nonlinear_ode_order2}` to
  `\label{eq:nonlinear_ode_order2:neum}`) and §4: nonlinear and
  linear second-order mixed BVPs.
* `arXiv:2505.07183v1`, §3 (`\label{eq:nonlinear_ode_order2_F}` to
  `\label{eq:nonlinear_ode_order2:neum_F}`): cut-off ODE `v'' = f_h(x, v, v')` on `[0, b]`,
  `[s, e]` restriction, and endpoint vanishing.
* `arXiv:2505.07183v1`, §5 Table 1, §5.1 (`\label{subsec:uniquness}`,
  `\label{eq:example_uniquness}` to `\label{eq:uniquness_cond2_b}`), and §5.3: four rank-`2`
  boundary operators, homogeneous benchmark dichotomies on `[1, 3]`, and manufactured BVP.

## Formalization Notes

Four minor algebraic and sign discrepancies in Section 5 of `arXiv:2505.07183v1` are noted below,
with repaired statements and counterexamples formalized in this module:

1. **§5.1 `Neumann` coefficient (line 358)**: Since `y'(1) = (π / 2) c₂` (line 354; note also
   `y_1'(e)` there for `y'(e)`), `y'(1) = β` gives `c₂ = (2 / π) β` rather than `(π / 2) β`.
2. **§5.1 `Dirichlet` ratio (line 359, Table 3)**: Since `y(1) = c₁` and `y(3) = -e^{-2π} c₁`,
   solvability requires `β = -e^{-2π} α` (`β / α = -e^{-2π}` for `α ≠ 0`), not `β / α = -e^{2π}`.
3. **§5.1 `Mix_2` ratio (line 361)**: Since `y(3) + y'(3) = -e^{-2π} (y(1) + y'(1))`, solvability
   likewise requires `β = -e^{-2π} α` rather than `β / α = -e^{2π}`.
4. **§5.3 manufactured forcing (line 508)**: For general `p, q`, `f` solves
   `y'' = p y' + q y + r` when `r = f'' - p f' - q f` rather than `f'' - f' - f` (`p = q = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2505_07183

open scoped ContDiff Matrix Topology

/-! ### 1. Continuous Second-Order BVPs and Cut-Off Restriction -/

/-- Two-point boundary trace vector `(y(s), y'(s), y(e), y'(e))` on `[s, e]` using `derivWithin`. -/
noncomputable def boundaryTraceVec (s e : ℝ) (y : ℝ → ℝ) : Fin 4 → ℝ :=
  ![y s, derivWithin y (Set.Icc s e) s, y e, derivWithin y (Set.Icc s e) e]

theorem boundaryTraceVec_def (s e : ℝ) (y : ℝ → ℝ) : boundaryTraceVec s e y =
    ![y s, derivWithin y (Set.Icc s e) s, y e, derivWithin y (Set.Icc s e) e] := rfl
@[simp, grind =] theorem boundaryTraceVec_zero (s e : ℝ) (y : ℝ → ℝ) :
    boundaryTraceVec s e y 0 = y s := rfl
@[simp, grind =] theorem boundaryTraceVec_one (s e : ℝ) (y : ℝ → ℝ) :
    boundaryTraceVec s e y 1 = derivWithin y (Set.Icc s e) s := rfl
@[simp, grind =] theorem boundaryTraceVec_two (s e : ℝ) (y : ℝ → ℝ) :
    boundaryTraceVec s e y 2 = y e := rfl
@[simp, grind =] theorem boundaryTraceVec_three (s e : ℝ) (y : ℝ → ℝ) :
    boundaryTraceVec s e y 3 = derivWithin y (Set.Icc s e) e := rfl

/-- `boundaryTraceVec` depends only on the restriction of `y` to `Set.Icc s e` when `s ≤ e`. -/
theorem boundaryTraceVec_congr_of_eqOn {s e : ℝ} {y₁ y₂ : ℝ → ℝ} (hse : s ≤ e)
    (h : Set.EqOn y₁ y₂ (Set.Icc s e)) : boundaryTraceVec s e y₁ = boundaryTraceVec s e y₂ := by
  have hs : s ∈ Set.Icc s e := Set.left_mem_Icc.mpr hse
  have he : e ∈ Set.Icc s e := Set.right_mem_Icc.mpr hse
  ext i; fin_cases i
  · exact h hs
  · exact derivWithin_congr h (h hs)
  · exact h he
  · exact derivWithin_congr h (h he)

/-- For a globally `C¹` function `y` on `s < e`, `boundaryTraceVec` evaluates `deriv y` at `s` and
`e`. -/
theorem boundaryTraceVec_of_contDiff {s e : ℝ} {y : ℝ → ℝ} (hse : s < e) (hy : ContDiff ℝ 1 y) :
    boundaryTraceVec s e y = ![y s, deriv y s, y e, deriv y e] := by
  have hdiff : Differentiable ℝ y := hy.differentiable one_ne_zero
  have hud : UniqueDiffOn ℝ (Set.Icc s e) := uniqueDiffOn_Icc hse
  ext i; fin_cases i
  · rfl
  · exact hdiff.differentiableAt.derivWithin (hud s (Set.left_mem_Icc.mpr hse.le))
  · rfl
  · exact hdiff.differentiableAt.derivWithin (hud e (Set.right_mem_Icc.mpr hse.le))

/-- Classical `C²` solution predicate on `[s, e]` for `y''(x) = f(x, y(x), y'(x))` with linear
two-point boundary condition `D *ᵥ boundaryTraceVec s e y = ![α, β]`. -/
def IsSecondOrderBVPSol (s e : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Set.Icc s e) ∧
    (∀ x ∈ Set.Icc s e,
      iteratedDerivWithin 2 y (Set.Icc s e) x = f x (y x) (derivWithin y (Set.Icc s e) x)) ∧
    D *ᵥ boundaryTraceVec s e y = ![α, β]

theorem isSecondOrderBVPSol_def (s e : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (y : ℝ → ℝ) : IsSecondOrderBVPSol s e f D α β y = (ContDiffOn ℝ 2 y (Set.Icc s e) ∧
      (∀ x ∈ Set.Icc s e,
        iteratedDerivWithin 2 y (Set.Icc s e) x = f x (y x) (derivWithin y (Set.Icc s e) x)) ∧
      D *ᵥ boundaryTraceVec s e y = ![α, β]) := rfl

@[simp, grind =] theorem isSecondOrderBVPSol_iff {s e : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {y : ℝ → ℝ} :
    IsSecondOrderBVPSol s e f D α β y ↔ ContDiffOn ℝ 2 y (Set.Icc s e) ∧
      (∀ x ∈ Set.Icc s e,
        iteratedDerivWithin 2 y (Set.Icc s e) x = f x (y x) (derivWithin y (Set.Icc s e) x)) ∧
      D *ᵥ boundaryTraceVec s e y = ![α, β] := Iff.rfl

/-- `IsSecondOrderBVPSol` depends only on the values of `y` on `Set.Icc s e` when `s ≤ e`. -/
theorem IsSecondOrderBVPSol.congr_of_eqOn {s e : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {y₁ y₂ : ℝ → ℝ} (hse : s ≤ e)
    (h : Set.EqOn y₁ y₂ (Set.Icc s e)) (hy₁ : IsSecondOrderBVPSol s e f D α β y₁) :
    IsSecondOrderBVPSol s e f D α β y₂ := by
  rcases hy₁ with ⟨hcd, hode, hbc⟩
  refine ⟨hcd.congr h.symm, fun x hx ↦ ?_, ?_⟩
  · rw [← iteratedDerivWithin_congr h hx, ← h hx, ← derivWithin_congr h (h hx)]; exact hode x hx
  · rwa [← boundaryTraceVec_congr_of_eqOn hse h]

/-- Constructs `IsSecondOrderBVPSol` on `[s, e]` (`s < e`) from a globally `C²` function `y`. -/
theorem isSecondOrderBVPSol_of_contDiff {s e : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {y : ℝ → ℝ} (hse : s < e) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x ∈ Set.Icc s e, deriv (deriv y) x = f x (y x) (deriv y x))
    (hbc : D *ᵥ ![y s, deriv y s, y e, deriv y e] = ![α, β]) :
    IsSecondOrderBVPSol s e f D α β y := by
  have hud : UniqueDiffOn ℝ (Set.Icc s e) := uniqueDiffOn_Icc hse
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have hdiff : Differentiable ℝ y := hy1.differentiable one_ne_zero
  refine ⟨hy.contDiffOn, fun x hx ↦ ?_, ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud hy.contDiffAt hx,
      show iteratedDeriv 2 y = deriv (deriv y) by rw [iteratedDeriv_succ, iteratedDeriv_one],
      hdiff.differentiableAt.derivWithin (hud x hx)]
    exact hode x hx
  · rwa [boundaryTraceVec_of_contDiff hse hy1]

/-- Classical `C²` solution predicate on `[s, e]` for `y''(x) = p(x) y'(x) + q(x) y(x) + r(x)`
with linear boundary condition `D *ᵥ boundaryTraceVec s e y = ![α, β]`. -/
def IsLinearSecondOrderBVPSol (s e : ℝ) (p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Set.Icc s e) ∧
    (∀ x ∈ Set.Icc s e,
      iteratedDerivWithin 2 y (Set.Icc s e) x =
        p x * derivWithin y (Set.Icc s e) x + q x * y x + r x) ∧
    D *ᵥ boundaryTraceVec s e y = ![α, β]

theorem isLinearSecondOrderBVPSol_def (s e : ℝ) (p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (y : ℝ → ℝ) : IsLinearSecondOrderBVPSol s e p q r D α β y =
      (ContDiffOn ℝ 2 y (Set.Icc s e) ∧ (∀ x ∈ Set.Icc s e,
        iteratedDerivWithin 2 y (Set.Icc s e) x =
          p x * derivWithin y (Set.Icc s e) x + q x * y x + r x) ∧
      D *ᵥ boundaryTraceVec s e y = ![α, β]) := rfl

@[simp, grind =] theorem isLinearSecondOrderBVPSol_iff {s e : ℝ} {p q r : ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {y : ℝ → ℝ} :
    IsLinearSecondOrderBVPSol s e p q r D α β y ↔ ContDiffOn ℝ 2 y (Set.Icc s e) ∧
      (∀ x ∈ Set.Icc s e,
        iteratedDerivWithin 2 y (Set.Icc s e) x =
          p x * derivWithin y (Set.Icc s e) x + q x * y x + r x) ∧
      D *ᵥ boundaryTraceVec s e y = ![α, β] := Iff.rfl

/-- Equivalence between `IsLinearSecondOrderBVPSol` and `IsSecondOrderBVPSol` for
`f(x, v, u) = p(x) u + q(x) v + r(x)`. -/
theorem isLinearSecondOrderBVPSol_iff_isSecondOrderBVPSol (s e : ℝ) (p q r : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (y : ℝ → ℝ) :
    IsLinearSecondOrderBVPSol s e p q r D α β y ↔
      IsSecondOrderBVPSol s e (fun x v u ↦ p x * u + q x * v + r x) D α β y := by simp

/-- `IsLinearSecondOrderBVPSol` depends only on the values of `y` on `Set.Icc s e` when `s ≤ e`. -/
theorem IsLinearSecondOrderBVPSol.congr_of_eqOn {s e : ℝ} {p q r : ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {y₁ y₂ : ℝ → ℝ} (hse : s ≤ e)
    (h : Set.EqOn y₁ y₂ (Set.Icc s e)) (hy₁ : IsLinearSecondOrderBVPSol s e p q r D α β y₁) :
    IsLinearSecondOrderBVPSol s e p q r D α β y₂ := by
  rw [isLinearSecondOrderBVPSol_iff_isSecondOrderBVPSol] at hy₁ ⊢
  exact hy₁.congr_of_eqOn hse h

/-- Constructs `IsLinearSecondOrderBVPSol` on `[s, e]` (`s < e`) from a globally `C²` function. -/
theorem isLinearSecondOrderBVPSol_of_contDiff {s e : ℝ} {p q r : ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {y : ℝ → ℝ} (hse : s < e) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x ∈ Set.Icc s e, deriv (deriv y) x = p x * deriv y x + q x * y x + r x)
    (hbc : D *ᵥ ![y s, deriv y s, y e, deriv y e] = ![α, β]) :
    IsLinearSecondOrderBVPSol s e p q r D α β y := by
  rw [isLinearSecondOrderBVPSol_iff_isSecondOrderBVPSol]
  exact isSecondOrderBVPSol_of_contDiff hse hy hode hbc

/-- Cut-off modified ODE right-hand side `f_h(x, v, u) = f(x, v, u) h(x)`. -/
def cutoffRHS (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x v u : ℝ) : ℝ := f x v u * h x

theorem cutoffRHS_def (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x v u : ℝ) :
    cutoffRHS h f x v u = f x v u * h x := rfl
@[simp, grind =] theorem cutoffRHS_apply (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x v u : ℝ) :
    cutoffRHS h f x v u = f x v u * h x := rfl

/-- For `0 ≤ s < e ≤ b` and `v` `C¹` on `[0, b]`, `derivWithin v (Set.Icc 0 b)` agrees with
`derivWithin v (Set.Icc s e)` on `[s, e]`. -/
theorem derivWithin_cutoff_Icc_eq {s e b : ℝ} {v : ℝ → ℝ} (hs0 : 0 ≤ s) (hse : s < e)
    (heb : e ≤ b) (hv : ContDiffOn ℝ 1 v (Set.Icc 0 b)) :
    ∀ x ∈ Set.Icc s e, derivWithin v (Set.Icc 0 b) x = derivWithin v (Set.Icc s e) x := by
  intro x hx
  have hsub : Set.Icc s e ⊆ Set.Icc 0 b := Set.Icc_subset_Icc hs0 heb
  have hdw := ((hv.differentiableOn one_ne_zero) x (hsub hx)).hasDerivWithinAt.mono hsub
  exact (hdw.derivWithin (uniqueDiffOn_Icc hse x hx)).symm

/-- For `0 ≤ s < e ≤ b` and `v` `C²` on `[0, b]`, `iteratedDerivWithin 2 v (Set.Icc 0 b)` agrees
with `iteratedDerivWithin 2 v (Set.Icc s e)` on `[s, e]`. -/
theorem iteratedDerivWithin_two_cutoff_Icc_eq {s e b : ℝ} {v : ℝ → ℝ} (hs0 : 0 ≤ s)
    (hse : s < e) (heb : e ≤ b) (hv : ContDiffOn ℝ 2 v (Set.Icc 0 b)) :
    ∀ x ∈ Set.Icc s e,
      iteratedDerivWithin 2 v (Set.Icc 0 b) x = iteratedDerivWithin 2 v (Set.Icc s e) x := by
  intro x hx
  have h0b : 0 < b := lt_of_le_of_lt hs0 (lt_of_lt_of_le hse heb)
  have hsub : Set.Icc s e ⊆ Set.Icc 0 b := Set.Icc_subset_Icc hs0 heb
  have heq1 : Set.EqOn (derivWithin v (Set.Icc 0 b)) (derivWithin v (Set.Icc s e))
      (Set.Icc s e) := derivWithin_cutoff_Icc_eq hs0 hse heb (hv.of_le (by norm_num))
  have hdv_diff : DifferentiableOn ℝ (derivWithin v (Set.Icc 0 b)) (Set.Icc 0 b) :=
    (hv.derivWithin (uniqueDiffOn_Icc h0b) (by norm_num)).differentiableOn one_ne_zero
  have hdw := ((hdv_diff x (hsub hx)).hasDerivWithinAt.mono hsub).congr heq1.symm (heq1 hx).symm
  have h2 : ∀ t : Set ℝ, iteratedDerivWithin 2 v t = derivWithin (derivWithin v t) t := fun t ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rw [h2, h2]
  exact (hdw.derivWithin (uniqueDiffOn_Icc hse x hx)).symm

/-- Restricting a `C²` solution `v` of the cut-off ODE `v''(x) = f_h(x, v(x), v'(x))` on `[0, b]`
with `h = 1` on `[s, e]` (`0 ≤ s < e ≤ b`) yields a solution of the BVP on `[s, e]`. -/
theorem isSecondOrderBVPSol_of_cutoff_sol {s e b : ℝ} {h : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {v : ℝ → ℝ}
    (hs0 : 0 ≤ s) (hse : s < e) (heb : e ≤ b) (hh : ∀ x ∈ Set.Icc s e, h x = 1)
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 b))
    (hode : ∀ x ∈ Set.Icc 0 b, iteratedDerivWithin 2 v (Set.Icc 0 b) x =
      cutoffRHS h f x (v x) (derivWithin v (Set.Icc 0 b) x))
    (hbc : D *ᵥ ![v s, derivWithin v (Set.Icc 0 b) s, v e, derivWithin v (Set.Icc 0 b) e] =
      ![α, β]) : IsSecondOrderBVPSol s e f D α β v := by
  have hsub : Set.Icc s e ⊆ Set.Icc 0 b := Set.Icc_subset_Icc hs0 heb
  have hd1 := derivWithin_cutoff_Icc_eq hs0 hse heb (hv.of_le (by norm_num))
  have hd2 := iteratedDerivWithin_two_cutoff_Icc_eq hs0 hse heb hv
  refine ⟨hv.mono hsub, fun x hx ↦ ?_, ?_⟩
  · rw [← hd2 x hx, hode x (hsub hx), cutoffRHS_apply, hh x hx, mul_one, hd1 x hx]
  · have htr : boundaryTraceVec s e v =
        ![v s, derivWithin v (Set.Icc 0 b) s, v e, derivWithin v (Set.Icc 0 b) e] := by
      ext i; fin_cases i
      · rfl
      · exact (hd1 s (Set.left_mem_Icc.mpr hse.le)).symm
      · rfl
      · exact (hd1 e (Set.right_mem_Icc.mpr hse.le)).symm
    rwa [htr]

/-- When `h` vanishes in neighborhoods of `0` and `b`, every iterated derivative of
`x ↦ cutoffRHS h f x (v x) (deriv v x)` vanishes at `0` and at `b`. -/
theorem iteratedDeriv_cutoffRHS_eq_zero_endpoints {b : ℝ} {h : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hh0 : h =ᶠ[𝓝 0] 0) (hhb : h =ᶠ[𝓝 b] 0) (v : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (fun x ↦ cutoffRHS h f x (v x) (deriv v x)) 0 = 0 ∧
      iteratedDeriv k (fun x ↦ cutoffRHS h f x (v x) (deriv v x)) b = 0 := by
  have hzero : ∀ a : ℝ, h =ᶠ[𝓝 a] 0 →
      iteratedDeriv k (fun x ↦ cutoffRHS h f x (v x) (deriv v x)) a = 0 := fun a ha ↦ by
    have hev : (fun x ↦ cutoffRHS h f x (v x) (deriv v x)) =ᶠ[𝓝 a] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [ha] with x hx; simp [hx]
    rw [(hev.iteratedDeriv k).self_of_nhds, iteratedDeriv_fun_const_zero]
  exact ⟨hzero 0 hh0, hzero b hhb⟩

/-! ### 2. Table 1 Boundary Condition Matrices and Rank Verification -/

/-- Left-endpoint Cauchy boundary matrix (`Neumann` in Table 1), prescribing `y(s)` and `y'(s)`. -/
def neumannBoundaryMatrix : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
theorem neumannBoundaryMatrix_def :
    neumannBoundaryMatrix = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]] := rfl
@[simp, grind =] theorem neumannBoundaryMatrix_apply (i : Fin 2) (j : Fin 4) :
    neumannBoundaryMatrix i j = ![![(1 : ℝ), 0, 0, 0], ![0, 1, 0, 0]] i j := rfl

/-- Two-point Dirichlet boundary matrix from Table 1, prescribing `y(s)` and `y(e)`. -/
def dirichletBoundaryMatrix : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]
theorem dirichletBoundaryMatrix_def :
    dirichletBoundaryMatrix = Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]] := rfl
@[simp, grind =] theorem dirichletBoundaryMatrix_apply (i : Fin 2) (j : Fin 4) :
    dirichletBoundaryMatrix i j = ![![(1 : ℝ), 0, 0, 0], ![0, 0, 1, 0]] i j := rfl

/-- Mixed Dirichlet-Neumann boundary matrix (`Mix_1` in Table 1), prescribing `y(s)` and `y'(e)`. -/
def mix1BoundaryMatrix : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1]]
theorem mix1BoundaryMatrix_def :
    mix1BoundaryMatrix = Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 1]] := rfl
@[simp, grind =] theorem mix1BoundaryMatrix_apply (i : Fin 2) (j : Fin 4) :
    mix1BoundaryMatrix i j = ![![(1 : ℝ), 0, 0, 0], ![0, 0, 0, 1]] i j := rfl

/-- Robin-type mixed boundary matrix (`Mix_2` in Table 1), prescribing `y(s) + y'(s)` and
`y(e) + y'(e)`. -/
def mix2BoundaryMatrix : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]
theorem mix2BoundaryMatrix_def :
    mix2BoundaryMatrix = Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]] := rfl
@[simp, grind =] theorem mix2BoundaryMatrix_apply (i : Fin 2) (j : Fin 4) :
    mix2BoundaryMatrix i j = ![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1]] i j := rfl

@[simp, grind =] theorem neumannBoundaryMatrix_mulVec (w : Fin 4 → ℝ) :
    neumannBoundaryMatrix *ᵥ w = ![w 0, w 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
@[simp, grind =] theorem dirichletBoundaryMatrix_mulVec (w : Fin 4 → ℝ) :
    dirichletBoundaryMatrix *ᵥ w = ![w 0, w 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
@[simp, grind =] theorem mix1BoundaryMatrix_mulVec (w : Fin 4 → ℝ) :
    mix1BoundaryMatrix *ᵥ w = ![w 0, w 3] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
@[simp, grind =] theorem mix2BoundaryMatrix_mulVec (w : Fin 4 → ℝ) :
    mix2BoundaryMatrix *ᵥ w = ![w 0 + w 1, w 2 + w 3] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma rank_eq_two_of_mulVec_surjective {M : Matrix (Fin 2) (Fin 4) ℝ}
    (hsurj : Function.Surjective M.mulVec) : M.rank = 2 :=
  (M.mulVec_surjective_iff_rank_eq_card.mp hsurj).trans (Fintype.card_fin 2)

/-- `neumannBoundaryMatrix` has full row rank `2`. -/
theorem rank_neumannBoundaryMatrix : neumannBoundaryMatrix.rank = 2 :=
  rank_eq_two_of_mulVec_surjective fun v ↦ ⟨![v 0, v 1, 0, 0], by ext i; fin_cases i <;> simp⟩

/-- `dirichletBoundaryMatrix` has full row rank `2`. -/
theorem rank_dirichletBoundaryMatrix : dirichletBoundaryMatrix.rank = 2 :=
  rank_eq_two_of_mulVec_surjective fun v ↦ ⟨![v 0, 0, v 1, 0], by ext i; fin_cases i <;> simp⟩

/-- `mix1BoundaryMatrix` has full row rank `2`. -/
theorem rank_mix1BoundaryMatrix : mix1BoundaryMatrix.rank = 2 :=
  rank_eq_two_of_mulVec_surjective fun v ↦ ⟨![v 0, 0, 0, v 1], by ext i; fin_cases i <;> simp⟩

/-- `mix2BoundaryMatrix` has full row rank `2`. -/
theorem rank_mix2BoundaryMatrix : mix2BoundaryMatrix.rank = 2 :=
  rank_eq_two_of_mulVec_surjective fun v ↦ ⟨![v 0, 0, v 1, 0], by ext i; fin_cases i <;> simp⟩

/-! ### 3. Section 5.1 Homogeneous Damped Oscillator Benchmark and Dichotomies -/

/-- First fundamental solution `y₁(x) = e^{-(x - 1)π} (cos(π(x - 1)/2) + 2 sin(π(x - 1)/2))`. -/
noncomputable def dampedBenchSol1 (x : ℝ) : ℝ :=
  Real.exp (-(x - 1) * Real.pi) *
    (Real.cos (Real.pi * (x - 1) / 2) + 2 * Real.sin (Real.pi * (x - 1) / 2))
theorem dampedBenchSol1_def (x : ℝ) : dampedBenchSol1 x = Real.exp (-(x - 1) * Real.pi) *
    (Real.cos (Real.pi * (x - 1) / 2) + 2 * Real.sin (Real.pi * (x - 1) / 2)) := rfl

/-- Second fundamental solution `y₂(x) = e^{-(x - 1)π} sin(π(x - 1)/2)`. -/
noncomputable def dampedBenchSol2 (x : ℝ) : ℝ :=
  Real.exp (-(x - 1) * Real.pi) * Real.sin (Real.pi * (x - 1) / 2)
theorem dampedBenchSol2_def (x : ℝ) :
    dampedBenchSol2 x = Real.exp (-(x - 1) * Real.pi) * Real.sin (Real.pi * (x - 1) / 2) := rfl

/-- Linear combination `y(x) = c₁ y₁(x) + c₂ y₂(x)` spanning solutions of
`y'' + 2π y' + (5/4) π² y = 0`. -/
noncomputable def dampedBenchCombo (c₁ c₂ x : ℝ) : ℝ :=
  c₁ * dampedBenchSol1 x + c₂ * dampedBenchSol2 x
theorem dampedBenchCombo_def (c₁ c₂ x : ℝ) :
    dampedBenchCombo c₁ c₂ x = c₁ * dampedBenchSol1 x + c₂ * dampedBenchSol2 x := rfl

/-- Base benchmark solution `y_b(x) = y₁(x) + y₂(x)` on `[1, 3]`. -/
noncomputable def dampedBenchBaseSol (x : ℝ) : ℝ := dampedBenchSol1 x + dampedBenchSol2 x
theorem dampedBenchBaseSol_def (x : ℝ) :
    dampedBenchBaseSol x = dampedBenchSol1 x + dampedBenchSol2 x := rfl

/-- `dampedBenchBaseSol` is the `c₁ = 1, c₂ = 1` specialization of `dampedBenchCombo`. -/
theorem dampedBenchBaseSol_eq_combo : dampedBenchBaseSol = dampedBenchCombo 1 1 := by
  ext x; simp [dampedBenchBaseSol, dampedBenchCombo]

/-- `dampedBenchSol1` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_dampedBenchSol1 : ContDiff ℝ ∞ dampedBenchSol1 := by
  unfold dampedBenchSol1; fun_prop

/-- `dampedBenchSol2` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_dampedBenchSol2 : ContDiff ℝ ∞ dampedBenchSol2 := by
  unfold dampedBenchSol2; fun_prop

/-- Every linear combination `dampedBenchCombo c₁ c₂` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_dampedBenchCombo (c₁ c₂ : ℝ) : ContDiff ℝ ∞ (dampedBenchCombo c₁ c₂) :=
  (contDiff_const.mul contDiff_dampedBenchSol1).add (contDiff_const.mul contDiff_dampedBenchSol2)

/-- `dampedBenchBaseSol` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_dampedBenchBaseSol : ContDiff ℝ ∞ dampedBenchBaseSol := by
  rw [dampedBenchBaseSol_eq_combo]; exact contDiff_dampedBenchCombo 1 1

private lemma hasDerivAt_dampedExp (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-(t - 1) * Real.pi))
      (-Real.pi * Real.exp (-(x - 1) * Real.pi)) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).sub_const (1 : ℝ)).neg.mul_const Real.pi).exp

private lemma hasDerivAt_dampedAngle (x : ℝ) :
    HasDerivAt (fun t ↦ Real.pi * (t - 1) / 2) (Real.pi / 2) x := by
  simpa [mul_div_assoc] using
    (((hasDerivAt_id' x).sub_const (1 : ℝ)).const_mul Real.pi).div_const (2 : ℝ)

private lemma hasDerivAt_dampedBenchSol1 (x : ℝ) :
    HasDerivAt dampedBenchSol1 (-(5 * Real.pi / 2) * dampedBenchSol2 x) x := by
  have hang := hasDerivAt_dampedAngle x
  have hcos : HasDerivAt (fun t ↦ Real.cos (Real.pi * (t - 1) / 2))
      (-(Real.pi / 2) * Real.sin (Real.pi * (x - 1) / 2)) x := by simpa [mul_comm] using hang.cos
  have hsin : HasDerivAt (fun t ↦ 2 * Real.sin (Real.pi * (t - 1) / 2))
      (2 * ((Real.pi / 2) * Real.cos (Real.pi * (x - 1) / 2))) x :=
    (by simpa [mul_comm] using hang.sin : HasDerivAt _ _ x).const_mul 2
  have htrig : HasDerivAt
      (fun t ↦ Real.cos (Real.pi * (t - 1) / 2) + 2 * Real.sin (Real.pi * (t - 1) / 2))
      (-(Real.pi / 2) * Real.sin (Real.pi * (x - 1) / 2) +
        2 * ((Real.pi / 2) * Real.cos (Real.pi * (x - 1) / 2))) x := hcos.add hsin
  refine ((hasDerivAt_dampedExp x).mul htrig).congr_deriv ?_
  rw [dampedBenchSol2_def]; ring

private lemma hasDerivAt_dampedBenchSol2 (x : ℝ) :
    HasDerivAt dampedBenchSol2
      ((Real.pi / 2) * dampedBenchSol1 x - 2 * Real.pi * dampedBenchSol2 x) x := by
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.pi * (t - 1) / 2))
      ((Real.pi / 2) * Real.cos (Real.pi * (x - 1) / 2)) x := by
    simpa [mul_comm] using (hasDerivAt_dampedAngle x).sin
  refine ((hasDerivAt_dampedExp x).mul hsin).congr_deriv ?_
  rw [dampedBenchSol1_def, dampedBenchSol2_def]; ring

private lemma hasDerivAt_dampedBenchCombo (c₁ c₂ x : ℝ) :
    HasDerivAt (dampedBenchCombo c₁ c₂) ((Real.pi / 2) * c₂ * dampedBenchSol1 x -
      ((5 * Real.pi / 2) * c₁ + 2 * Real.pi * c₂) * dampedBenchSol2 x) x :=
  (((hasDerivAt_dampedBenchSol1 x).const_mul c₁).add
    ((hasDerivAt_dampedBenchSol2 x).const_mul c₂)).congr_deriv (by ring)

/-- Exact first-derivative identity for `dampedBenchCombo c₁ c₂`. -/
theorem deriv_dampedBenchCombo (c₁ c₂ x : ℝ) :
    deriv (dampedBenchCombo c₁ c₂) x = (Real.pi / 2) * c₂ * dampedBenchSol1 x -
      ((5 * Real.pi / 2) * c₁ + 2 * Real.pi * c₂) * dampedBenchSol2 x :=
  (hasDerivAt_dampedBenchCombo c₁ c₂ x).deriv

/-- Every linear combination `dampedBenchCombo c₁ c₂` satisfies the homogeneous ODE
`y''(x) + 2π y'(x) + (5/4) π² y(x) = 0` on all of `ℝ`. -/
theorem dampedBenchCombo_ode (c₁ c₂ x : ℝ) :
    deriv (deriv (dampedBenchCombo c₁ c₂)) x +
      2 * Real.pi * deriv (dampedBenchCombo c₁ c₂) x +
      (5 / 4) * Real.pi ^ 2 * dampedBenchCombo c₁ c₂ x = 0 := by
  have h2 : HasDerivAt (deriv (dampedBenchCombo c₁ c₂))
      ((Real.pi / 2) * c₂ * (-(5 * Real.pi / 2) * dampedBenchSol2 x) -
        ((5 * Real.pi / 2) * c₁ + 2 * Real.pi * c₂) *
          ((Real.pi / 2) * dampedBenchSol1 x - 2 * Real.pi * dampedBenchSol2 x)) x := by
    rw [funext (deriv_dampedBenchCombo c₁ c₂)]
    exact ((hasDerivAt_dampedBenchSol1 x).const_mul ((Real.pi / 2) * c₂)).sub
      ((hasDerivAt_dampedBenchSol2 x).const_mul ((5 * Real.pi / 2) * c₁ + 2 * Real.pi * c₂))
  rw [h2.deriv, deriv_dampedBenchCombo, dampedBenchCombo_def]; ring

private lemma dampedBenchSol1_one : dampedBenchSol1 1 = 1 := by simp [dampedBenchSol1]
private lemma dampedBenchSol2_one : dampedBenchSol2 1 = 0 := by simp [dampedBenchSol2]
private lemma dampedBenchSol1_three : dampedBenchSol1 3 = -Real.exp (-2 * Real.pi) := by
  rw [dampedBenchSol1_def, show Real.pi * (3 - 1) / 2 = Real.pi by ring,
    show -(3 - 1 : ℝ) * Real.pi = -2 * Real.pi by ring, Real.cos_pi, Real.sin_pi]; ring
private lemma dampedBenchSol2_three : dampedBenchSol2 3 = 0 := by
  rw [dampedBenchSol2_def, show Real.pi * (3 - 1) / 2 = Real.pi by ring, Real.sin_pi, mul_zero]

/-- Left-endpoint value `y(1) = c₁` of `dampedBenchCombo c₁ c₂`. -/
@[simp, grind =] theorem dampedBenchCombo_one (c₁ c₂ : ℝ) : dampedBenchCombo c₁ c₂ 1 = c₁ := by
  simp [dampedBenchCombo, dampedBenchSol1_one, dampedBenchSol2_one]
/-- Left-endpoint derivative `y'(1) = (π / 2) c₂` of `dampedBenchCombo c₁ c₂`. -/
@[simp, grind =] theorem deriv_dampedBenchCombo_one (c₁ c₂ : ℝ) :
    deriv (dampedBenchCombo c₁ c₂) 1 = (Real.pi / 2) * c₂ := by
  rw [deriv_dampedBenchCombo, dampedBenchSol1_one, dampedBenchSol2_one]; ring
/-- Right-endpoint value `y(3) = -e^{-2π} c₁` of `dampedBenchCombo c₁ c₂`. -/
@[simp, grind =] theorem dampedBenchCombo_three (c₁ c₂ : ℝ) :
    dampedBenchCombo c₁ c₂ 3 = -Real.exp (-2 * Real.pi) * c₁ := by
  rw [dampedBenchCombo_def, dampedBenchSol1_three, dampedBenchSol2_three]; ring
/-- Right-endpoint derivative `y'(3) = -(π / 2) e^{-2π} c₂` of `dampedBenchCombo c₁ c₂`. -/
@[simp, grind =] theorem deriv_dampedBenchCombo_three (c₁ c₂ : ℝ) :
    deriv (dampedBenchCombo c₁ c₂) 3 = -(Real.pi / 2) * Real.exp (-2 * Real.pi) * c₂ := by
  rw [deriv_dampedBenchCombo, dampedBenchSol1_three, dampedBenchSol2_three]; ring

/-- Boundary trace vector of `dampedBenchCombo c₁ c₂` on `[1, 3]`. -/
theorem boundaryTraceVec_dampedBenchCombo (c₁ c₂ : ℝ) :
    boundaryTraceVec 1 3 (dampedBenchCombo c₁ c₂) =
      ![c₁, (Real.pi / 2) * c₂, -Real.exp (-2 * Real.pi) * c₁,
        -(Real.pi / 2) * Real.exp (-2 * Real.pi) * c₂] := by
  rw [boundaryTraceVec_of_contDiff (by norm_num : (1 : ℝ) < 3)
    ((contDiff_dampedBenchCombo c₁ c₂).of_le (by norm_num))]; simp

private lemma eq_zero_on_Icc_of_damped_ode {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 1 3))
    (hode : ∀ x ∈ Set.Icc 1 3, iteratedDerivWithin 2 u (Set.Icc 1 3) x =
      -2 * Real.pi * derivWithin u (Set.Icc 1 3) x - (5 / 4) * Real.pi ^ 2 * u x)
    (hu1 : u 1 = 0) (hdu1 : derivWithin u (Set.Icc 1 3) 1 = 0) : ∀ x ∈ Set.Icc 1 3, u x = 0 := by
  have hud : UniqueDiffOn ℝ (Set.Icc (1 : ℝ) 3) := uniqueDiffOn_Icc (by norm_num)
  let u₁ : ℝ → ℝ := derivWithin u (Set.Icc 1 3)
  have hu_diff := (hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero
  have hu₁_cd : ContDiffOn ℝ 1 u₁ (Set.Icc 1 3) := hu.derivWithin hud (by norm_num)
  have hu₁_diff := hu₁_cd.differentiableOn one_ne_zero
  let w : ℝ → ℝ := fun x ↦ Real.exp ((x - 1) * Real.pi) * u x
  let w₁ : ℝ → ℝ := fun x ↦ Real.exp ((x - 1) * Real.pi) * (Real.pi * u x + u₁ x)
  let E : ℝ → ℝ := fun x ↦ w₁ x * w₁ x + (Real.pi ^ 2 / 4) * (w x * w x)
  have hE_cont : ContinuousOn E (Set.Icc 1 3) := by
    have hexp_c : ContinuousOn (fun x ↦ Real.exp ((x - 1) * Real.pi)) (Set.Icc 1 3) :=
      (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn
    have hw_c : ContinuousOn w (Set.Icc 1 3) := hexp_c.mul hu.continuousOn
    have hw₁_c : ContinuousOn w₁ (Set.Icc 1 3) :=
      hexp_c.mul ((continuousOn_const.mul hu.continuousOn).add hu₁_cd.continuousOn)
    exact (hw₁_c.mul hw₁_c).add (continuousOn_const.mul (hw_c.mul hw_c))
  have hE_deriv : ∀ x ∈ Set.Ioo 1 3, HasDerivAt E 0 x := fun x hx ↦ by
    have hxIcc : x ∈ Set.Icc 1 3 := Set.Ioo_subset_Icc_self hx
    have hnhds : Set.Icc 1 3 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdu : HasDerivAt u (u₁ x) x := (hu_diff x hxIcc).hasDerivWithinAt.hasDerivAt hnhds
    have h2 : iteratedDerivWithin 2 u (Set.Icc 1 3) = derivWithin u₁ (Set.Icc 1 3) := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hdu₁ : HasDerivAt u₁ (-2 * Real.pi * u₁ x - (5 / 4) * Real.pi ^ 2 * u x) x := by
      rw [← hode x hxIcc, congr_fun h2 x]
      exact (hu₁_diff x hxIcc).hasDerivWithinAt.hasDerivAt hnhds
    have hexp_pos : HasDerivAt (fun t ↦ Real.exp ((t - 1) * Real.pi))
        (Real.pi * Real.exp ((x - 1) * Real.pi)) x := by
      simpa [mul_comm] using (((hasDerivAt_id' x).sub_const (1 : ℝ)).mul_const Real.pi).exp
    have hw_d : HasDerivAt w (w₁ x) x := (hexp_pos.mul hdu).congr_deriv (by dsimp [w₁]; ring)
    have hw₁_d : HasDerivAt w₁ (-(Real.pi ^ 2 / 4) * w x) x :=
      (hexp_pos.mul ((hdu.const_mul Real.pi).add hdu₁)).congr_deriv (by dsimp [w]; ring)
    exact ((hw₁_d.mul hw₁_d).add
      ((hw_d.mul hw_d).const_mul (Real.pi ^ 2 / 4))).congr_deriv (by ring)
  have hE1 : E 1 = 0 := by dsimp [E, w, w₁, u₁]; rw [hu1, hdu1]; ring
  intro x hx
  have hEx : E x = 0 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · exact hE1
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) hx1
        (hE_cont.mono (Set.Icc_subset_Icc_right hx.2))
        (fun t ht ↦ hE_deriv t ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
      linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hx1.ne')]
  have hw_sq_nonpos : (Real.pi ^ 2 / 4) * (w x * w x) ≤ 0 := by
    dsimp [E] at hEx; linarith [mul_self_nonneg (w₁ x)]
  have hw_zero : w x = 0 := mul_self_eq_zero.mp <| le_antisymm
    (nonpos_of_mul_nonpos_right hw_sq_nonpos (by positivity)) (mul_self_nonneg (w x))
  exact (mul_eq_zero.mp hw_zero).resolve_left (Real.exp_pos _).ne'

/-- Explicit representation of any `C²` solution `y` of `y''(x) = -2π y'(x) - (5/4) π² y(x)` on
`[1, 3]` in terms of its left-endpoint data `y(1)` and `(2 / π) y'(1)`. -/
theorem eqOn_dampedBenchCombo_of_ode_on_Icc {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Set.Icc 1 3))
    (hode : ∀ x ∈ Set.Icc 1 3, iteratedDerivWithin 2 y (Set.Icc 1 3) x =
      -2 * Real.pi * derivWithin y (Set.Icc 1 3) x - (5 / 4) * Real.pi ^ 2 * y x) :
    Set.EqOn y (dampedBenchCombo (y 1) ((2 / Real.pi) * derivWithin y (Set.Icc 1 3) 1))
      (Set.Icc 1 3) := by
  let c₁ : ℝ := y 1
  let c₂ : ℝ := (2 / Real.pi) * derivWithin y (Set.Icc 1 3) 1
  let g : ℝ → ℝ := dampedBenchCombo c₁ c₂
  have hud : UniqueDiffOn ℝ (Set.Icc (1 : ℝ) 3) := uniqueDiffOn_Icc (by norm_num)
  have hg_smooth : ContDiff ℝ 2 g := (contDiff_dampedBenchCombo c₁ c₂).of_le (by norm_num)
  have hg_diff := (hg_smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero
  have hy_diff := (hy.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero
  have h1mem : (1 : ℝ) ∈ Set.Icc 1 3 := Set.left_mem_Icc.mpr (by norm_num)
  have hdg : ∀ x ∈ Set.Icc 1 3, derivWithin g (Set.Icc 1 3) x = deriv g x :=
    fun x hx ↦ hg_diff.differentiableAt.derivWithin (hud x hx)
  have hd2g : ∀ x ∈ Set.Icc 1 3, iteratedDerivWithin 2 g (Set.Icc 1 3) x =
      -2 * Real.pi * derivWithin g (Set.Icc 1 3) x - (5 / 4) * Real.pi ^ 2 * g x := fun x hx ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hud hg_smooth.contDiffAt hx,
      show iteratedDeriv 2 g = deriv (deriv g) by rw [iteratedDeriv_succ, iteratedDeriv_one],
      hdg x hx]
    have h := dampedBenchCombo_ode c₁ c₂ x; dsimp [g]; linarith
  have hdu : ∀ x ∈ Set.Icc 1 3, derivWithin (fun t ↦ y t - g t) (Set.Icc 1 3) x =
      derivWithin y (Set.Icc 1 3) x - derivWithin g (Set.Icc 1 3) x := fun x hx ↦ by
    rw [hdg x hx]
    exact ((hy_diff x hx).hasDerivWithinAt.sub
      hg_diff.differentiableAt.hasDerivAt.hasDerivWithinAt).derivWithin (hud x hx)
  have hu_ode : ∀ x ∈ Set.Icc 1 3, iteratedDerivWithin 2 (fun t ↦ y t - g t) (Set.Icc 1 3) x =
      -2 * Real.pi * derivWithin (fun t ↦ y t - g t) (Set.Icc 1 3) x -
        (5 / 4) * Real.pi ^ 2 * (y x - g x) := fun x hx ↦ by
    change iteratedDerivWithin 2 (y - g) (Set.Icc 1 3) x = _
    rw [iteratedDerivWithin_sub hx hud (hy x hx) (hg_smooth.contDiffOn x hx),
      hode x hx, hd2g x hx, hdu x hx]; ring
  have hdu1 : derivWithin (fun t ↦ y t - g t) (Set.Icc 1 3) 1 = 0 := by
    rw [hdu 1 h1mem, hdg 1 h1mem]; dsimp [g, c₂]; rw [deriv_dampedBenchCombo_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
  exact fun x hx ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_damped_ode (hy.sub hg_smooth.contDiffOn)
    hu_ode (by simp [g, c₁]) hdu1 x hx)

/-- Every `C²` solution `y` of `y''(x) = -2π y'(x) - (5/4) π² y(x)` on `[1, 3]` agrees on `[1, 3]`
with `dampedBenchCombo c.1 c.2` for a unique pair `c : ℝ × ℝ`, namely
`c = (y 1, (2 / π) * derivWithin y (Set.Icc 1 3) 1)`. -/
theorem existsUnique_dampedBenchCombo_of_ode_on_Icc {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 1 3))
    (hode : ∀ x ∈ Set.Icc 1 3, iteratedDerivWithin 2 y (Set.Icc 1 3) x =
      -2 * Real.pi * derivWithin y (Set.Icc 1 3) x - (5 / 4) * Real.pi ^ 2 * y x) :
    ∃! c : ℝ × ℝ, Set.EqOn y (dampedBenchCombo c.1 c.2) (Set.Icc 1 3) := by
  refine ⟨(y 1, (2 / Real.pi) * derivWithin y (Set.Icc 1 3) 1),
    eqOn_dampedBenchCombo_of_ode_on_Icc hy hode, ?_⟩
  rintro ⟨c₁, c₂⟩ hc
  have htr := boundaryTraceVec_congr_of_eqOn (by norm_num : (1 : ℝ) ≤ 3) hc
  rw [boundaryTraceVec_dampedBenchCombo] at htr
  have hc₁ : y 1 = c₁ := by simpa using congr_fun htr 0
  have hderiv1 : derivWithin y (Set.Icc 1 3) 1 = (Real.pi / 2) * c₂ := by
    simpa using congr_fun htr 1
  have hc₂ : c₂ = (2 / Real.pi) * derivWithin y (Set.Icc 1 3) 1 := by
    rw [hderiv1]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  exact Prod.ext hc₁.symm hc₂

/-- Characterization of `IsLinearSecondOrderBVPSol` on `[1, 3]` for `dampedBenchCombo c₁ c₂` and
an arbitrary `2 × 4` boundary matrix `D`. -/
theorem isLinearSecondOrderBVPSol_dampedBenchCombo_iff (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β c₁ c₂ : ℝ) :
    IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) D α β (dampedBenchCombo c₁ c₂) ↔
      D *ᵥ ![c₁, (Real.pi / 2) * c₂, -Real.exp (-2 * Real.pi) * c₁,
        -(Real.pi / 2) * Real.exp (-2 * Real.pi) * c₂] = ![α, β] := by
  refine ⟨fun h ↦ by rw [← boundaryTraceVec_dampedBenchCombo]; exact h.2.2, fun hbc ↦ ?_⟩
  exact isLinearSecondOrderBVPSol_of_contDiff (by norm_num)
    ((contDiff_dampedBenchCombo c₁ c₂).of_le (by norm_num))
    (fun x _ ↦ by linarith [dampedBenchCombo_ode c₁ c₂ x]) (by simpa using hbc)

private lemma exists_combo_of_dampedBench_sol {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ}
    {y : ℝ → ℝ} (hy : IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi)
      (fun _ ↦ -(5 / 4) * Real.pi ^ 2) (fun _ ↦ 0) D α β y) :
    ∃ c₁ c₂ : ℝ, Set.EqOn y (dampedBenchCombo c₁ c₂) (Set.Icc 1 3) ∧
      IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
        (fun _ ↦ 0) D α β (dampedBenchCombo c₁ c₂) := by
  have heq := eqOn_dampedBenchCombo_of_ode_on_Icc hy.1 fun x hx ↦ by linarith [hy.2.1 x hx]
  exact ⟨y 1, (2 / Real.pi) * derivWithin y (Set.Icc 1 3) 1, heq,
    hy.congr_of_eqOn (by norm_num) heq⟩

/-- Repaired Section 5.1 `Neumann` existence and uniqueness theorem on `[1, 3]`. -/
theorem exists_unique_dampedBench_neumann (α β : ℝ) :
    IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) neumannBoundaryMatrix α β (dampedBenchCombo α ((2 / Real.pi) * β)) ∧
      ∀ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
        (fun _ ↦ 0) neumannBoundaryMatrix α β y →
        Set.EqOn y (dampedBenchCombo α ((2 / Real.pi) * β)) (Set.Icc 1 3) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨(isLinearSecondOrderBVPSol_dampedBenchCombo_iff _ _ _ _ _).mpr ?_, fun y hy ↦ ?_⟩
  · rw [neumannBoundaryMatrix_mulVec]; ext i; fin_cases i
    · rfl
    · simp; field_simp [hpi]
  · obtain ⟨c₁, c₂, heq, hbc⟩ := exists_combo_of_dampedBench_sol hy
    rw [isLinearSecondOrderBVPSol_dampedBenchCombo_iff, neumannBoundaryMatrix_mulVec] at hbc
    have hc₁ : c₁ = α := by simpa using congr_fun hbc 0
    have hc₂' : (Real.pi / 2) * c₂ = β := by simpa using congr_fun hbc 1
    have hc₂ : c₂ = (2 / Real.pi) * β := by rw [← hc₂']; field_simp [hpi]
    rwa [hc₁, hc₂] at heq

/-- Counterexample to the literal coefficient `c₂ = (π / 2) β` in Section 5.1 item 1 at
`α = 0, β = 1`. -/
theorem not_isLinearSecondOrderBVPSol_dampedBench_neumann_paper_coeff :
    ¬ IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) neumannBoundaryMatrix 0 1 (dampedBenchCombo 0 (Real.pi / 2)) := by
  rw [isLinearSecondOrderBVPSol_dampedBenchCombo_iff, neumannBoundaryMatrix_mulVec]
  intro h
  have h1 : (Real.pi / 2) * (Real.pi / 2) = (1 : ℝ) := by simpa using congr_fun h 1
  have hpi2 : Real.pi = 2 := by nlinarith [Real.two_le_pi]
  have hsin1 : Real.sin 1 = 1 := by simpa [hpi2] using Real.sin_pi_div_two
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos zero_lt_one
    Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
  rw [hsin1, Real.sin_zero, sub_zero, div_one] at hslope
  have hsinc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2])
  nlinarith [Real.cos_sq_add_sin_sq c]

/-- Characterization of `Dirichlet` BVP solutions within `dampedBenchCombo c₁ c₂` on `[1, 3]`. -/
theorem isLinearSecondOrderBVPSol_dampedBench_dirichlet_combo_iff (α β c₁ c₂ : ℝ) :
    IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) dirichletBoundaryMatrix α β (dampedBenchCombo c₁ c₂) ↔
      c₁ = α ∧ β = -Real.exp (-2 * Real.pi) * α := by
  rw [isLinearSecondOrderBVPSol_dampedBenchCombo_iff, dirichletBoundaryMatrix_mulVec]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : c₁ = α := by simpa using congr_fun h 0
    have h1 : -Real.exp (-2 * Real.pi) * c₁ = β := by simpa using congr_fun h 1
    exact ⟨h0, by rw [← h1, h0]⟩
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl

/-- Repaired Section 5.1 `Dirichlet` solvability dichotomy on `[1, 3]`. -/
theorem dampedBench_dirichlet_iff (α β : ℝ) :
    (∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) dirichletBoundaryMatrix α β y) ↔ β = -Real.exp (-2 * Real.pi) * α := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hβ ↦ ⟨dampedBenchCombo α 0,
    (isLinearSecondOrderBVPSol_dampedBench_dirichlet_combo_iff α β α 0).mpr ⟨rfl, hβ⟩⟩⟩
  obtain ⟨c₁, c₂, _, hc⟩ := exists_combo_of_dampedBench_sol hy
  exact ((isLinearSecondOrderBVPSol_dampedBench_dirichlet_combo_iff α β c₁ c₂).mp hc).2

/-- Ratio form of the repaired `Dirichlet` compatibility condition when `α ≠ 0`. -/
theorem dampedBench_dirichlet_ratio_iff {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    (∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) dirichletBoundaryMatrix α β y) ↔ β / α = -Real.exp (-2 * Real.pi) := by
  rw [dampedBench_dirichlet_iff, div_eq_iff hα]

/-- Different choices of `c₂ : ℝ` yield distinct restrictions of `dampedBenchCombo α c₂` to
`[1, 3]`. -/
theorem injective_restrict_dampedBench_dirichlet (α : ℝ) :
    Function.Injective (fun c₂ : ℝ ↦ (Set.Icc 1 3).domRestrict (dampedBenchCombo α c₂)) := by
  intro c₂ d₂ h
  have hval : dampedBenchCombo α c₂ 2 = dampedBenchCombo α d₂ 2 := congr_fun h ⟨2, by norm_num⟩
  have hy2 : dampedBenchSol2 2 = Real.exp (-Real.pi) := by
    rw [dampedBenchSol2_def, show Real.pi * (2 - 1) / 2 = Real.pi / 2 by ring,
      show -(2 - 1 : ℝ) * Real.pi = -Real.pi by ring, Real.sin_pi_div_two, mul_one]
  rw [dampedBenchCombo_def, dampedBenchCombo_def, hy2] at hval
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (by linarith : (c₂ - d₂) * Real.exp (-Real.pi) = 0)).resolve_right (Real.exp_pos _).ne')

/-- When `β = -e^{-2π} α`, the set of `[1, 3]`-restrictions of solutions to the `Dirichlet` BVP is
infinite. -/
theorem infinite_dampedBench_dirichlet_solutions {α β : ℝ}
    (hβ : β = -Real.exp (-2 * Real.pi) * α) :
    {f : Set.Icc 1 3 → ℝ | ∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi)
      (fun _ ↦ -(5 / 4) * Real.pi ^ 2) (fun _ ↦ 0) dirichletBoundaryMatrix α β y ∧
      (Set.Icc 1 3).domRestrict y = f}.Infinite := by
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (injective_restrict_dampedBench_dirichlet α))
  rintro _ ⟨c₂, rfl⟩
  exact ⟨dampedBenchCombo α c₂,
    (isLinearSecondOrderBVPSol_dampedBench_dirichlet_combo_iff α β α c₂).mpr ⟨rfl, hβ⟩, rfl⟩

private lemma neg_exp_two_pi_ne_neg_exp_neg_two_pi :
    -Real.exp (2 * Real.pi) ≠ -Real.exp (-2 * Real.pi) * 1 := fun h ↦ by
  linarith [Real.exp_injective (by linarith : Real.exp (2 * Real.pi) = Real.exp (-2 * Real.pi)),
    Real.pi_pos]

/-- Counterexample to the literal exponent sign `β / α = -e^{2π}` in Section 5.1 item 2. -/
theorem not_exists_dampedBench_dirichlet_of_paper_ratio :
    (-Real.exp (2 * Real.pi)) / (1 : ℝ) = -Real.exp (2 * Real.pi) ∧
      ¬ ∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi)
        (fun _ ↦ -(5 / 4) * Real.pi ^ 2) (fun _ ↦ 0) dirichletBoundaryMatrix
        1 (-Real.exp (2 * Real.pi)) y :=
  ⟨div_one _, fun h ↦ neg_exp_two_pi_ne_neg_exp_neg_two_pi ((dampedBench_dirichlet_iff _ _).mp h)⟩

/-- Section 5.1 `Mix_1` existence and uniqueness theorem on `[1, 3]`. -/
theorem exists_unique_dampedBench_mix1 (α β : ℝ) :
    IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) mix1BoundaryMatrix α β
      (dampedBenchCombo α (-(2 / Real.pi) * Real.exp (2 * Real.pi) * β)) ∧
      ∀ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
        (fun _ ↦ 0) mix1BoundaryMatrix α β y →
        Set.EqOn y (dampedBenchCombo α (-(2 / Real.pi) * Real.exp (2 * Real.pi) * β))
          (Set.Icc 1 3) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_mul : Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  refine ⟨(isLinearSecondOrderBVPSol_dampedBenchCombo_iff _ _ _ _ _).mpr ?_, fun y hy ↦ ?_⟩
  · rw [mix1BoundaryMatrix_mulVec]; ext i; fin_cases i
    · rfl
    · change -(Real.pi / 2) * Real.exp (-2 * Real.pi) *
          (-(2 / Real.pi) * Real.exp (2 * Real.pi) * β) = β
      calc -(Real.pi / 2) * Real.exp (-2 * Real.pi) *
            (-(2 / Real.pi) * Real.exp (2 * Real.pi) * β)
          = ((Real.pi / 2) * (2 / Real.pi)) *
              (Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi)) * β := by ring
        _ = β := by rw [hexp_mul]; field_simp [hpi]
  · obtain ⟨c₁, c₂, heq, hbc⟩ := exists_combo_of_dampedBench_sol hy
    rw [isLinearSecondOrderBVPSol_dampedBenchCombo_iff, mix1BoundaryMatrix_mulVec] at hbc
    have hc₁ : c₁ = α := by simpa using congr_fun hbc 0
    have hc₂' : -(Real.pi / 2) * Real.exp (-2 * Real.pi) * c₂ = β := by
      simpa using congr_fun hbc 1
    have hc₂ : c₂ = -(2 / Real.pi) * Real.exp (2 * Real.pi) * β := by
      rw [← hc₂']
      calc c₂ = ((2 / Real.pi) * (Real.pi / 2)) *
            (Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi)) * c₂ := by
              rw [mul_comm (Real.exp (2 * Real.pi)), hexp_mul]; field_simp [hpi]
        _ = -(2 / Real.pi) * Real.exp (2 * Real.pi) *
            (-(Real.pi / 2) * Real.exp (-2 * Real.pi) * c₂) := by ring
    rwa [hc₁, hc₂] at heq

/-- Characterization of `Mix_2` BVP solutions within `dampedBenchCombo c₁ c₂` on `[1, 3]`. -/
theorem isLinearSecondOrderBVPSol_dampedBench_mix2_combo_iff (α β c₁ c₂ : ℝ) :
    IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) mix2BoundaryMatrix α β (dampedBenchCombo c₁ c₂) ↔
      c₁ + (Real.pi / 2) * c₂ = α ∧ β = -Real.exp (-2 * Real.pi) * α := by
  rw [isLinearSecondOrderBVPSol_dampedBenchCombo_iff, mix2BoundaryMatrix_mulVec]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : c₁ + (Real.pi / 2) * c₂ = α := by simpa using congr_fun h 0
    have h1 : -Real.exp (-2 * Real.pi) * c₁ + -(Real.pi / 2) * Real.exp (-2 * Real.pi) * c₂ =
        β := by simpa using congr_fun h 1
    exact ⟨h0, by rw [← h0]; linarith⟩
  · rintro ⟨h0, rfl⟩; ext i; fin_cases i
    · simpa using h0
    · change -Real.exp (-2 * Real.pi) * c₁ + -(Real.pi / 2) * Real.exp (-2 * Real.pi) * c₂ =
        -Real.exp (-2 * Real.pi) * α
      rw [← h0]; ring

/-- Repaired Section 5.1 `Mix_2` solvability dichotomy on `[1, 3]`. -/
theorem dampedBench_mix2_iff (α β : ℝ) :
    (∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) mix2BoundaryMatrix α β y) ↔ β = -Real.exp (-2 * Real.pi) * α := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hβ ↦ ⟨dampedBenchCombo α 0,
    (isLinearSecondOrderBVPSol_dampedBench_mix2_combo_iff α β α 0).mpr ⟨by simp, hβ⟩⟩⟩
  obtain ⟨c₁, c₂, _, hc⟩ := exists_combo_of_dampedBench_sol hy
  exact ((isLinearSecondOrderBVPSol_dampedBench_mix2_combo_iff α β c₁ c₂).mp hc).2

/-- Ratio form of the repaired `Mix_2` compatibility condition when `α ≠ 0`. -/
theorem dampedBench_mix2_ratio_iff {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    (∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) mix2BoundaryMatrix α β y) ↔ β / α = -Real.exp (-2 * Real.pi) := by
  rw [dampedBench_mix2_iff, div_eq_iff hα]

/-- Different choices of `c₂ : ℝ` along `c₁ = α - (π / 2) c₂` yield distinct restrictions to
`[1, 3]`. -/
theorem injective_restrict_dampedBench_mix2 (α : ℝ) :
    Function.Injective (fun c₂ : ℝ ↦ (Set.Icc 1 3).domRestrict
      (dampedBenchCombo (α - (Real.pi / 2) * c₂) c₂)) := by
  intro c₂ d₂ h
  have hval : dampedBenchCombo (α - (Real.pi / 2) * c₂) c₂ 1 =
      dampedBenchCombo (α - (Real.pi / 2) * d₂) d₂ 1 := congr_fun h ⟨1, by norm_num⟩
  simp only [dampedBenchCombo_one] at hval
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (by linarith : (Real.pi / 2) * (c₂ - d₂) = 0)).resolve_left (by positivity))

/-- When `β = -e^{-2π} α`, the set of `[1, 3]`-restrictions of solutions to the `Mix_2` BVP is
infinite. -/
theorem infinite_dampedBench_mix2_solutions {α β : ℝ}
    (hβ : β = -Real.exp (-2 * Real.pi) * α) :
    {f : Set.Icc 1 3 → ℝ | ∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi)
      (fun _ ↦ -(5 / 4) * Real.pi ^ 2) (fun _ ↦ 0) mix2BoundaryMatrix α β y ∧
      (Set.Icc 1 3).domRestrict y = f}.Infinite := by
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (injective_restrict_dampedBench_mix2 α))
  rintro _ ⟨c₂, rfl⟩
  exact ⟨dampedBenchCombo (α - (Real.pi / 2) * c₂) c₂,
    (isLinearSecondOrderBVPSol_dampedBench_mix2_combo_iff α β _ c₂).mpr ⟨by ring, hβ⟩, rfl⟩

/-- Counterexample to the literal exponent sign `β / α = -e^{2π}` in Section 5.1 item 4. -/
theorem not_exists_dampedBench_mix2_of_paper_ratio :
    (-Real.exp (2 * Real.pi)) / (1 : ℝ) = -Real.exp (2 * Real.pi) ∧
      ¬ ∃ y, IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi)
        (fun _ ↦ -(5 / 4) * Real.pi ^ 2) (fun _ ↦ 0) mix2BoundaryMatrix
        1 (-Real.exp (2 * Real.pi)) y :=
  ⟨div_one _, fun h ↦ neg_exp_two_pi_ne_neg_exp_neg_two_pi ((dampedBench_mix2_iff _ _).mp h)⟩

/-- First boundary target `α_b` generated by the base benchmark solution `y_b = y₁ + y₂`. -/
noncomputable def dampedBenchBaseAlpha (D : Matrix (Fin 2) (Fin 4) ℝ) : ℝ :=
  (D *ᵥ boundaryTraceVec 1 3 dampedBenchBaseSol) 0
theorem dampedBenchBaseAlpha_def (D : Matrix (Fin 2) (Fin 4) ℝ) :
    dampedBenchBaseAlpha D = (D *ᵥ boundaryTraceVec 1 3 dampedBenchBaseSol) 0 := rfl

/-- Second boundary target `β_b` generated by the base benchmark solution `y_b = y₁ + y₂`. -/
noncomputable def dampedBenchBaseBeta (D : Matrix (Fin 2) (Fin 4) ℝ) : ℝ :=
  (D *ᵥ boundaryTraceVec 1 3 dampedBenchBaseSol) 1
theorem dampedBenchBaseBeta_def (D : Matrix (Fin 2) (Fin 4) ℝ) :
    dampedBenchBaseBeta D = (D *ᵥ boundaryTraceVec 1 3 dampedBenchBaseSol) 1 := rfl

/-- `dampedBenchBaseSol` solves the homogeneous benchmark BVP on `[1, 3]` with boundary targets
`(dampedBenchBaseAlpha D, dampedBenchBaseBeta D)` for every boundary matrix `D`. -/
theorem isLinearSecondOrderBVPSol_dampedBenchBaseSol (D : Matrix (Fin 2) (Fin 4) ℝ) :
    IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ -2 * Real.pi) (fun _ ↦ -(5 / 4) * Real.pi ^ 2)
      (fun _ ↦ 0) D (dampedBenchBaseAlpha D) (dampedBenchBaseBeta D) dampedBenchBaseSol := by
  rw [dampedBenchBaseSol_eq_combo, isLinearSecondOrderBVPSol_dampedBenchCombo_iff]
  ext i; fin_cases i
  · simp [dampedBenchBaseAlpha, dampedBenchBaseSol_eq_combo, boundaryTraceVec_dampedBenchCombo]
  · simp [dampedBenchBaseBeta, dampedBenchBaseSol_eq_combo, boundaryTraceVec_dampedBenchCombo]

@[simp, grind =] theorem dampedBenchBaseAlpha_dirichlet :
    dampedBenchBaseAlpha dirichletBoundaryMatrix = 1 := by
  simp [dampedBenchBaseAlpha, dampedBenchBaseSol_eq_combo, boundaryTraceVec_dampedBenchCombo]
@[simp, grind =] theorem dampedBenchBaseBeta_dirichlet :
    dampedBenchBaseBeta dirichletBoundaryMatrix = -Real.exp (-2 * Real.pi) := by
  simp [dampedBenchBaseBeta, dampedBenchBaseSol_eq_combo, boundaryTraceVec_dampedBenchCombo]

/-- Under `Dirichlet` boundary conditions, the base target ratio `β_b / α_b` equals `-e^{-2π}`. -/
theorem dampedBenchBaseBeta_div_alpha_dirichlet :
    dampedBenchBaseBeta dirichletBoundaryMatrix /
      dampedBenchBaseAlpha dirichletBoundaryMatrix = -Real.exp (-2 * Real.pi) := by simp

/-- Under `Mix_2` boundary conditions, `dampedBenchBaseAlpha` equals `1 + π / 2 > 0`. -/
theorem dampedBenchBaseAlpha_mix2_pos : 0 < dampedBenchBaseAlpha mix2BoundaryMatrix := by
  have h : dampedBenchBaseAlpha mix2BoundaryMatrix = 1 + Real.pi / 2 := by
    simp [dampedBenchBaseAlpha, dampedBenchBaseSol_eq_combo, boundaryTraceVec_dampedBenchCombo]
  rw [h]; positivity

/-- Under `Mix_2` boundary conditions, the base target ratio `β_b / α_b` equals `-e^{-2π}`. -/
theorem dampedBenchBaseBeta_div_alpha_mix2 :
    dampedBenchBaseBeta mix2BoundaryMatrix /
      dampedBenchBaseAlpha mix2BoundaryMatrix = -Real.exp (-2 * Real.pi) := by
  have hα : dampedBenchBaseAlpha mix2BoundaryMatrix = 1 + Real.pi / 2 := by
    simp [dampedBenchBaseAlpha, dampedBenchBaseSol_eq_combo, boundaryTraceVec_dampedBenchCombo]
  have hβ : dampedBenchBaseBeta mix2BoundaryMatrix =
      -Real.exp (-2 * Real.pi) * (1 + Real.pi / 2) := by
    rw [dampedBenchBaseBeta_def, dampedBenchBaseSol_eq_combo, boundaryTraceVec_dampedBenchCombo,
      mix2BoundaryMatrix_mulVec]
    change -Real.exp (-2 * Real.pi) * 1 + -(Real.pi / 2) * Real.exp (-2 * Real.pi) * 1 =
      -Real.exp (-2 * Real.pi) * (1 + Real.pi / 2)
    ring
  rw [hα, hβ, mul_div_cancel_right₀ _ (by positivity)]

/-! ### 4. Section 5.3 Manufactured Non-Homogeneous BVP and Oscillatory Test Family -/

/-- Repaired Section 5.3 manufactured linear BVP: any `f` that is `C²` on `[s, e]` solves the
linear second-order BVP with coefficients `p, q`, forcing term
`r(x) = f''(x) - p(x) f'(x) - q(x) f(x)`, and matching boundary targets. -/
theorem isLinearSecondOrderBVPSol_manufactured {s e : ℝ} (p q : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc s e)) :
    IsLinearSecondOrderBVPSol s e p q
      (fun x ↦ iteratedDerivWithin 2 f (Set.Icc s e) x -
        p x * derivWithin f (Set.Icc s e) x - q x * f x)
      D ((D *ᵥ boundaryTraceVec s e f) 0) ((D *ᵥ boundaryTraceVec s e f) 1) f := by
  refine ⟨hf, fun x _ ↦ by ring, ?_⟩; ext i; fin_cases i <;> rfl

/-- Globally `C²` classical-derivative version of `isLinearSecondOrderBVPSol_manufactured` on
`s < e`. -/
theorem isLinearSecondOrderBVPSol_manufactured_of_contDiff {s e : ℝ} (hse : s < e)
    (p q : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    IsLinearSecondOrderBVPSol s e p q
      (fun x ↦ deriv (deriv f) x - p x * deriv f x - q x * f x)
      D ((D *ᵥ ![f s, deriv f s, f e, deriv f e]) 0)
      ((D *ᵥ ![f s, deriv f s, f e, deriv f e]) 1) f := by
  refine isLinearSecondOrderBVPSol_of_contDiff hse hf (fun x _ ↦ by ring) ?_
  ext i; fin_cases i <;> rfl

/-- Section 5.3 oscillatory non-homogeneous test family `f(x; θ) = x cos(θ x)`. -/
noncomputable def nonhomogTestFun (θ x : ℝ) : ℝ := x * Real.cos (θ * x)
theorem nonhomogTestFun_def (θ x : ℝ) : nonhomogTestFun θ x = x * Real.cos (θ * x) := rfl
@[simp, grind =] theorem nonhomogTestFun_apply (θ x : ℝ) :
    nonhomogTestFun θ x = x * Real.cos (θ * x) := rfl

/-- `nonhomogTestFun θ` is smooth (`C^∞`) on `ℝ` for every `θ : ℝ`. -/
theorem contDiff_nonhomogTestFun (θ : ℝ) : ContDiff ℝ ∞ (nonhomogTestFun θ) := by
  unfold nonhomogTestFun; fun_prop

private lemma hasDerivAt_nonhomogTestFun (θ x : ℝ) :
    HasDerivAt (nonhomogTestFun θ) (Real.cos (θ * x) - θ * x * Real.sin (θ * x)) x := by
  have hcos : HasDerivAt (fun t ↦ Real.cos (θ * t)) (-θ * Real.sin (θ * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul θ).cos
  exact ((hasDerivAt_id' x).mul hcos).congr_deriv (by ring)

/-- Exact first derivative of `nonhomogTestFun θ`. -/
theorem deriv_nonhomogTestFun (θ x : ℝ) :
    deriv (nonhomogTestFun θ) x = Real.cos (θ * x) - θ * x * Real.sin (θ * x) :=
  (hasDerivAt_nonhomogTestFun θ x).deriv

/-- Specialization of the repaired Section 5.3 manufactured BVP to `nonhomogTestFun θ` on `[1, 3]`
with `p(x) = 1/10` (`0.1`) and `q(x) = 1`. -/
theorem isLinearSecondOrderBVPSol_nonhomogTestFun (θ : ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) :
    IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 1)
      (fun x ↦ iteratedDerivWithin 2 (nonhomogTestFun θ) (Set.Icc 1 3) x -
        (1 / 10 : ℝ) * derivWithin (nonhomogTestFun θ) (Set.Icc 1 3) x - nonhomogTestFun θ x)
      D ((D *ᵥ boundaryTraceVec 1 3 (nonhomogTestFun θ)) 0)
      ((D *ᵥ boundaryTraceVec 1 3 (nonhomogTestFun θ)) 1) (nonhomogTestFun θ) := by
  simpa only [one_mul] using
    isLinearSecondOrderBVPSol_manufactured (s := 1) (e := 3) (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 1) D
      ((contDiff_nonhomogTestFun θ).of_le (by norm_num)).contDiffOn

/-- Counterexample to the literal forcing term `f''(x) - f'(x) - f(x)` in Section 5.3 at
`θ = π ∈ (π / 2, 3π / 2)` with `p(x) = 1/10, q(x) = 1`. -/
theorem not_isLinearSecondOrderBVPSol_manufactured_paper_rhs
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) :
    Real.pi ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) ∧
      ¬ IsLinearSecondOrderBVPSol 1 3 (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 1)
        (fun x ↦ iteratedDerivWithin 2 (nonhomogTestFun Real.pi) (Set.Icc 1 3) x -
          derivWithin (nonhomogTestFun Real.pi) (Set.Icc 1 3) x - nonhomogTestFun Real.pi x)
        D α β (nonhomogTestFun Real.pi) := by
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, fun hsol ↦ ?_⟩
  have h2mem : (2 : ℝ) ∈ Set.Icc 1 3 := by norm_num
  have hode2 := hsol.2.1 2 h2mem
  have hud : UniqueDiffOn ℝ (Set.Icc (1 : ℝ) 3) := uniqueDiffOn_Icc (by norm_num)
  have hdiff : Differentiable ℝ (nonhomogTestFun Real.pi) :=
    ((contDiff_nonhomogTestFun Real.pi).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).differentiable
      one_ne_zero
  have hd2 : derivWithin (nonhomogTestFun Real.pi) (Set.Icc 1 3) 2 = 1 := by
    rw [hdiff.differentiableAt.derivWithin (hud 2 h2mem), deriv_nonhomogTestFun,
      show Real.cos (Real.pi * 2) = 1 by simpa [mul_comm] using Real.cos_two_pi,
      show Real.sin (Real.pi * 2) = 0 by simpa [mul_comm] using Real.sin_two_pi]
    ring
  rw [hd2] at hode2
  linarith

end Papers.arxiv_2505_07183

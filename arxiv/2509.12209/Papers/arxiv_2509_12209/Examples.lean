module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.PDE
public import Papers.arxiv_2509_12209.Denominator

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Numerical Illustrations, Irregular Grids, and Exact PDE Verification (`arxiv-2509.12209`)

Formalization of the Section 6 numerical examples, 17-node irregular spatial discretization,
two-sided interior star stencils, denominator parameter-grid admissibility checks, higher-order
Caputo power rules, and exact PDE verification from Devank Mishra, Sheerin Kayenat, and
Amit K. Verma, *Generalized Non-Standard Finite Difference Method for Fractional PDEs on
Non-Uniform Grids* (`arXiv:2509.12209`):

1. **General higher-order Caputo power rule**:
   `Papers.arxiv_2509_12209.caputoDerivOrder_sub_rpow_of_pos`,
   `Papers.arxiv_2509_12209.caputoDerivCeil_sub_rpow_of_pos`, and their Example 1 specializations
   `Papers.arxiv_2509_12209.caputoDerivOrder_two_rpow` and
   `Papers.arxiv_2509_12209.caputoDerivCeil_two_rpow` at order $\nu = 9 / 5 = 1.8$ ($m = 2$,
   $a = 0$) evaluating $D_0^{1.8}(x^2) = \frac{2}{\Gamma(1.2)} x^{1/5}$ and
   $D_0^{1.8}(x^3) = \frac{5}{\Gamma(1.2)} x^{6/5}$ (reusing
   `Papers.arxiv_2509_12209.sampleExample1PDE`, `Papers.arxiv_2509_12209.sampleExample1Sol`, and
   `Papers.arxiv_2509_12209.isFractionalPDESolution_sampleExample1`).
2. **Example 1 — 17-node irregular grid and denominator parameter box**:
   `Papers.arxiv_2509_12209.example1Nodes`, `Papers.arxiv_2509_12209.example1Grid`,
   `Papers.arxiv_2509_12209.example1Grid_nonUniform`,
   `Papers.arxiv_2509_12209.example1_interior_twoSided_nonDegenerate`, and
   `Papers.arxiv_2509_12209.example1_denomGrid_admissible` for the $11 \times 10 \times 10$
   finite parameter grid at $\Delta t = 1 / 10$.
3. **Example 2 — generalized Burgers-type nonlinear PDE and denominator parameter box**:
   `Papers.arxiv_2509_12209.burgersGeneralizedPDE`,
   `Papers.arxiv_2509_12209.burgersGeneralizedSol`,
   `Papers.arxiv_2509_12209.burgersGeneralizedSol_denom_pos`,
   `Papers.arxiv_2509_12209.isFractionalPDESolution_burgersGeneralized`,
   `Papers.arxiv_2509_12209.example2PDE`, `Papers.arxiv_2509_12209.example2ExactSol`,
   `Papers.arxiv_2509_12209.example2ExactSol_denom_pos`,
   `Papers.arxiv_2509_12209.isFractionalPDESolution_example2`, and
   `Papers.arxiv_2509_12209.example2_denomGrid_admissible` for the $11 \times 20 \times 21$
   finite parameter grid at $\Delta t = 1 / 10$.

## Main declarations

- `Papers.arxiv_2509_12209.caputoDerivOrder_sub_rpow_of_pos`,
  `Papers.arxiv_2509_12209.caputoDerivCeil_sub_rpow_of_pos`,
  `Papers.arxiv_2509_12209.caputoDerivOrder_two_rpow`,
  `Papers.arxiv_2509_12209.caputoDerivCeil_two_rpow`
- `Papers.arxiv_2509_12209.example1Nodes`, `Papers.arxiv_2509_12209.example1Nodes_def`,
  `Papers.arxiv_2509_12209.example1Grid`, `Papers.arxiv_2509_12209.example1Grid_node`,
  `Papers.arxiv_2509_12209.example1Grid_nonUniform`,
  `Papers.arxiv_2509_12209.example1_interior_twoSided_nonDegenerate`,
  `Papers.arxiv_2509_12209.example1_denomGrid_admissible`
- `Papers.arxiv_2509_12209.burgersGeneralizedPDE`,
  `Papers.arxiv_2509_12209.burgersGeneralizedSol`,
  `Papers.arxiv_2509_12209.burgersGeneralizedSol_def`,
  `Papers.arxiv_2509_12209.burgersGeneralizedSol_denom_pos`,
  `Papers.arxiv_2509_12209.isFractionalPDESolution_burgersGeneralized`,
  `Papers.arxiv_2509_12209.example2PDE`, `Papers.arxiv_2509_12209.example2ExactSol`,
  `Papers.arxiv_2509_12209.example2ExactSol_def`,
  `Papers.arxiv_2509_12209.example2ExactSol_denom_pos`,
  `Papers.arxiv_2509_12209.isFractionalPDESolution_example2`,
  `Papers.arxiv_2509_12209.example2_denomGrid_admissible`

## Source correspondence

- `Devank_Intern_2025.tex`:
  - Section 6.1 (Example 1, lines 363–423): `caputoDerivOrder_sub_rpow_of_pos`,
    `caputoDerivCeil_sub_rpow_of_pos`, `caputoDerivOrder_two_rpow`, `caputoDerivCeil_two_rpow`,
    `example1Nodes`, `example1Grid`, `example1Grid_nonUniform`,
    `example1_interior_twoSided_nonDegenerate`, `example1_denomGrid_admissible`.
  - Section 6.2 (Example 2, lines 424–461): `burgersGeneralizedPDE`, `burgersGeneralizedSol`,
    `burgersGeneralizedSol_denom_pos`, `isFractionalPDESolution_burgersGeneralized`,
    `example2PDE`, `example2ExactSol`, `example2ExactSol_denom_pos`,
    `isFractionalPDESolution_example2`, `example2_denomGrid_admissible` (sharing the irregular
    grid `example1Grid`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set
open scoped Topology

/-! ### 1. General Higher-Order Caputo Power Rule -/

section CaputoPowerRule

private lemma iteratedDeriv_sub_rpow_aux (n : ℕ) {a x : ℝ} (γ : ℝ) (hax : a < x) :
    iteratedDeriv n (fun t : ℝ ↦ (t - a) ^ γ) x =
      (∏ k ∈ Finset.range n, (γ - (k : ℝ))) * (x - a) ^ (γ - (n : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t : ℝ ↦ (t - a) ^ γ) =ᶠ[𝓝 x]
        fun y ↦ (∏ k ∈ Finset.range n, (γ - (k : ℝ))) * (y - a) ^ (γ - (n : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hax] with y hy using ih (mem_Ioi.mp hy)
    have hmul := (((hasDerivAt_id' x).sub_const a).rpow_const
      (p := γ - (n : ℝ)) (Or.inl (sub_pos.mpr hax).ne')).const_mul
      (∏ k ∈ Finset.range n, (γ - (k : ℝ)))
    rw [(hmul.congr_of_eventuallyEq hev).deriv, Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show γ - ((n : ℝ) + 1) = γ - (n : ℝ) - 1 by ring]
    ring

private lemma prod_sub_mul_gamma_add_one :
    ∀ (m : ℕ) {β : ℝ}, (m : ℝ) - 1 < β →
      (∏ k ∈ Finset.range m, (β - (k : ℝ))) * Real.Gamma (β - (m : ℝ) + 1) =
        Real.Gamma (β + 1)
  | 0, β, _ => by simp
  | m + 1, β, hβ => by
    have hm : (m : ℝ) < β := by push_cast at hβ; linarith
    have hm1 : (m : ℝ) - 1 < β := by linarith
    have hne : β - (m : ℝ) ≠ 0 := sub_ne_zero.mpr hm.ne'
    have hG : Real.Gamma (β - (m : ℝ) + 1) = (β - (m : ℝ)) * Real.Gamma (β - (m : ℝ)) :=
      Real.Gamma_add_one hne
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show β - ((m : ℝ) + 1) + 1 = β - (m : ℝ) by ring,
      mul_assoc, ← hG, prod_sub_mul_gamma_add_one m hm1]

/-- Higher-order Caputo fractional derivative power rule: for $m \in \mathbb{N}$, $\nu < m$,
$\beta > m - 1$, and $a < x$,
$$({}^C D_{a^+}^{m, \nu} (t \mapsto (t - a)^\beta))(x) =
  \frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \nu)} (x - a)^{\beta - \nu}.$$ -/
theorem caputoDerivOrder_sub_rpow_of_pos {m : ℕ} {ν β a x : ℝ}
    (hν : ν < (m : ℝ)) (hβ : (m : ℝ) - 1 < β) (hax : a < x) :
    MeasureTheory.caputoDerivOrder m ν a (fun t : ℝ ↦ (t - a) ^ β) x =
      (Real.Gamma (β + 1) / Real.Gamma (β + 1 - ν)) * (x - a) ^ (β - ν) := by
  rw [MeasureTheory.caputoDerivOrder_def]
  have hcongr :
      MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - ν) a
          (iteratedDeriv m fun t : ℝ ↦ (t - a) ^ β) x =
        MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - ν) a
          ((∏ k ∈ Finset.range m, (β - (k : ℝ))) • fun t : ℝ ↦ (t - a) ^ (β - (m : ℝ))) x :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ by
      simpa [smul_eq_mul] using iteratedDeriv_sub_rpow_aux m β ht.1
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hν) (by linarith) hax,
    show (m : ℝ) - ν + (β - (m : ℝ)) + 1 = β + 1 - ν by ring,
    show (m : ℝ) - ν + (β - (m : ℝ)) = β - ν by ring,
    ← mul_assoc, ← mul_div_assoc, prod_sub_mul_gamma_add_one m hβ]

/-- Ceiling-order Caputo fractional derivative power rule: for $m \in \mathbb{N}$,
$m - 1 < \nu < m$, $\beta > m - 1$, and $a < x$,
$$({}^C D_{a^+}^{\nu} (t \mapsto (t - a)^\beta))(x) =
  \frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \nu)} (x - a)^{\beta - \nu}.$$ -/
theorem caputoDerivCeil_sub_rpow_of_pos {m : ℕ} {ν β a x : ℝ}
    (hν_lo : (m : ℝ) - 1 < ν) (hν_hi : ν < (m : ℝ)) (hβ : (m : ℝ) - 1 < β) (hax : a < x) :
    MeasureTheory.caputoDerivCeil ν a (fun t : ℝ ↦ (t - a) ^ β) x =
      (Real.Gamma (β + 1) / Real.Gamma (β + 1 - ν)) * (x - a) ^ (β - ν) := by
  rw [MeasureTheory.caputoDerivCeil_eq_caputoDerivOrder hν_lo hν_hi]
  exact caputoDerivOrder_sub_rpow_of_pos hν_hi hβ hax

/-- Specialization of `caputoDerivOrder_sub_rpow_of_pos` to $m = 2$, $\nu = 9 / 5 = 1.8$, and
$a = 0$, recovering the Example 1 power evaluations $D_0^{1.8}(x^2) = \frac{2}{\Gamma(1.2)} x^{1/5}$
and $D_0^{1.8}(x^3) = \frac{5}{\Gamma(1.2)} x^{6/5}$ for $x > 0$. -/
theorem caputoDerivOrder_two_rpow {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (9 / 5 : ℝ) 0 (fun t : ℝ ↦ t ^ 2) x =
        (2 / Real.Gamma (6 / 5 : ℝ)) * x ^ (1 / 5 : ℝ) ∧
      MeasureTheory.caputoDerivOrder 2 (9 / 5 : ℝ) 0 (fun t : ℝ ↦ t ^ 3) x =
        (5 / Real.Gamma (6 / 5 : ℝ)) * x ^ (6 / 5 : ℝ) := by
  have h2fun : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ (t - 0) ^ (2 : ℝ) := by
    ext t
    rw [sub_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3fun : (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ (t - 0) ^ (3 : ℝ) := by
    ext t
    rw [sub_zero, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hG12 : Real.Gamma (6 / 5 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  refine ⟨?_, ?_⟩
  · rw [h2fun, caputoDerivOrder_sub_rpow_of_pos (m := 2) (ν := 9 / 5) (β := 2) (a := 0)
      (by norm_num) (by norm_num) hx]
    have hG3 : Real.Gamma (2 + 1 : ℝ) = 2 := by
      rw [show (2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG3, show (2 + 1 - 9 / 5 : ℝ) = 6 / 5 by norm_num,
      show (2 - 9 / 5 : ℝ) = 1 / 5 by norm_num, sub_zero]
  · rw [h3fun, caputoDerivOrder_sub_rpow_of_pos (m := 2) (ν := 9 / 5) (β := 3) (a := 0)
      (by norm_num) (by norm_num) hx]
    have hG4 : Real.Gamma (3 + 1 : ℝ) = 6 := by
      rw [show (3 + 1 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG115 : Real.Gamma (3 + 1 - 9 / 5 : ℝ) = (6 / 5 : ℝ) * Real.Gamma (6 / 5 : ℝ) := by
      rw [show (3 + 1 - 9 / 5 : ℝ) = 6 / 5 + 1 by norm_num]
      exact Real.Gamma_add_one (by norm_num)
    rw [hG4, hG115, show (3 - 9 / 5 : ℝ) = 6 / 5 by norm_num, sub_zero]
    congr 1
    field_simp [hG12]

/-- Ceiling-order specialization of `caputoDerivOrder_two_rpow` to $\nu = 9 / 5 = 1.8$ and $a = 0$,
evaluating `MeasureTheory.caputoDerivCeil` on $x^2$ and $x^3$ for $x > 0$. -/
theorem caputoDerivCeil_two_rpow {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivCeil (9 / 5 : ℝ) 0 (fun t : ℝ ↦ t ^ 2) x =
        (2 / Real.Gamma (6 / 5 : ℝ)) * x ^ (1 / 5 : ℝ) ∧
      MeasureTheory.caputoDerivCeil (9 / 5 : ℝ) 0 (fun t : ℝ ↦ t ^ 3) x =
        (5 / Real.Gamma (6 / 5 : ℝ)) * x ^ (6 / 5 : ℝ) := by
  rw [MeasureTheory.caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num) (by norm_num),
    MeasureTheory.caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num) (by norm_num)]
  exact caputoDerivOrder_two_rpow hx

end CaputoPowerRule

/-! ### 2. Example 1 — 17-Node Irregular Discretization and Parameter Grid -/

section Example1Grid

/-- The $17$-node irregular spatial discretization of $[0, 1]$ used in Examples 1 and 2 of
`arXiv:2509.12209` (Section 6). -/
@[expose] noncomputable def example1Nodes : Fin 17 → ℝ :=
  ![0, 0.045, 0.11, 0.185, 0.24, 0.304, 0.357, 0.401, 0.45, 0.515, 0.615, 0.647, 0.75, 0.81,
    0.849, 0.915, 1]

/-- Definitional unfolding of `example1Nodes`. -/
lemma example1Nodes_def :
    example1Nodes =
      ![0, 0.045, 0.11, 0.185, 0.24, 0.304, 0.357, 0.401, 0.45, 0.515, 0.615, 0.647, 0.75, 0.81,
        0.849, 0.915, 1] :=
  rfl

/-- The $17$-node irregular grid (`N = 15` interior nodes) on $[0, 1]$ from Section 6. -/
@[expose] noncomputable def example1Grid : NonUniformGrid 15 where
  node := example1Nodes
  strictMono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> norm_num [example1Nodes_def]
  node_zero := by norm_num [example1Nodes_def]
  node_last := by norm_num [example1Nodes_def, Fin.last]

/-- The node coordinate map of `example1Grid` is `example1Nodes`. -/
@[simp]
theorem example1Grid_node (i : Fin 17) : example1Grid.node i = example1Nodes i :=
  rfl

/-- Witness that `example1Grid` is genuinely non-uniform:
$x^{(1)} - x^{(0)} = 0.045 \neq 0.065 = x^{(2)} - x^{(1)}$. -/
theorem example1Grid_nonUniform :
    example1Grid.node 1 - example1Grid.node 0 ≠ example1Grid.node 2 - example1Grid.node 1 := by
  simp only [example1Grid_node]
  norm_num [example1Nodes_def]

/-- Every interior node $x^{(i)}$ ($0 < i < 16$) of `example1Grid`, equipped with any nonzero
neighbor weights $w_0, w_1 \neq 0$, yields a non-degenerate two-sided star stencil contained in
$[0, 1]$. -/
theorem example1_interior_twoSided_nonDegenerate (i : Fin 17) (hi₀ : 0 < i.1) (hi₁ : i.1 < 16)
    {w : Fin 2 → ℝ} (hw₀ : w 0 ≠ 0) (hw₁ : w 1 ≠ 0) :
    (StarStencil.twoSided example1Grid i hi₀ hi₁ w).IsNonDegenerate ∧
      (StarStencil.twoSided example1Grid i hi₀ hi₁ w).InUnitInterval :=
  ⟨StarStencil.isNonDegenerate_twoSided example1Grid i hi₀ hi₁ hw₀ hw₁,
    StarStencil.inUnitInterval_twoSided example1Grid i hi₀ hi₁ w⟩

/-- Every parameter triple $(\alpha_j, \gamma_k, \mu_l)$ in the finite search grid of Example 1
($\alpha_j = j / 10$ for $j \in \{0, \dots, 10\}$, $\gamma_k = k + 1$, $\mu_l = l + 1$ for
$k, l \in \{0, \dots, 9\}$) yields an admissible denominator function `example1DenomComb` that is
strictly positive at $\Delta t = 1 / 10$. -/
theorem example1_denomGrid_admissible (j : Fin 11) (k l : Fin 10) :
    IsDenominatorFunction
        (example1DenomComb ((j.1 : ℝ) / 10) (k.1 + 1 : ℝ) (l.1 + 1 : ℝ)) ∧
      0 < example1DenomComb ((j.1 : ℝ) / 10) (k.1 + 1 : ℝ) (l.1 + 1 : ℝ) (1 / 10) := by
  refine example1DenomComb_witness ⟨by positivity, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · have hj : (j.1 : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith
  · have hk : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    linarith
  · have hk : (k.1 : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith
  · have hl : (0 : ℝ) ≤ l.1 := Nat.cast_nonneg l.1
    linarith
  · have hl : (l.1 : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
    linarith

end Example1Grid

/-! ### 3. Example 2 — Generalized Burgers-Type Nonlinear PDE and Parameter Grid -/

section Example2Burgers

/-- Parameterized generalized Burgers-type nonlinear PDE
$\partial_t u + u^\mu \partial_x u = \nu u^\delta \partial_{xx} u$ (written in standard form as
$u_t = -u^\mu u_x + \nu u^\delta u_{xx}$) on $(0, \infty) \times [0, 1]$ from Section 6.2 of
`arXiv:2509.12209`, with initial data $u_0(x) = 1 - e^{x/\nu} + x(e^{1/\nu} - 1)$ and Dirichlet
boundary values $u_L = u_R = 0$. -/
@[expose] noncomputable def burgersGeneralizedPDE (μ δ ν : ℝ) : FractionalPDE where
  order := 0
  anchor := 0
  f₁ := fun _ _ u ↦ -(u ^ μ)
  f₂ := fun _ _ u ↦ ν * u ^ δ
  g := fun _ _ _ ↦ 0
  h := fun _ _ _ ↦ 0
  u₀ := fun x ↦ 1 - Real.exp (x / ν) + x * (Real.exp (1 / ν) - 1)
  uL := 0
  uR := 0

/-- Analytical solution
$$w(t, x) = \frac{1 - e^{x/\nu} + x(e^{1/\nu} - 1)}{1 + t(e^{1/\nu} - 1)}$$
of `burgersGeneralizedPDE 1 1 ν` for $\nu > 0$ (Section 6.2 of `arXiv:2509.12209`). -/
@[expose] noncomputable def burgersGeneralizedSol (ν t x : ℝ) : ℝ :=
  (1 - Real.exp (x / ν) + x * (Real.exp (1 / ν) - 1)) / (1 + t * (Real.exp (1 / ν) - 1))

/-- Definitional unfolding of `burgersGeneralizedSol`. -/
lemma burgersGeneralizedSol_def (ν t x : ℝ) :
    burgersGeneralizedSol ν t x =
      (1 - Real.exp (x / ν) + x * (Real.exp (1 / ν) - 1)) /
        (1 + t * (Real.exp (1 / ν) - 1)) :=
  rfl

/-- For every $\nu > 0$ and $t \ge 0$, the temporal denominator $1 + t(e^{1/\nu} - 1)$ of
`burgersGeneralizedSol` is strictly positive. -/
theorem burgersGeneralizedSol_denom_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    0 < 1 + t * (Real.exp (1 / ν) - 1) := by
  have hexp : 1 < Real.exp (1 / ν) := Real.one_lt_exp_iff.mpr (div_pos one_pos hν)
  nlinarith

/-- Exact analytical verification for the parameterized Burgers-type PDE: for every $\nu > 0$,
`burgersGeneralizedSol ν` satisfies `IsFractionalPDESolution` for
`burgersGeneralizedPDE 1 1 ν`. -/
theorem isFractionalPDESolution_burgersGeneralized {ν : ℝ} (hν : 0 < ν) :
    IsFractionalPDESolution (burgersGeneralizedPDE 1 1 ν) (burgersGeneralizedSol ν) := by
  rw [isFractionalPDESolution_iff]
  refine ⟨fun t ht x _hx ↦ ?_, fun x _hx ↦ ?_, fun t _ht ↦ ?_⟩
  · have hν_ne : ν ≠ 0 := hν.ne'
    set C := Real.exp (1 / ν) - 1
    set D := 1 + t * C
    have hD_pos : 0 < D := burgersGeneralizedSol_denom_pos hν ht.le
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hD_deriv : HasDerivAt (fun τ : ℝ ↦ 1 + τ * C) C t :=
      (((hasDerivAt_id' t).mul_const C).const_add 1).congr_deriv (one_mul C)
    have ht_deriv :
        HasDerivAt (fun τ ↦ burgersGeneralizedSol ν τ x)
          (-((1 - Real.exp (x / ν) + x * C) * C) / D ^ 2) t := by
      have hmul := (hD_deriv.inv hD_ne).const_mul (1 - Real.exp (x / ν) + x * C)
      refine (hmul.congr_deriv ?_).congr_of_eventuallyEq ?_
      · ring
      · exact Eventually.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm
    have hexp_cd : ContDiff ℝ ⊤ (fun y : ℝ ↦ Real.exp (y / ν)) :=
      Real.contDiff_exp.comp (contDiff_id.div_const ν)
    have hspatial_cd : ContDiff ℝ ⊤ (burgersGeneralizedSol ν t) :=
      ((contDiff_const.sub hexp_cd).add (contDiff_id.mul contDiff_const)).div_const D
    have hexp_deriv : ∀ y : ℝ,
        HasDerivAt (fun z : ℝ ↦ Real.exp (z / ν)) (Real.exp (y / ν) * (1 / ν)) y := fun y ↦ by
      have hdiv : HasDerivAt (fun z : ℝ ↦ z / ν) (1 / ν) y :=
        (hasDerivAt_id' y).div_const ν
      exact (Real.hasDerivAt_exp (y / ν)).comp y hdiv
    have hnum1 : ∀ y : ℝ,
        HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (z / ν) + z * C)
          (-(Real.exp (y / ν) * (1 / ν)) + C) y := fun y ↦
      (((hasDerivAt_const y (1 : ℝ)).fun_sub (hexp_deriv y)).fun_add
        ((hasDerivAt_id' y).mul_const C)).congr_deriv (by ring)
    have hx_deriv1_all : deriv (burgersGeneralizedSol ν t) =
        fun y ↦ (-(Real.exp (y / ν) * (1 / ν)) + C) / D := by
      ext y
      exact ((hnum1 y).div_const D).deriv
    have hx_deriv2 : iteratedDeriv 2 (burgersGeneralizedSol ν t) x =
        -(Real.exp (x / ν) * (1 / ν) ^ 2) / D := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hx_deriv1_all]
      have hd2 : HasDerivAt (fun y : ℝ ↦ -(Real.exp (y / ν) * (1 / ν)) + C)
          (-(Real.exp (x / ν) * (1 / ν) ^ 2)) x := by
        have hm := ((hexp_deriv x).mul_const (1 / ν)).neg.fun_add (hasDerivAt_const x C)
        exact hm.congr_deriv (by ring)
      exact (hd2.div_const D).deriv
    refine ⟨ht_deriv.differentiableAt, hspatial_cd.contDiffAt.of_le le_top, ?_⟩
    rw [ht_deriv.deriv, pdeSpatialRhs_def]
    simp only [burgersGeneralizedPDE, Real.rpow_one, zero_mul, add_zero]
    rw [hx_deriv1_all, hx_deriv2, burgersGeneralizedSol_def]
    dsimp only [C, D]
    field_simp [hD_ne, hν_ne]
    ring
  · simp [burgersGeneralizedSol_def, burgersGeneralizedPDE]
  · refine ⟨by simp [burgersGeneralizedSol_def, burgersGeneralizedPDE], ?_⟩
    simp only [burgersGeneralizedSol_def, burgersGeneralizedPDE, one_mul]
    ring

/-- Example 2 specialization of `burgersGeneralizedPDE` at $\mu = \delta = \nu = 1$:
$u_t + u u_x = u u_{xx}$ on $(0, \infty) \times [0, 1]$ with initial data
$u_0(x) = 1 - e^x + x(e - 1)$ and boundary values $u_L = u_R = 0$. -/
@[expose] noncomputable def example2PDE : FractionalPDE :=
  burgersGeneralizedPDE 1 1 1

/-- Exact analytical solution
$u(t, x) = \frac{1 - e^x + x(e - 1)}{1 + t(e - 1)}$ of `example2PDE`. -/
@[expose] noncomputable def example2ExactSol : ℝ → ℝ → ℝ :=
  burgersGeneralizedSol 1

/-- Definitional unfolding of `example2ExactSol`. -/
lemma example2ExactSol_def (t x : ℝ) :
    example2ExactSol t x =
      (1 - Real.exp x + x * (Real.exp 1 - 1)) / (1 + t * (Real.exp 1 - 1)) := by
  simp [example2ExactSol, burgersGeneralizedSol]

/-- The temporal denominator $1 + t(e - 1)$ of `example2ExactSol` is strictly positive for
every $t \ge 0$. -/
theorem example2ExactSol_denom_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + t * (Real.exp 1 - 1) := by
  simpa using burgersGeneralizedSol_denom_pos zero_lt_one ht

/-- Exact PDE verification for Example 2: `example2ExactSol` satisfies
`IsFractionalPDESolution` for `example2PDE`. -/
theorem isFractionalPDESolution_example2 :
    IsFractionalPDESolution example2PDE example2ExactSol :=
  isFractionalPDESolution_burgersGeneralized zero_lt_one

/-- Every parameter triple $(\alpha_j, \gamma_k, \theta_l)$ in the finite search grid of Example 2
($\alpha_j = j / 10$ for $j \in \{0, \dots, 10\}$, $\gamma_k = (k + 1) / 2$ for
$k \in \{0, \dots, 19\}$, $\theta_l = l / 2$ for $l \in \{0, \dots, 20\}$) yields an admissible
denominator function `example2DenomComb` that is strictly positive at $\Delta t = 1 / 10$. -/
theorem example2_denomGrid_admissible (j : Fin 11) (k : Fin 20) (l : Fin 21) :
    IsDenominatorFunction
        (example2DenomComb ((j.1 : ℝ) / 10) ((k.1 + 1 : ℝ) / 2) ((l.1 : ℝ) / 2)) ∧
      0 < example2DenomComb ((j.1 : ℝ) / 10) ((k.1 + 1 : ℝ) / 2) ((l.1 : ℝ) / 2) (1 / 10) := by
  refine example2DenomComb_witness ⟨by positivity, ?_⟩ ⟨?_, ?_⟩ ⟨by positivity, ?_⟩
  · have hj : (j.1 : ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith
  · have hk : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
    linarith
  · have hk : (k.1 : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith
  · have hl : (l.1 : ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
    linarith

end Example2Burgers

end Papers.arxiv_2509_12209

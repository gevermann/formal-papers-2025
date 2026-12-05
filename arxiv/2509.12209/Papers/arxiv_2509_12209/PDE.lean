module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Fractional PDE Solution Witnesses, Regularity Classes, and Grid Stencil Properties

Formalizes solution witnesses for the continuous fractional partial differential equation problem,
iterated Caputo regularity properties `(A1)`–`(A2)`, and spatial non-uniform grid / star-stencil
lemmas from Sections 1–2 of Devank Mishra, Sheerin Kayenat, and Amit K. Verma, *Generalized
Non-Standard Finite Difference Method for Fractional PDEs on Non-Uniform Grids*
(`arXiv:2509.12209`, building on the core types and predicates in
`Papers.arxiv_2509_12209.Defs`):

1. **Continuous fractional PDE solution witnesses**: explicit non-trivial witnesses for
   `Papers.arxiv_2509_12209.IsFractionalPDESolution` (both a variable-reaction
   advection–diffusion problem and the fractional Caputo problem of Example 1 at $\alpha = 1.8$).
2. **Iterated Caputo derivatives and Taylor regularity classes `(A1)`–`(A2)`**: vanishing
   properties on constants and zero, continuity sufficiency for
   `Papers.arxiv_2509_12209.IsFractionalIntegrableClass`, constant and cubic non-constant
   witnesses for `Papers.arxiv_2509_12209.IsCaputoTaylorClassA1` and
   `Papers.arxiv_2509_12209.IsCaputoTaylorClassA2` at $\alpha = 1/2$, $a = 0$, and the explicit
   half-power evaluation $D_0^{1/2}(x^{1/2}) = \Gamma(3/2)$ for $x > 0$ with its jump obstruction
   at $x = 0$.
3. **Non-uniform grids and star stencils**: interval containment and injectivity for
   `Papers.arxiv_2509_12209.NonUniformGrid`, radius bounds and non-degeneracy lemmas for
   `Papers.arxiv_2509_12209.StarStencil` and `Papers.arxiv_2509_12209.StarStencil.twoSided`,
   and concrete grid/stencil witnesses.

## Main declarations

- `Papers.arxiv_2509_12209.sampleAdvectionDiffusionPDE`,
  `Papers.arxiv_2509_12209.sampleAdvectionDiffusionSol`,
  `Papers.arxiv_2509_12209.isFractionalPDESolution_sampleAdvectionDiffusion`,
  `Papers.arxiv_2509_12209.sampleExample1PDE`, `Papers.arxiv_2509_12209.sampleExample1Sol`,
  `Papers.arxiv_2509_12209.isFractionalPDESolution_sampleExample1`
- `Papers.arxiv_2509_12209.iterCaputoDeriv_const`,
  `Papers.arxiv_2509_12209.iterCaputoDeriv_zero_fun`,
  `Papers.arxiv_2509_12209.continuousOn_isFractionalIntegrableClass`,
  `Papers.arxiv_2509_12209.isCaputoTaylorClassA1_const`,
  `Papers.arxiv_2509_12209.isCaputoTaylorClassA2_const`,
  `Papers.arxiv_2509_12209.isCaputoTaylorClassA1_pow_three`,
  `Papers.arxiv_2509_12209.isCaputoTaylorClassA2_pow_three`,
  `Papers.arxiv_2509_12209.caputoDeriv_half_rpow_half`,
  `Papers.arxiv_2509_12209.not_isCaputoTaylorClassA1_rpow_half`
- `Papers.arxiv_2509_12209.NonUniformGrid.node_mem_Icc`,
  `Papers.arxiv_2509_12209.NonUniformGrid.node_mem_Ioo`,
  `Papers.arxiv_2509_12209.NonUniformGrid.node_injective`,
  `Papers.arxiv_2509_12209.sampleNonUniformGrid`,
  `Papers.arxiv_2509_12209.StarStencil.isNonDegenerate_twoSided`,
  `Papers.arxiv_2509_12209.StarStencil.inUnitInterval_twoSided`,
  `Papers.arxiv_2509_12209.sampleTwoSidedStencil`

## Source correspondence

- `Devank_Intern_2025.tex`:
  - Section 1 (`\label{eq:mainProblem}`, lines 79–86): solution witnesses for
    `Papers.arxiv_2509_12209.IsFractionalPDESolution`.
  - Section 2 (lines 93–103): regularity properties for
    `Papers.arxiv_2509_12209.IsCaputoTaylorClassA1` and
    `Papers.arxiv_2509_12209.IsCaputoTaylorClassA2`.
  - Section 2 (lines 104–106): geometric lemmas for
    `Papers.arxiv_2509_12209.NonUniformGrid` and `Papers.arxiv_2509_12209.StarStencil`.
  - Section 6.1 (Example 1, lines 364–369): `Papers.arxiv_2509_12209.sampleExample1PDE`,
    `Papers.arxiv_2509_12209.sampleExample1Sol`,
    `Papers.arxiv_2509_12209.isFractionalPDESolution_sampleExample1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Continuous Fractional PDE Solution Witnesses -/

section PDEProblem

/-- Sample advection–diffusion–reaction `FractionalPDE` with unit drift and diffusion coefficients
and exact solution $u(t, x) = x(1 - x)e^{-t}$. -/
@[expose] noncomputable def sampleAdvectionDiffusionPDE : FractionalPDE where
  order := 1 / 2
  anchor := 0
  f₁ := fun _ _ _ ↦ 1
  f₂ := fun _ _ _ ↦ 1
  g := fun _ _ _ ↦ 0
  h := fun t x _ ↦ (x ^ 2 + x + 1) * Real.exp (-t)
  u₀ := fun x ↦ x * (1 - x)
  uL := 0
  uR := 0

/-- Exact solution $u(t, x) = x(1 - x)e^{-t}$ of `sampleAdvectionDiffusionPDE`. -/
@[expose] noncomputable def sampleAdvectionDiffusionSol (t x : ℝ) : ℝ :=
  x * (1 - x) * Real.exp (-t)

private lemma hasDerivAt_sampleAdvectionDiffusion_x (t y : ℝ) :
    HasDerivAt (fun z ↦ z * (1 - z) * Real.exp (-t)) ((1 - 2 * y) * Real.exp (-t)) y := by
  have hp : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 * (1 - y) + y * (0 - 1)) y :=
    (hasDerivAt_id' y).fun_mul ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y))
  exact (hp.mul_const (Real.exp (-t))).congr_deriv (by ring)

/-- Non-vacuity witness: `sampleAdvectionDiffusionSol` satisfies `IsFractionalPDESolution` for
`sampleAdvectionDiffusionPDE`. -/
theorem isFractionalPDESolution_sampleAdvectionDiffusion :
    IsFractionalPDESolution sampleAdvectionDiffusionPDE sampleAdvectionDiffusionSol := by
  rw [isFractionalPDESolution_iff]
  refine ⟨fun t _ht x _hx ↦ ?_, fun x _hx ↦ ?_, fun t _ht ↦ ?_⟩
  · have ht_deriv : HasDerivAt (fun τ ↦ sampleAdvectionDiffusionSol τ x)
        (-(x * (1 - x) * Real.exp (-t))) t := by
      have hrexp : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      simpa [sampleAdvectionDiffusionSol, mul_neg] using hrexp.const_mul (x * (1 - x))
    have hspatial_cd : ContDiff ℝ ⊤ (fun y ↦ y * (1 - y) * Real.exp (-t)) :=
      (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul contDiff_const
    have hx_deriv1_all : deriv (sampleAdvectionDiffusionSol t) =
        fun y ↦ (1 - 2 * y) * Real.exp (-t) := by
      ext y
      exact (hasDerivAt_sampleAdvectionDiffusion_x t y).deriv
    have hx_deriv2 : iteratedDeriv 2 (sampleAdvectionDiffusionSol t) x = -2 * Real.exp (-t) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hx_deriv1_all]
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (0 - 2 * 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))
      exact ((hlin.mul_const (Real.exp (-t))).congr_deriv (by ring)).deriv
    refine ⟨ht_deriv.differentiableAt, hspatial_cd.contDiffAt.of_le le_top, ?_⟩
    rw [ht_deriv.deriv, pdeSpatialRhs_def]
    simp only [sampleAdvectionDiffusionPDE]
    rw [hx_deriv1_all, hx_deriv2]
    ring
  · simp [sampleAdvectionDiffusionSol, sampleAdvectionDiffusionPDE]
  · simp [sampleAdvectionDiffusionSol, sampleAdvectionDiffusionPDE]

/-- Fractional PDE from the numerical test problem with $\alpha = 1.8$, anchor $a = 0$, and
nonlocal Caputo coefficient $g(t, x, u) = \Gamma(1.2) x^{1.8}$. -/
@[expose] noncomputable def sampleExample1PDE : FractionalPDE where
  order := 9 / 5
  anchor := 0
  f₁ := fun _ _ _ ↦ 0
  f₂ := fun _ _ _ ↦ 0
  g := fun _ x _ ↦ Real.Gamma (6 / 5 : ℝ) * x ^ (9 / 5 : ℝ)
  h := fun t x _ ↦ (6 * x ^ 3 - 3 * x ^ 2) * Real.exp (-t)
  u₀ := fun x ↦ x ^ 2 - x ^ 3
  uL := 0
  uR := 0

/-- Exact solution $u(t, x) = (x^2 - x^3)e^{-t}$ of `sampleExample1PDE`. -/
@[expose] noncomputable def sampleExample1Sol (t x : ℝ) : ℝ :=
  (x ^ 2 - x ^ 3) * Real.exp (-t)

private lemma iteratedDeriv_two_poly_mul (c y : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ (z ^ 2 - z ^ 3) * c) y = (2 - 6 * y) * c := by
  have h1 : deriv (fun z : ℝ ↦ (z ^ 2 - z ^ 3) * c) = fun z : ℝ ↦ (2 * z - 3 * z ^ 2) * c := by
    ext z
    have hpow2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z ^ (2 - 1) * 1) z :=
      (hasDerivAt_id' z).fun_pow 2
    have hpow3 : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * z ^ (3 - 1) * 1) z :=
      (hasDerivAt_id' z).fun_pow 3
    exact (((hpow2.fun_sub hpow3).mul_const c).congr_deriv (by simp [pow_one])).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have ha : HasDerivAt (fun z : ℝ ↦ 2 * z) (2 * 1) y :=
    (hasDerivAt_id' y).const_mul (2 : ℝ)
  have hb : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2) (3 * (2 * y ^ (2 - 1) * 1)) y :=
    ((hasDerivAt_id' y).fun_pow 2).const_mul (3 : ℝ)
  exact (((ha.fun_sub hb).mul_const c).congr_deriv (by rw [pow_one]; ring)).deriv

private lemma caputoDerivOrder_two_poly_mul {c x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDerivOrder 2 (9 / 5 : ℝ) 0 (fun z : ℝ ↦ (z ^ 2 - z ^ 3) * c) x =
      ((2 * x ^ (1 / 5 : ℝ) - 5 * x ^ (6 / 5 : ℝ)) / Real.Gamma (6 / 5 : ℝ)) * c := by
  rw [MeasureTheory.caputoDerivOrder_def]
  have hfun : iteratedDeriv 2 (fun z : ℝ ↦ (z ^ 2 - z ^ 3) * c) =
      (fun z : ℝ ↦ 2 * c) - (6 * c) • (fun z : ℝ ↦ (z - 0) ^ (1 : ℝ)) := by
    ext z
    rw [iteratedDeriv_two_poly_mul]
    simp [Real.rpow_one]
    ring
  rw [show ((2 : ℕ) : ℝ) - 9 / 5 = 1 / 5 by norm_num, hfun]
  have hint1 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 5 : ℝ) 0 (fun _ : ℝ ↦ 2 * c) x :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const
  have hint2 : MeasureTheory.RiemannLiouvilleIntegrable (1 / 5 : ℝ) 0
      ((6 * c) • fun z : ℝ ↦ (z - 0) ^ (1 : ℝ)) x :=
    MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
      (((Real.continuous_rpow_const zero_le_one).comp
        (continuous_id.sub continuous_const)).continuousOn.const_smul (6 * c))
  rw [MeasureTheory.riemannLiouvilleIntegral_sub hint1 hint2,
    MeasureTheory.riemannLiouvilleIntegral_const (by norm_num) hx.le (2 * c),
    MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) hx]
  have hG11 : Real.Gamma (6 / 5 + 1 : ℝ) = (6 / 5 : ℝ) * Real.Gamma (6 / 5 : ℝ) :=
    Real.Gamma_add_one (by norm_num)
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by norm_num
  have hG65_ne : Real.Gamma (6 / 5 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  simp only [sub_zero, smul_eq_mul]
  rw [show (1 / 5 + 1 : ℝ) = 6 / 5 by norm_num, hG11, hG2]
  field_simp [hG65_ne]

/-- Non-vacuity witness for fractional-order PDEs: `sampleExample1Sol` satisfies
`IsFractionalPDESolution` for the $\alpha = 1.8$ Caputo PDE `sampleExample1PDE`. -/
theorem isFractionalPDESolution_sampleExample1 :
    IsFractionalPDESolution sampleExample1PDE sampleExample1Sol := by
  rw [isFractionalPDESolution_iff]
  refine ⟨fun t _ht x hx ↦ ?_, fun x _hx ↦ ?_, fun t _ht ↦ ?_⟩
  · have ht_deriv : HasDerivAt (fun τ ↦ sampleExample1Sol τ x)
        (-((x ^ 2 - x ^ 3) * Real.exp (-t))) t := by
      have hrexp : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      simpa [sampleExample1Sol, mul_neg] using hrexp.const_mul (x ^ 2 - x ^ 3)
    have hspatial_cd : ContDiff ℝ ⊤ (fun y ↦ (y ^ 2 - y ^ 3) * Real.exp (-t)) :=
      ((contDiff_id.pow 2).sub (contDiff_id.pow 3)).mul contDiff_const
    refine ⟨ht_deriv.differentiableAt, hspatial_cd.contDiffAt.of_le le_top, ?_⟩
    rw [ht_deriv.deriv, pdeSpatialRhs_def]
    simp only [sampleExample1PDE, zero_mul, zero_add]
    have hcap : MeasureTheory.caputoDerivCeil (9 / 5 : ℝ) 0 (sampleExample1Sol t) x =
        ((2 * x ^ (1 / 5 : ℝ) - 5 * x ^ (6 / 5 : ℝ)) / Real.Gamma (6 / 5 : ℝ)) *
          Real.exp (-t) := by
      rw [MeasureTheory.caputoDerivCeil_eq_caputoDerivOrder (n := 2) (by norm_num) (by norm_num)]
      exact caputoDerivOrder_two_poly_mul hx.1
    rw [hcap]
    have hG65_ne : Real.Gamma (6 / 5 : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hr1 : x ^ (9 / 5 : ℝ) * x ^ (1 / 5 : ℝ) = x ^ 2 := by
      rw [← Real.rpow_add hx.1, show (9 / 5 + 1 / 5 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hr2 : x ^ (9 / 5 : ℝ) * x ^ (6 / 5 : ℝ) = x ^ 3 := by
      rw [← Real.rpow_add hx.1, show (9 / 5 + 6 / 5 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      -((x ^ 2 - x ^ 3) * Real.exp (-t))
          = ((2 * x ^ 2 - 5 * x ^ 3) + (6 * x ^ 3 - 3 * x ^ 2)) * Real.exp (-t) := by ring
      _ = (2 * (x ^ (9 / 5 : ℝ) * x ^ (1 / 5 : ℝ)) -
            5 * (x ^ (9 / 5 : ℝ) * x ^ (6 / 5 : ℝ))) * Real.exp (-t) +
            (6 * x ^ 3 - 3 * x ^ 2) * Real.exp (-t) := by rw [hr1, hr2]; ring
      _ = Real.Gamma (6 / 5 : ℝ) * x ^ (9 / 5 : ℝ) *
            (((2 * x ^ (1 / 5 : ℝ) - 5 * x ^ (6 / 5 : ℝ)) / Real.Gamma (6 / 5 : ℝ)) *
              Real.exp (-t)) +
            (6 * x ^ 3 - 3 * x ^ 2) * Real.exp (-t) := by
          field_simp [hG65_ne]
  · simp [sampleExample1Sol, sampleExample1PDE]
  · simp [sampleExample1Sol, sampleExample1PDE]

end PDEProblem

/-! ### 2. Iterated Caputo Derivatives and Regularity Classes (A1)–(A2) -/

section CaputoRegularity

/-- For every $k \ge 1$, the $k$-fold iterated Caputo derivative of a constant vanishes. -/
@[simp]
theorem iterCaputoDeriv_const {k : ℕ} (hk : 1 ≤ k) (α a c : ℝ) :
    iterCaputoDeriv k α a (fun _ ↦ c) = 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with hm | hm
    · rw [← hm, iterCaputoDeriv_succ, iterCaputoDeriv_zero]
      ext x
      exact MeasureTheory.caputoDeriv_const α a c x
    · rw [iterCaputoDeriv_succ, ih hm]
      ext x
      exact MeasureTheory.caputoDeriv_const α a 0 x

/-- For every $k \in \mathbb{N}$, the $k$-fold iterated Caputo derivative of the zero function is
zero. -/
theorem iterCaputoDeriv_zero_fun (k : ℕ) (α a : ℝ) :
    iterCaputoDeriv k α a 0 = 0 := by
  cases k with
  | zero => rfl
  | succ m => exact iterCaputoDeriv_const (Nat.succ_pos m) α a 0

/-- Any function continuous on $[a, 1]$ with $a \le 0$ and $\alpha > 0$ belongs to
$\mathcal{I}_\alpha([0, 1])$. -/
theorem continuousOn_isFractionalIntegrableClass {α a : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : a ≤ 0) (hf : ContinuousOn f (Icc a 1)) :
    IsFractionalIntegrableClass α a f :=
  (isFractionalIntegrableClass_iff α a f).mpr
    ⟨hf.mono (Icc_subset_Icc_left ha), fun _x hx ↦
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
        (hf.mono (Icc_subset_Icc_right hx.2))⟩

/-- Every constant function satisfies `(A1)` for any $\alpha > 0$ and $a \le 0$. -/
theorem isCaputoTaylorClassA1_const {α a : ℝ} (hα : 0 < α) (ha : a ≤ 0) (c : ℝ) :
    IsCaputoTaylorClassA1 α a (fun _ ↦ c) := by
  rw [isCaputoTaylorClassA1_iff]
  intro k hk
  have hk1 : 1 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  rw [iterCaputoDeriv_const hk1]
  exact ⟨continuousOn_const, continuousOn_isFractionalIntegrableClass hα ha continuousOn_const⟩

/-- Every constant function satisfies `(A2)` for all $\alpha, a \in \mathbb{R}$. -/
theorem isCaputoTaylorClassA2_const (α a c : ℝ) :
    IsCaputoTaylorClassA2 α a (fun _ ↦ c) := by
  rw [isCaputoTaylorClassA2_iff, iterCaputoDeriv_const (by omega)]
  exact continuousOn_const

/-- Explicit evaluation $D_0^{1/2}(t \mapsto t^{1/2})(x) = \Gamma(3/2)$ for every $x > 0$. -/
theorem caputoDeriv_half_rpow_half {x : ℝ} (hx : 0 < x) :
    MeasureTheory.caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) x =
      Real.Gamma (3 / 2 : ℝ) := by
  have hcongr : MeasureTheory.caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) x =
      MeasureTheory.caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (1 / 2 : ℝ)) x := by
    rw [← MeasureTheory.caputoDerivOrder_one, ← MeasureTheory.caputoDerivOrder_one]
    exact MeasureTheory.caputoDerivOrder_congr fun t _ ↦ by simp
  rw [hcongr, MeasureTheory.caputoDeriv_sub_rpow (by norm_num) (by norm_num) hx,
    show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num,
    show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num,
    show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num,
    Real.Gamma_one, div_one, Real.rpow_zero, mul_one]

/-- Because $D_0^{1/2}(t \mapsto t^{1/2})(0) = 0$ while
$D_0^{1/2}(t \mapsto t^{1/2})(x) = \Gamma(3/2) > 0$ for $x > 0$, $t \mapsto t^{1/2}$ has a jump
discontinuity at $0$ after one half-derivative and hence fails condition `(A1)`. -/
theorem not_isCaputoTaylorClassA1_rpow_half :
    ¬ IsCaputoTaylorClassA1 (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) := by
  intro hA1
  rw [isCaputoTaylorClassA1_iff] at hA1
  have hcont : ContinuousOn (iterCaputoDeriv 1 (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)))
      (Icc (0 : ℝ) 1) :=
    (hA1 1 (by simp)).1
  have htend_rhs : Tendsto (fun _ : ℝ ↦ Real.Gamma (3 / 2 : ℝ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.Gamma (3 / 2 : ℝ))) :=
    tendsto_const_nhds
  have hlim_zero : Tendsto (iterCaputoDeriv 1 (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : iterCaputoDeriv 1 (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 = 0 := by
      rw [iterCaputoDeriv_succ, iterCaputoDeriv_zero, ← MeasureTheory.caputoDerivOrder_one,
        MeasureTheory.caputoDerivOrder_same]
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
      exact nhdsWithin_mono 0 Ioo_subset_Icc_self
    have hwithin := (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hle
    simpa only [h0] using hwithin
  have htend_lhs : Tendsto (iterCaputoDeriv 1 (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.Gamma (3 / 2 : ℝ))) := by
    refine htend_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [iterCaputoDeriv_succ, iterCaputoDeriv_zero, caputoDeriv_half_rpow_half hx]
  have heq : (0 : ℝ) = Real.Gamma (3 / 2 : ℝ) := tendsto_nhds_unique hlim_zero htend_lhs
  have hpos : (0 : ℝ) < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  linarith

private lemma caputoDeriv_of_eq_mul_rpow_on_Ioi {α β c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hαβ : α < β) {f : ℝ → ℝ} (hf : ∀ x > 0, f x = c * x ^ β) :
    ∀ x ≥ 0, MeasureTheory.caputoDeriv α 0 f x =
      (c * Real.Gamma (β + 1) / Real.Gamma (β + 1 - α)) * x ^ (β - α) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [← MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDerivOrder_same,
      Real.zero_rpow (sub_pos.mpr hαβ).ne', mul_zero]
  · have hcongr : MeasureTheory.caputoDeriv α 0 f x =
        MeasureTheory.caputoDeriv α 0 (c • fun t : ℝ ↦ (t - 0) ^ β) x := by
      rw [← MeasureTheory.caputoDerivOrder_one, ← MeasureTheory.caputoDerivOrder_one]
      exact MeasureTheory.caputoDerivOrder_congr fun t ht ↦ by
        simpa [sub_zero, smul_eq_mul] using hf t ht.1
    rw [hcongr, ← MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDerivOrder_const_smul,
      MeasureTheory.caputoDerivOrder_one,
      MeasureTheory.caputoDeriv_sub_rpow hα1 (hα0.trans hαβ) hx_pos]
    simp only [sub_zero, smul_eq_mul]
    ring

private lemma iterCaputoDeriv_pow_three_one {x : ℝ} (hx : 0 ≤ x) :
    iterCaputoDeriv 1 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) x =
      (Real.Gamma (4 : ℝ) / Real.Gamma (7 / 2 : ℝ)) * x ^ (5 / 2 : ℝ) := by
  rw [iterCaputoDeriv_succ, iterCaputoDeriv_zero]
  have h := caputoDeriv_of_eq_mul_rpow_on_Ioi (α := 1 / 2) (β := 3) (c := 1)
    (f := fun t : ℝ ↦ t ^ 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t _ ↦ by rw [one_mul]; exact (Real.rpow_natCast t 3).symm) x hx
  rw [one_mul, show (3 + 1 : ℝ) = 4 by norm_num,
    show (4 - 1 / 2 : ℝ) = 7 / 2 by norm_num,
    show (3 - 1 / 2 : ℝ) = 5 / 2 by norm_num] at h
  exact h

private lemma iterCaputoDeriv_pow_three_two {x : ℝ} (hx : 0 ≤ x) :
    iterCaputoDeriv 2 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) x =
      (Real.Gamma (4 : ℝ) / Real.Gamma (3 : ℝ)) * x ^ (2 : ℝ) := by
  rw [iterCaputoDeriv_succ]
  have h := caputoDeriv_of_eq_mul_rpow_on_Ioi (α := 1 / 2) (β := 5 / 2)
    (c := Real.Gamma 4 / Real.Gamma (7 / 2)) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ iterCaputoDeriv_pow_three_one ht.le) x hx
  have hG72 : Real.Gamma (7 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num,
    show (7 / 2 - 1 / 2 : ℝ) = 3 by norm_num,
    show (5 / 2 - 1 / 2 : ℝ) = 2 by norm_num,
    div_mul_cancel₀ _ hG72] at h
  exact h

private lemma iterCaputoDeriv_pow_three_three {x : ℝ} (hx : 0 ≤ x) :
    iterCaputoDeriv 3 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) x =
      (Real.Gamma (4 : ℝ) / Real.Gamma (5 / 2 : ℝ)) * x ^ (3 / 2 : ℝ) := by
  rw [iterCaputoDeriv_succ]
  have h := caputoDeriv_of_eq_mul_rpow_on_Ioi (α := 1 / 2) (β := 2)
    (c := Real.Gamma 4 / Real.Gamma 3) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ iterCaputoDeriv_pow_three_two ht.le) x hx
  have hG3 : Real.Gamma (3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show (2 + 1 : ℝ) = 3 by norm_num,
    show (3 - 1 / 2 : ℝ) = 5 / 2 by norm_num,
    show (2 - 1 / 2 : ℝ) = 3 / 2 by norm_num,
    div_mul_cancel₀ _ hG3] at h
  exact h

private lemma iterCaputoDeriv_pow_three_four {x : ℝ} (hx : 0 ≤ x) :
    iterCaputoDeriv 4 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) x =
      (Real.Gamma (4 : ℝ) / Real.Gamma (2 : ℝ)) * x ^ (1 : ℝ) := by
  rw [iterCaputoDeriv_succ]
  have h := caputoDeriv_of_eq_mul_rpow_on_Ioi (α := 1 / 2) (β := 3 / 2)
    (c := Real.Gamma 4 / Real.Gamma (5 / 2)) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht ↦ iterCaputoDeriv_pow_three_three ht.le) x hx
  have hG52 : Real.Gamma (5 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num,
    show (5 / 2 - 1 / 2 : ℝ) = 2 by norm_num,
    show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num,
    div_mul_cancel₀ _ hG52] at h
  exact h

/-- Non-constant, nonzero-derivative witness for `(A1)`: $u(x) = x^3$ satisfies
`IsCaputoTaylorClassA1 (1 / 2) 0 u` and has nonzero iterated Caputo derivatives at $x = 1$. -/
theorem isCaputoTaylorClassA1_pow_three :
    IsCaputoTaylorClassA1 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) ∧
      ∀ k ∈ ({1, 2, 3} : Finset ℕ), iterCaputoDeriv k (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) 1 ≠ 0 := by
  have hcont_rpow : ∀ p : ℝ, 0 ≤ p → ∀ c : ℝ, ContinuousOn (fun x : ℝ ↦ c * x ^ p) (Icc 0 1) :=
    fun p hp c ↦ continuousOn_const.mul (Real.continuous_rpow_const hp).continuousOn
  have h1 : ContinuousOn (iterCaputoDeriv 1 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3)) (Icc 0 1) :=
    (hcont_rpow (5 / 2) (by norm_num) _).congr fun x hx ↦ iterCaputoDeriv_pow_three_one hx.1
  have h2 : ContinuousOn (iterCaputoDeriv 2 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3)) (Icc 0 1) :=
    (hcont_rpow 2 (by norm_num) _).congr fun x hx ↦ iterCaputoDeriv_pow_three_two hx.1
  have h3 : ContinuousOn (iterCaputoDeriv 3 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3)) (Icc 0 1) :=
    (hcont_rpow (3 / 2) (by norm_num) _).congr fun x hx ↦ iterCaputoDeriv_pow_three_three hx.1
  rw [isCaputoTaylorClassA1_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨h1, continuousOn_isFractionalIntegrableClass (by norm_num) le_rfl h1⟩
    · exact ⟨h2, continuousOn_isFractionalIntegrableClass (by norm_num) le_rfl h2⟩
    · exact ⟨h3, continuousOn_isFractionalIntegrableClass (by norm_num) le_rfl h3⟩
  · have hG4 : (0 : ℝ) < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [iterCaputoDeriv_pow_three_one zero_le_one, Real.one_rpow, mul_one]
      exact div_ne_zero hG4.ne' (Real.Gamma_pos_of_pos (by norm_num)).ne'
    · rw [iterCaputoDeriv_pow_three_two zero_le_one, Real.one_rpow, mul_one]
      exact div_ne_zero hG4.ne' (Real.Gamma_pos_of_pos (by norm_num)).ne'
    · rw [iterCaputoDeriv_pow_three_three zero_le_one, Real.one_rpow, mul_one]
      exact div_ne_zero hG4.ne' (Real.Gamma_pos_of_pos (by norm_num)).ne'

/-- Non-constant, nonzero-derivative witness for `(A2)`: $u(x) = x^3$ satisfies
`IsCaputoTaylorClassA2 (1 / 2) 0 u` and has nonzero fourth iterated Caputo derivative at $x = 1$. -/
theorem isCaputoTaylorClassA2_pow_three :
    IsCaputoTaylorClassA2 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) ∧
      iterCaputoDeriv 4 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3) 1 ≠ 0 := by
  have hcont : ContinuousOn (iterCaputoDeriv 4 (1 / 2) 0 (fun t : ℝ ↦ t ^ 3)) (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_rpow_const zero_le_one).continuousOn).congr
      fun x hx ↦ iterCaputoDeriv_pow_three_four hx.1
  rw [isCaputoTaylorClassA2_iff]
  refine ⟨hcont, ?_⟩
  rw [iterCaputoDeriv_pow_three_four zero_le_one, Real.one_rpow, mul_one]
  exact div_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
    (Real.Gamma_pos_of_pos (by norm_num)).ne'

end CaputoRegularity

/-! ### 3. Non-Uniform Grids and Star Stencils -/

section GridAndStencil

namespace NonUniformGrid

variable {N : ℕ} (G : NonUniformGrid N)

/-- Every grid node lies in $[0, 1]$. -/
theorem node_mem_Icc (i : Fin (N + 2)) : G.node i ∈ Icc (0 : ℝ) 1 :=
  ⟨G.node_zero ▸ G.strictMono.monotone (Fin.zero_le i),
    G.node_last ▸ G.strictMono.monotone (Fin.le_last i)⟩

/-- Every grid node is nonnegative. -/
theorem node_nonneg (i : Fin (N + 2)) : 0 ≤ G.node i :=
  (G.node_mem_Icc i).1

/-- Every grid node is at most $1$. -/
theorem node_le_one (i : Fin (N + 2)) : G.node i ≤ 1 :=
  (G.node_mem_Icc i).2

/-- Every interior grid node ($0 < i < N + 1$) lies in $(0, 1)$. -/
theorem node_mem_Ioo {i : Fin (N + 2)} (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) :
    G.node i ∈ Ioo (0 : ℝ) 1 :=
  ⟨G.node_zero ▸ G.strictMono (Fin.mk_lt_mk.mpr hi₀),
    G.node_last ▸ G.strictMono (Fin.mk_lt_mk.mpr hi₁)⟩

/-- Grid nodes are pairwise distinct. -/
theorem node_injective : Function.Injective G.node :=
  G.strictMono.injective

end NonUniformGrid

/-- Concrete $5$-node non-uniform grid $\{0, 0.2, 0.45, 0.75, 1\}$ on $[0, 1]$ ($N = 3$). -/
@[expose] noncomputable def sampleNonUniformGrid : NonUniformGrid 3 where
  node := ![0, 0.2, 0.45, 0.75, 1]
  strictMono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> norm_num
  node_zero := by norm_num
  node_last := by simp [Fin.last]

namespace StarStencil

/-- An empty star stencil ($s = 0$) has radius $0$. -/
@[simp]
theorem maxRadius_zero (S : StarStencil 0) : S.maxRadius = 0 := by
  simp [maxRadius_def]

/-- Each neighbor's absolute offset is bounded by `S.maxRadius`. -/
theorem abs_offset_le_maxRadius {s : ℕ} (S : StarStencil s) (i : Fin s) :
    |S.offset i| ≤ S.maxRadius := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
  rw [maxRadius_def]
  split_ifs
  exact Finset.le_sup' (fun j ↦ |S.offset j|) (Finset.mem_univ i)

/-- The maximum stencil radius is always nonnegative. -/
theorem maxRadius_nonneg {s : ℕ} (S : StarStencil s) : 0 ≤ S.maxRadius := by
  rw [maxRadius_def]
  split_ifs with hs
  · exact (abs_nonneg _).trans
      (Finset.le_sup' (fun j ↦ |S.offset j|) (Finset.mem_univ ⟨0, hs⟩))
  · exact le_rfl

/-- A non-degenerate star stencil has strictly positive radius. -/
theorem maxRadius_pos_of_isNonDegenerate {s : ℕ} {S : StarStencil s}
    (hS : S.IsNonDegenerate) : 0 < S.maxRadius := by
  rw [isNonDegenerate_iff] at hS
  obtain ⟨i, _, _, _, _, hni, _, _⟩ := hS
  have hpos : 0 < |S.offset i| := abs_pos.mpr (sub_ne_zero.mpr hni)
  exact hpos.trans_le (S.abs_offset_le_maxRadius i)

/-- Any star stencil contained in $[0, 1]$ has `maxRadius ≤ 1`. -/
theorem maxRadius_le_one_of_inUnitInterval {s : ℕ} {S : StarStencil s}
    (hS : S.InUnitInterval) : S.maxRadius ≤ 1 := by
  rw [inUnitInterval_iff] at hS
  rw [maxRadius_def]
  split_ifs
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [offset_def, abs_sub_le_iff]
    constructor <;> linarith [hS.1.1, hS.1.2, (hS.2 i).1, (hS.2 i).2]
  · exact zero_le_one

/-- Central node of `StarStencil.twoSided`. -/
@[simp]
theorem twoSided_center {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    (twoSided G i hi₀ hi₁ w).center = G.node i :=
  rfl

/-- Left neighbor node of `StarStencil.twoSided`. -/
@[simp]
theorem twoSided_nbr_zero {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    (twoSided G i hi₀ hi₁ w).nbr 0 = G.node ⟨i.1 - 1, by omega⟩ :=
  rfl

/-- Right neighbor node of `StarStencil.twoSided`. -/
@[simp]
theorem twoSided_nbr_one {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    (twoSided G i hi₀ hi₁ w).nbr 1 = G.node ⟨i.1 + 1, by omega⟩ :=
  rfl

/-- Weight vector of `StarStencil.twoSided`. -/
@[simp]
theorem twoSided_weight {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    (twoSided G i hi₀ hi₁ w).weight = w :=
  rfl

/-- The left offset of a two-sided interior stencil is strictly negative. -/
theorem offset_twoSided_zero_neg {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    (twoSided G i hi₀ hi₁ w).offset 0 < 0 := by
  rw [offset_def, twoSided_nbr_zero, twoSided_center, sub_neg]
  exact G.strictMono (Fin.mk_lt_mk.mpr (by omega))

/-- The right offset of a two-sided interior stencil is strictly positive. -/
theorem offset_twoSided_one_pos {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    0 < (twoSided G i hi₀ hi₁ w).offset 1 := by
  rw [offset_def, twoSided_nbr_one, twoSided_center, sub_pos]
  exact G.strictMono (Fin.mk_lt_mk.mpr (by omega))

/-- Every two-sided interior stencil with nonzero weights is non-degenerate. -/
theorem isNonDegenerate_twoSided {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) {w : Fin 2 → ℝ}
    (hw₀ : w 0 ≠ 0) (hw₁ : w 1 ≠ 0) :
    (twoSided G i hi₀ hi₁ w).IsNonDegenerate := by
  rw [isNonDegenerate_iff]
  refine ⟨0, 1, by decide, hw₀, hw₁, ?_, ?_, ?_⟩
  · exact (G.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne
  · exact (G.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne'
  · exact (G.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne

/-- Every two-sided interior stencil on a `NonUniformGrid` lies in $[0, 1]$. -/
theorem inUnitInterval_twoSided {N : ℕ} (G : NonUniformGrid N) (i : Fin (N + 2))
    (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1) (w : Fin 2 → ℝ) :
    (twoSided G i hi₀ hi₁ w).InUnitInterval := by
  rw [inUnitInterval_iff]
  refine ⟨G.node_mem_Icc i, fun k ↦ ?_⟩
  fin_cases k
  · exact G.node_mem_Icc _
  · exact G.node_mem_Icc _

/-- Concrete non-degenerate two-sided star stencil centered at $x^{(1)} = 0.2$ of
`sampleNonUniformGrid` with unit weights. -/
@[expose] noncomputable def sampleTwoSidedStencil : StarStencil 2 :=
  twoSided sampleNonUniformGrid ⟨1, by omega⟩ (by decide) (by decide) (fun _ ↦ 1)

/-- Non-vacuity witness: `sampleTwoSidedStencil` is non-degenerate and lies in $[0, 1]$. -/
theorem sampleTwoSidedStencil_isNonDegenerate_and_inUnitInterval :
    sampleTwoSidedStencil.IsNonDegenerate ∧ sampleTwoSidedStencil.InUnitInterval :=
  ⟨isNonDegenerate_twoSided sampleNonUniformGrid ⟨1, by omega⟩ (by decide) (by decide)
      one_ne_zero one_ne_zero,
    inUnitInterval_twoSided sampleNonUniformGrid ⟨1, by omega⟩ (by decide) (by decide) _⟩

end StarStencil

end GridAndStencil

end Papers.arxiv_2509_12209

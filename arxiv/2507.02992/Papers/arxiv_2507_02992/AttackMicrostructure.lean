module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2507_02992.GoverningEquations
public import Papers.arxiv_2507_02992.InnerPelotonLayer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Attack Microstructure: Outer Post-Escape Transition Layer

This module formalizes under standard Lean axioms the outer post-escape boundary-layer dynamics of
J. Chico-Vázquez and I. M. Griffiths, *A mathematical model for optimal breakaways in cycling:
balancing energy expenditure and crash risk* (`arXiv:2507.02992v1`, `cycling_project.tex`,
Appendix A, lines 705–725, eqs. (40)–(41)), while re-exporting
`Papers.arxiv_2507_02992.InnerPelotonLayer` (covering the inner peloton-transit boundary layer,
eqs. (38)–(39)):

1. **Outer post-escape displacement and velocity equations**: outer displacement and velocity
   differential equations on the `O(ε)` post-escape timescale (eq. (40)), exact equivalence between
   displacement and velocity formulations (`isOuterDisplacementSolution_iff_velocity`), and exact
   rescaling equivalence with `IsDimlessRiderTrajectory` under `t = t_a + ε τ` and
   `x(t) = x_a + ε τ + ε X((t - t_a) / ε)` (`isDimlessRiderTrajectory_outer_rescaled_iff`).
2. **Analysis of the printed Bernoulli formula**: closed-form Bernoulli velocity expression
   `paperOuterVelocity` (eq. (41)), proof of the linear-propulsion Bernoulli equation it satisfies
   (`hasDerivAt_paperOuterVelocity`), its `P_i / C_d(0)` large-time limit
   (`tendsto_paperOuterVelocity_atTop`), and general plus benchmark counterexamples showing its
   failure to solve `IsOuterVelocitySolution` whenever `v_f ≠ 1`
   (`paperOuterVelocity_not_isOuterVelocitySolution` and
   `paperOuterVelocity_benchmark_discrepancy`).
3. **Repaired potential, implicit first integral, and global asymptotic convergence**: logarithmic
   and arctangent potential `outerVelocityPotential`, exact first-integral conservation
   (`outerVelocity_implicit_solution`), and global existence, uniqueness, strict monotonicity, and
   asymptotic convergence to `(P_i / C_d(0))^{1/3}` on `[0, ∞)` for every initial exit speed
   `v_f > 0` (`outerVelocitySolution`, `existsUnique_isOuterVelocitySolution`, and
   `tendsto_outerVelocitySolution_atTop`).

## Main declarations

* `Papers.arxiv_2507_02992.IsOuterDisplacementSolution`,
  `Papers.arxiv_2507_02992.IsOuterVelocitySolution`,
  `Papers.arxiv_2507_02992.isOuterDisplacementSolution_iff_velocity`,
  `Papers.arxiv_2507_02992.isDimlessRiderTrajectory_outer_rescaled_iff` — outer transition-layer
  displacement and velocity ODEs and exact `O(ε)` rescaling equivalence.
* `Papers.arxiv_2507_02992.paperOuterVelocity`,
  `Papers.arxiv_2507_02992.hasDerivAt_paperOuterVelocity`,
  `Papers.arxiv_2507_02992.tendsto_paperOuterVelocity_atTop`,
  `Papers.arxiv_2507_02992.paperOuterVelocity_not_isOuterVelocitySolution`,
  `Papers.arxiv_2507_02992.paperOuterVelocity_benchmark_discrepancy` — Bernoulli velocity formula
  (eq. (41)), the ODE and limit it satisfies, and general plus benchmark counterexamples to the
  outer velocity ODE.
* `Papers.arxiv_2507_02992.outerVelocityPotential`,
  `Papers.arxiv_2507_02992.hasDerivAt_outerVelocityPotential`,
  `Papers.arxiv_2507_02992.outerVelocity_implicit_solution`,
  `Papers.arxiv_2507_02992.outerVelocitySolution`,
  `Papers.arxiv_2507_02992.existsUnique_isOuterVelocitySolution`,
  `Papers.arxiv_2507_02992.tendsto_outerVelocitySolution_atTop` — repaired implicit potential,
  first integral, global unique smooth solution on `[0, ∞)`, and convergence to
  `(P_i / C_d(0))^{1/3}`.

## Source correspondence

* `cycling_project.tex`, Appendix A (lines 705–725, eqs. (40)–(41)):
  `IsOuterDisplacementSolution` and `IsOuterVelocitySolution` (eq. (40), lines 706–710),
  `paperOuterVelocity` (eq. (41), lines 711–714), `outerVelocityPotential`,
  `outerVelocitySolution`, `existsUnique_isOuterVelocitySolution`, and
  `tendsto_outerVelocitySolution_atTop` (lines 708–715); inner peloton-transit declarations
  (lines 693–704, eqs. (38)–(39)) are formalized in `Papers.arxiv_2507_02992.InnerPelotonLayer`.

## Formalization Notes

* **Outer post-escape velocity solution and equilibrium limit (`cycling_project.tex`, Appendix A,
  eqs. (40)–(41), lines 708–714)**: after rewriting the outer displacement equation
  `m_i X_i'' = P_i (1 + X_i')^{-1} - C_{d,i}(0) (1 + X_i')^2` (eq. (40)) in terms of
  `v_i = 1 + X_i'`, the closed-form expression `paperOuterVelocity` printed in eq. (41) solves the
  Bernoulli equation `m_i v_i' = P_i v_i - C_d(0) v_i^2` (`hasDerivAt_paperOuterVelocity`) and
  tends to `v_∞ = P_i / C_d(0)` (`tendsto_paperOuterVelocity_atTop`), rather than solving the
  reciprocal-power equation `m_i v_i' = P_i v_i^{-1} - C_d(0) v_i^2` whose equilibrium is the
  main-text solo attack speed `v_a = (P_i / C_d(0))^{1/3}`
  (`paperOuterVelocity_not_isOuterVelocitySolution` and `paperOuterVelocity_benchmark_discrepancy`).
  Theorems `outerVelocity_implicit_solution`, `existsUnique_isOuterVelocitySolution`, and
  `tendsto_outerVelocitySolution_atTop` establish the exact implicit potential and unique global
  solution converging to `(P_i / C_d(0))^{1/3}`.
-/

public section

namespace Papers.arxiv_2507_02992

/-! ### Outer Post-Escape Transition Layer -/

/-- Outer post-escape displacement differential equation predicate on `s`: `dX/dτ = u`,
`1 + u > 0`, and `m * du/dτ = pAttack * (1 + u)⁻¹ - cZero * (1 + u)^2`. -/
def IsOuterDisplacementSolution (m pAttack cZero : ℝ) (X u : ℝ → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ τ ∈ s, 0 < 1 + u τ ∧ HasDerivAt X (u τ) τ ∧
    ∃ a, HasDerivAt u a τ ∧
      m * a = pAttack * (1 + u τ)⁻¹ - cZero * (1 + u τ) ^ 2

/-- Definitional unfolding of `IsOuterDisplacementSolution`. -/
theorem isOuterDisplacementSolution_def (m pAttack cZero : ℝ) (X u : ℝ → ℝ) (s : Set ℝ) :
    IsOuterDisplacementSolution m pAttack cZero X u s =
      (∀ τ ∈ s, 0 < 1 + u τ ∧ HasDerivAt X (u τ) τ ∧
        ∃ a, HasDerivAt u a τ ∧
          m * a = pAttack * (1 + u τ)⁻¹ - cZero * (1 + u τ) ^ 2) := by rfl

/-- Logical unfolding equivalence for `IsOuterDisplacementSolution`. -/
theorem isOuterDisplacementSolution_iff (m pAttack cZero : ℝ) (X u : ℝ → ℝ) (s : Set ℝ) :
    IsOuterDisplacementSolution m pAttack cZero X u s ↔
      ∀ τ ∈ s, 0 < 1 + u τ ∧ HasDerivAt X (u τ) τ ∧
        ∃ a, HasDerivAt u a τ ∧
          m * a = pAttack * (1 + u τ)⁻¹ - cZero * (1 + u τ) ^ 2 := by rfl

/-- Outer post-escape velocity differential equation predicate on `s`: `0 < v τ` and
`dv/dτ = (pAttack * (v τ)⁻¹ - cZero * (v τ)^2) / m`. -/
def IsOuterVelocitySolution (m pAttack cZero : ℝ) (v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ τ ∈ s, 0 < v τ ∧
    HasDerivAt v ((pAttack * (v τ)⁻¹ - cZero * (v τ) ^ 2) / m) τ

/-- Definitional unfolding of `IsOuterVelocitySolution`. -/
theorem isOuterVelocitySolution_def (m pAttack cZero : ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    IsOuterVelocitySolution m pAttack cZero v s =
      (∀ τ ∈ s, 0 < v τ ∧
        HasDerivAt v ((pAttack * (v τ)⁻¹ - cZero * (v τ) ^ 2) / m) τ) := by rfl

/-- Logical unfolding equivalence for `IsOuterVelocitySolution`. -/
theorem isOuterVelocitySolution_iff (m pAttack cZero : ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    IsOuterVelocitySolution m pAttack cZero v s ↔
      ∀ τ ∈ s, 0 < v τ ∧
        HasDerivAt v ((pAttack * (v τ)⁻¹ - cZero * (v τ) ^ 2) / m) τ := by rfl

/-- Exact equivalence between `IsOuterDisplacementSolution` and `IsOuterVelocitySolution` via
`v(τ) = 1 + u(τ)` when `m ≠ 0`. -/
theorem isOuterDisplacementSolution_iff_velocity {m pAttack cZero : ℝ} (hm : m ≠ 0)
    (X u : ℝ → ℝ) (s : Set ℝ) :
    IsOuterDisplacementSolution m pAttack cZero X u s ↔
      (∀ τ ∈ s, HasDerivAt X (u τ) τ) ∧
        IsOuterVelocitySolution m pAttack cZero (fun τ ↦ 1 + u τ) s := by
  constructor
  · intro h
    refine ⟨fun τ hτ ↦ (h τ hτ).2.1, fun τ hτ ↦ ?_⟩
    rcases h τ hτ with ⟨hv_pos, _, a, hu_deriv, hode⟩
    have ha : a = (pAttack * (1 + u τ)⁻¹ - cZero * (1 + u τ) ^ 2) / m := by
      rw [← hode, mul_div_cancel_left₀ _ hm]
    refine ⟨hv_pos, ?_⟩
    rw [← ha]; exact hu_deriv.const_add 1
  · rintro ⟨hX, hv⟩ τ hτ
    rcases hv τ hτ with ⟨hv_pos, hv_deriv⟩
    have hu_deriv : HasDerivAt u
        ((pAttack * (1 + u τ)⁻¹ - cZero * (1 + u τ) ^ 2) / m) τ := by
      simpa using hv_deriv.sub_const 1
    exact ⟨hv_pos, hX τ hτ, _, hu_deriv, mul_div_cancel₀ _ hm⟩

/-- Exact `O(ε)` rescaling equivalence between the outer displacement equation on `s` and
`IsDimlessRiderTrajectory` under `t = t_a + ε τ` and `x(t) = x_a + ε τ + ε X((t - t_a) / ε)`. -/
theorem isDimlessRiderTrajectory_outer_rescaled_iff
    {ε m pAttack cZero t_a x_a : ℝ} (hε : 0 < ε) (X u : ℝ → ℝ) (s : Set ℝ) :
    IsDimlessRiderTrajectory ε m cZero (fun _ ↦ pAttack)
        (fun t ↦ x_a + ε * ((t - t_a) / ε) + ε * X ((t - t_a) / ε))
        (fun t ↦ 1 + u ((t - t_a) / ε))
        ((fun τ ↦ t_a + ε * τ) '' s) ↔
      IsOuterDisplacementSolution m pAttack cZero X u s := by
  have hε0 : ε ≠ 0 := hε.ne'
  rw [isDimlessRiderTrajectory_iff, isOuterDisplacementSolution_iff, Set.forall_mem_image]
  refine forall₂_congr fun τ _ ↦ ?_
  have htau : (t_a + ε * τ - t_a) / ε = τ := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ τ hε0]
  have hinner : HasDerivAt (fun t ↦ (t - t_a) / ε) ε⁻¹ (t_a + ε * τ) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t_a) 1 (t_a + ε * τ) :=
      (hasDerivAt_id (t_a + ε * τ)).sub_const t_a
    simpa only [one_div] using hsub.div_const ε
  have hx_iff :
      HasDerivAt (fun t ↦ x_a + ε * ((t - t_a) / ε) + ε * X ((t - t_a) / ε))
        (1 + u τ) (t_a + ε * τ) ↔
      HasDerivAt X (u τ) τ := by
    have hlin : HasDerivAt (fun t ↦ x_a + ε * ((t - t_a) / ε)) 1 (t_a + ε * τ) := by
      simpa [mul_inv_cancel₀ hε0] using (hinner.const_mul ε).const_add x_a
    constructor
    · intro hsum
      have hXpart : HasDerivAt (fun t ↦ ε * X ((t - t_a) / ε)) (1 + u τ - 1) (t_a + ε * τ) := by
        refine (hsum.sub hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [Pi.sub_apply]; ring
      have hval : 1 + u τ - 1 = u τ := by ring
      rw [hval] at hXpart
      have ht_inner : HasDerivAt (fun r ↦ t_a + ε * r) ε τ := by
        simpa using ((hasDerivAt_id τ).const_mul ε).const_add t_a
      have hback := (hXpart.comp τ ht_inner).const_mul ε⁻¹
      have hfun2 : (fun y ↦ ε⁻¹ * ((fun t ↦ ε * X ((t - t_a) / ε)) ∘ fun r ↦ t_a + ε * r) y) =
          X := by
        ext r; simp only [Function.comp_apply, add_sub_cancel_left, mul_div_cancel_left₀ r hε0,
          inv_mul_cancel_left₀ hε0]
      have hval2 : ε⁻¹ * (u τ * ε) = u τ := by field_simp [hε0]
      rwa [hfun2, hval2] at hback
    · intro hX
      have hX_tau : HasDerivAt X (u τ) ((t_a + ε * τ - t_a) / ε) := by rwa [htau]
      have hcomp := (hX_tau.comp (t_a + ε * τ) hinner).const_mul ε
      have hval : ε * (u τ * ε⁻¹) = u τ := by field_simp [hε0]
      rw [hval] at hcomp; exact hlin.add hcomp
  rw [htau]
  refine and_congr Iff.rfl (and_congr hx_iff ?_)
  constructor
  · rintro ⟨aHat, hvHat, heqHat⟩
    refine ⟨ε * aHat, ?_, ?_⟩
    · have ht_inner : HasDerivAt (fun r ↦ t_a + ε * r) ε τ := by
        simpa using ((hasDerivAt_id τ).const_mul ε).const_add t_a
      have hback := (hvHat.sub_const 1).comp τ ht_inner
      have hfun : ((fun t ↦ 1 + u ((t - t_a) / ε) - 1) ∘ fun r ↦ t_a + ε * r) = u := by
        ext r; simp [mul_div_cancel_left₀ r hε0]
      rwa [hfun, mul_comm aHat ε] at hback
    · linarith
  · rintro ⟨a, hu_deriv, heq⟩
    refine ⟨a / ε, ?_, ?_⟩
    · have hu_tau : HasDerivAt u a ((t_a + ε * τ - t_a) / ε) := by rwa [htau]
      have hcomp := (hu_tau.comp (t_a + ε * τ) hinner).const_add 1
      have hval : a * ε⁻¹ = a / ε := by ring
      rwa [hval] at hcomp
    · have hmul : ε * m * (a / ε) = m * a := by field_simp [hε0]
      rw [hmul, heq]

/-- Closed-form Bernoulli velocity expression `pAttack * v_f / (cZero * v_f + (pAttack -
cZero * v_f) * exp(-pAttack * τ / m))` with linear propulsive rate and limit `pAttack / cZero`. -/
noncomputable def paperOuterVelocity (pAttack cZero m v_f τ : ℝ) : ℝ :=
  pAttack * v_f / (cZero * v_f + (pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m))

/-- Definitional unfolding of `paperOuterVelocity`. -/
theorem paperOuterVelocity_def (pAttack cZero m v_f τ : ℝ) :
    paperOuterVelocity pAttack cZero m v_f τ =
      pAttack * v_f / (cZero * v_f + (pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m)) := by
  rfl

/-- At `τ = 0`, `paperOuterVelocity` matches `v_f` whenever `pAttack ≠ 0`. -/
@[simp]
theorem paperOuterVelocity_zero {pAttack : ℝ} (hp : pAttack ≠ 0) (cZero m v_f : ℝ) :
    paperOuterVelocity pAttack cZero m v_f 0 = v_f := by
  rw [paperOuterVelocity]
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one, add_sub_cancel]
  exact mul_div_cancel_left₀ v_f hp

private lemma paperOuterVelocity_denom_pos {pAttack cZero m v_f τ : ℝ}
    (hp : 0 < pAttack) (hc : 0 < cZero) (hm : 0 < m) (hvf : 0 < v_f) (hτ : 0 ≤ τ) :
    0 < cZero * v_f + (pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m) := by
  have hexp_pos : 0 < Real.exp (-pAttack * τ / m) := Real.exp_pos _
  have hexp_le : Real.exp (-pAttack * τ / m) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hm.le)
  have hrewrite :
      cZero * v_f + (pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m) =
        cZero * v_f * (1 - Real.exp (-pAttack * τ / m)) +
          pAttack * Real.exp (-pAttack * τ / m) := by ring
  rw [hrewrite]
  have h1 : 0 ≤ cZero * v_f * (1 - Real.exp (-pAttack * τ / m)) :=
    mul_nonneg (mul_pos hc hvf).le (sub_nonneg.mpr hexp_le)
  linarith [mul_pos hp hexp_pos]

/-- Strict positivity of `paperOuterVelocity` on `[0, ∞)` for positive parameters. -/
theorem paperOuterVelocity_pos {pAttack cZero m v_f τ : ℝ}
    (hp : 0 < pAttack) (hc : 0 < cZero) (hm : 0 < m) (hvf : 0 < v_f) (hτ : 0 ≤ τ) :
    0 < paperOuterVelocity pAttack cZero m v_f τ :=
  div_pos (mul_pos hp hvf) (paperOuterVelocity_denom_pos hp hc hm hvf hτ)

/-- Exact Bernoulli differential equation satisfied by `paperOuterVelocity` on `[0, ∞)`, with
linear propulsive term `pAttack * v` instead of `pAttack * v⁻¹`. -/
theorem hasDerivAt_paperOuterVelocity {pAttack cZero m v_f τ : ℝ}
    (hp : 0 < pAttack) (hc : 0 < cZero) (hm : 0 < m) (hvf : 0 < v_f) (hτ : 0 ≤ τ) :
    let v := paperOuterVelocity pAttack cZero m v_f τ
    HasDerivAt (paperOuterVelocity pAttack cZero m v_f)
      ((pAttack * v - cZero * v ^ 2) / m) τ := by
  intro v
  set D := cZero * v_f + (pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m)
  have hD_ne : D ≠ 0 := (paperOuterVelocity_denom_pos hp hc hm hvf hτ).ne'
  have hlin : HasDerivAt (fun s ↦ -pAttack * s / m) (-pAttack / m) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-pAttack)).div_const m
  have hD_deriv : HasDerivAt
      (fun s ↦ cZero * v_f + (pAttack - cZero * v_f) * Real.exp (-pAttack * s / m))
      ((pAttack - cZero * v_f) * (Real.exp (-pAttack * τ / m) * (-pAttack / m))) τ :=
    ((hlin.exp).const_mul (pAttack - cZero * v_f)).const_add (cZero * v_f)
  have hquot : HasDerivAt (paperOuterVelocity pAttack cZero m v_f)
      (pAttack * v_f *
        (-((pAttack - cZero * v_f) * (Real.exp (-pAttack * τ / m) * (-pAttack / m))) /
          D ^ 2)) τ := by
    refine ((hD_deriv.inv hD_ne).const_mul (pAttack * v_f)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.inv_apply, paperOuterVelocity]
    rw [← div_eq_mul_inv]
  refine hquot.congr_deriv ?_
  have hv_eq : v = pAttack * v_f / D := by rfl
  have hexp_eq : (pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m) = D - cZero * v_f := by
    dsimp only [D]; ring
  rw [hv_eq]
  calc
    pAttack * v_f *
        (-((pAttack - cZero * v_f) * (Real.exp (-pAttack * τ / m) * (-pAttack / m))) / D ^ 2)
      = pAttack * v_f * (((pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m)) *
          (pAttack / m) / D ^ 2) := by ring
    _ = pAttack * v_f * ((D - cZero * v_f) * (pAttack / m) / D ^ 2) := by rw [hexp_eq]
    _ = (pAttack * (pAttack * v_f / D) - cZero * (pAttack * v_f / D) ^ 2) / m := by
        field_simp [hD_ne, hm.ne']

/-- Large-time limit `paperOuterVelocity → pAttack / cZero` as `τ → +∞`. -/
theorem tendsto_paperOuterVelocity_atTop {pAttack cZero m v_f : ℝ}
    (hp : 0 < pAttack) (hc : 0 < cZero) (hm : 0 < m) (hvf : 0 < v_f) :
    Filter.Tendsto (paperOuterVelocity pAttack cZero m v_f)
      Filter.atTop (nhds (pAttack / cZero)) := by
  have hneg : -pAttack / m < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hm
  have hlin : Filter.Tendsto (fun τ : ℝ ↦ (-pAttack / m) * τ) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id
  have hexp : Filter.Tendsto (fun τ : ℝ ↦ Real.exp (-pAttack * τ / m))
      Filter.atTop (nhds 0) := by
    have hfun : (fun τ : ℝ ↦ Real.exp (-pAttack * τ / m)) =
        fun τ ↦ Real.exp ((-pAttack / m) * τ) := by
      ext τ; ring_nf
    rw [hfun]; exact Real.tendsto_exp_atBot.comp hlin
  have hden : Filter.Tendsto
      (fun τ : ℝ ↦ cZero * v_f + (pAttack - cZero * v_f) * Real.exp (-pAttack * τ / m))
      Filter.atTop (nhds (cZero * v_f + (pAttack - cZero * v_f) * 0)) :=
    (hexp.const_mul (pAttack - cZero * v_f)).const_add (cZero * v_f)
  simp only [mul_zero, add_zero] at hden
  have hquot := tendsto_const_nhds (x := pAttack * v_f) |>.div hden (mul_pos hc hvf).ne'
  rwa [mul_div_mul_right pAttack cZero hvf.ne'] at hquot

/-- For positive physical parameters and any `v_f ≠ 1`, `paperOuterVelocity` fails
`IsOuterVelocitySolution` on `[0, ∞)`. -/
theorem paperOuterVelocity_not_isOuterVelocitySolution {pAttack cZero m v_f : ℝ}
    (hp : 0 < pAttack) (hc : 0 < cZero) (hm : 0 < m) (hvf : 0 < v_f) (hne : v_f ≠ 1) :
    ¬ IsOuterVelocitySolution m pAttack cZero
        (paperOuterVelocity pAttack cZero m v_f) (Set.Ici 0) := by
  intro hsol
  have hd_true := (hsol 0 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)).2
  have hd_paper := hasDerivAt_paperOuterVelocity hp hc hm hvf le_rfl
  dsimp only at hd_paper
  rw [paperOuterVelocity_zero hp.ne'] at hd_true hd_paper
  have heq := hd_paper.unique hd_true
  have hnum : pAttack * v_f - cZero * v_f ^ 2 = pAttack * v_f⁻¹ - cZero * v_f ^ 2 := by
    have hmul := congrArg (· * m) heq
    rw [div_mul_cancel₀ _ hm.ne', div_mul_cancel₀ _ hm.ne'] at hmul
    exact hmul
  have hvf_inv : v_f - v_f⁻¹ = 0 :=
    (mul_eq_zero.mp (by linarith : pAttack * (v_f - v_f⁻¹) = 0)).resolve_left hp.ne'
  have hsq : v_f ^ 2 = 1 := by field_simp [hvf.ne'] at hvf_inv; linarith
  exact hne (by nlinarith)

/-- Concrete benchmark discrepancy on `pAttack = 18 / 5`, `cZero = 143 / 100`, `m = 1`,
`v_f = 8 / 5`. -/
theorem paperOuterVelocity_benchmark_discrepancy :
    ¬ IsOuterVelocitySolution 1 (18 / 5) (143 / 100)
        (paperOuterVelocity (18 / 5) (143 / 100) 1 (8 / 5)) (Set.Ici 0) ∧
      ((18 / 5 : ℝ) / (143 / 100)) ≠ ((18 / 5 : ℝ) / (143 / 100)) ^ ((1 : ℝ) / 3) := by
  refine ⟨paperOuterVelocity_not_isOuterVelocitySolution
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro heq
  set r : ℝ := (18 / 5 : ℝ) / (143 / 100)
  have hr_pos : 0 < r := by positivity
  have hcube : r ^ 3 = (r ^ ((1 : ℝ) / 3)) ^ 3 := congrArg (· ^ 3) heq
  have hrpow : (r ^ ((1 : ℝ) / 3)) ^ 3 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  rw [hrpow] at hcube
  have hr_gt : (2 : ℝ) < r := by dsimp only [r]; norm_num
  have hlt : r < r ^ 3 := by nlinarith [sq_pos_of_pos hr_pos]
  linarith

/-! ### Repaired Outer-Layer Potential, Implicit First Integral, and Global Convergence -/

/-- Repaired implicit potential
`(1 / 2) * log((v^2 + v_a v + v_a^2) / (v - v_a)^2) - √3 * arctan((2 v + v_a) / (√3 v_a))`
for the outer post-escape velocity differential equation. -/
noncomputable def outerVelocityPotential (v_a v : ℝ) : ℝ :=
  (1 / 2) * Real.log ((v ^ 2 + v_a * v + v_a ^ 2) / (v - v_a) ^ 2) -
    Real.sqrt 3 * Real.arctan ((2 * v + v_a) / (Real.sqrt 3 * v_a))

/-- Definitional unfolding of `outerVelocityPotential`. -/
theorem outerVelocityPotential_def (v_a v : ℝ) :
    outerVelocityPotential v_a v =
      (1 / 2) * Real.log ((v ^ 2 + v_a * v + v_a ^ 2) / (v - v_a) ^ 2) -
        Real.sqrt 3 * Real.arctan ((2 * v + v_a) / (Real.sqrt 3 * v_a)) := by rfl

private lemma quad_factor_pos {v_a : ℝ} (hva : 0 < v_a) (v : ℝ) :
    0 < v ^ 2 + v_a * v + v_a ^ 2 := by
  have hid : v ^ 2 + v_a * v + v_a ^ 2 = (v + v_a / 2) ^ 2 + 3 / 4 * v_a ^ 2 := by ring
  rw [hid]; positivity

/-- Exact derivative `3 * v_a * v / (v_a^3 - v^3)` of `outerVelocityPotential v_a` at every
`v ≠ v_a` when `0 < v_a`. -/
theorem hasDerivAt_outerVelocityPotential {v_a v : ℝ} (hva : 0 < v_a) (hne : v ≠ v_a) :
    HasDerivAt (outerVelocityPotential v_a) (3 * v_a * v / (v_a ^ 3 - v ^ 3)) v := by
  set Q := v ^ 2 + v_a * v + v_a ^ 2
  have hQ_pos : 0 < Q := quad_factor_pos hva v
  have hQ_ne : Q ≠ 0 := hQ_pos.ne'
  have hsub_ne : v - v_a ≠ 0 := sub_ne_zero.mpr hne
  have hsq_pos : 0 < (v - v_a) ^ 2 := sq_pos_of_ne_zero hsub_ne
  have hsq_ne : (v - v_a) ^ 2 ≠ 0 := hsq_pos.ne'
  have hQ_deriv : HasDerivAt (fun u ↦ u ^ 2 + v_a * u + v_a ^ 2) (2 * v + v_a) v := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v ^ (2 - 1) * 1) v := (hasDerivAt_id v).pow 2
    have h2 : HasDerivAt (fun u : ℝ ↦ v_a * u) (v_a * 1) v := (hasDerivAt_id v).const_mul v_a
    exact ((h1.add h2).add_const (v_a ^ 2)).congr_deriv (by ring)
  have hS_deriv : HasDerivAt (fun u ↦ (u - v_a) ^ 2) (2 * (v - v_a)) v := by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - v_a) 1 v := (hasDerivAt_id v).sub_const v_a
    have hpow := hsub.pow 2
    exact hpow.congr_deriv (by ring)
  have hquot_deriv := hQ_deriv.div hS_deriv hsq_ne
  have hlog_deriv := (hquot_deriv.log (div_pos hQ_pos hsq_pos).ne').const_mul ((1 : ℝ) / 2)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hatan_inner : HasDerivAt (fun u ↦ (2 * u + v_a) / (Real.sqrt 3 * v_a))
      (2 / (Real.sqrt 3 * v_a)) v :=
    ((((hasDerivAt_id v).const_mul 2).add_const v_a).div_const
      (Real.sqrt 3 * v_a)).congr_deriv (by ring)
  refine (hlog_deriv.sub ((hatan_inner.arctan).const_mul (Real.sqrt 3))).congr_deriv ?_
  have hatan_den : 1 + ((2 * v + v_a) / (Real.sqrt 3 * v_a)) ^ 2 = 4 * Q / (3 * v_a ^ 2) := by
    dsimp only [Q]; field_simp [hsqrt3_ne, hva.ne']; rw [hsqrt3_sq]; ring
  have hatan_simp :
      Real.sqrt 3 * (1 / (1 + ((2 * v + v_a) / (Real.sqrt 3 * v_a)) ^ 2) *
        (2 / (Real.sqrt 3 * v_a))) = 3 * v_a / (2 * Q) := by
    rw [hatan_den]; field_simp [hsqrt3_ne, hva.ne', hQ_ne]; norm_num
  have hlog_val :
      1 / 2 *
          (((2 * v + v_a) * (v - v_a) ^ 2 - (v ^ 2 + v_a * v + v_a ^ 2) * (2 * (v - v_a))) /
            ((v - v_a) ^ 2) ^ 2 /
            (Q / (v - v_a) ^ 2)) =
        ((2 * v + v_a) * (v - v_a) - 2 * Q) / (2 * (v - v_a) * Q) := by
    field_simp [hQ_ne, hsub_ne]; dsimp only [Q]; ring
  have hlog_sub :
      1 / 2 *
          (((2 * v + v_a) * (v - v_a) ^ 2 - (v ^ 2 + v_a * v + v_a ^ 2) * (2 * (v - v_a))) /
            ((v - v_a) ^ 2) ^ 2 /
            (((fun u : ℝ ↦ u ^ 2 + v_a * u + v_a ^ 2) / fun u : ℝ ↦ (u - v_a) ^ 2) v)) =
        ((2 * v + v_a) * (v - v_a) - 2 * Q) / (2 * (v - v_a) * Q) := by
    simpa [Pi.div_apply, Q] using hlog_val
  rw [hlog_sub, hatan_simp,
    show v_a ^ 3 - v ^ 3 = -(v - v_a) * Q by dsimp only [Q]; ring]
  field_simp [hQ_ne, hsub_ne]; dsimp only [Q]; ring

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) : ∀ t ∈ Set.Icc a b, f t = f a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hcont : ContinuousOn f (Set.Icc a t) := fun u hu ↦
      (hd u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont
      (fun u hu ↦ hd u ⟨hu.1.le, hu.2.le.trans ht.2⟩) with ⟨_, _, hslope⟩
    field_simp [(sub_ne_zero.mpr hlt.ne')] at hslope; linarith

/-- Exact implicit first-integral relation for the outer post-escape velocity differential equation
on `[0, T]`. -/
theorem outerVelocity_implicit_solution {m pAttack cZero T : ℝ} {v : ℝ → ℝ}
    (hm : 0 < m) (hp : 0 < pAttack) (hc : 0 < cZero)
    (hsol : IsOuterVelocitySolution m pAttack cZero v (Set.Icc 0 T))
    (hne : ∀ τ ∈ Set.Icc 0 T, v τ ≠ (pAttack / cZero) ^ ((1 : ℝ) / 3)) :
    let v_a := (pAttack / cZero) ^ ((1 : ℝ) / 3)
    ∀ τ ∈ Set.Icc 0 T,
      outerVelocityPotential v_a (v τ) - outerVelocityPotential v_a (v 0) =
        3 * v_a * cZero / m * τ := by
  intro v_a τ hτ
  have hva_pos : 0 < v_a := Real.rpow_pos_of_pos (div_pos hp hc) _
  have hva_cube : v_a ^ 3 = pAttack / cZero := by
    dsimp only [v_a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hp hc).le]; norm_num
  have hp_eq : pAttack = cZero * v_a ^ 3 := by field_simp [hc.ne'] at hva_cube; linarith
  let F : ℝ → ℝ := fun u ↦
    outerVelocityPotential v_a (v u) - outerVelocityPotential v_a (v 0) -
      3 * v_a * cZero / m * u
  have hd0 : ∀ u ∈ Set.Icc 0 T, HasDerivAt F 0 u := by
    intro u hu
    rcases hsol u hu with ⟨hv_pos, hv_deriv⟩
    have hpot := (hasDerivAt_outerVelocityPotential hva_pos (hne u hu)).comp u hv_deriv
    have hlin : HasDerivAt (fun s ↦ 3 * v_a * cZero / m * s) (3 * v_a * cZero / m) u := by
      simpa using (hasDerivAt_id u).const_mul (3 * v_a * cZero / m)
    refine ((hpot.sub_const (outerVelocityPotential v_a (v 0))).sub hlin).congr_deriv ?_
    have hcube_ne : v_a ^ 3 - v u ^ 3 ≠ 0 := by
      intro h0
      exact hne u hu ((pow_left_inj₀ hv_pos.le hva_pos.le (by norm_num : 3 ≠ 0)).mp (by linarith))
    rw [hp_eq]; field_simp [hv_pos.ne', hm.ne', hcube_ne]; ring
  have hFeq := eq_of_hasDerivAt_zero_on_Icc hd0 τ hτ
  have hF0 : F 0 = 0 := by simp [F]
  linarith

private lemma continuousOn_outerVelocityPotential_Ioi {v_a : ℝ} (hva : 0 < v_a) :
    ContinuousOn (outerVelocityPotential v_a) (Set.Ioi v_a) :=
  fun _ hv ↦ (hasDerivAt_outerVelocityPotential hva (Set.mem_Ioi.mp hv).ne')
    |>.continuousAt.continuousWithinAt

private lemma continuousOn_outerVelocityPotential_Iio {v_a : ℝ} (hva : 0 < v_a) :
    ContinuousOn (outerVelocityPotential v_a) (Set.Iio v_a) :=
  fun _ hv ↦ (hasDerivAt_outerVelocityPotential hva (Set.mem_Iio.mp hv).ne)
    |>.continuousAt.continuousWithinAt

private lemma strictAntiOn_outerVelocityPotential_Ioi {v_a : ℝ} (hva : 0 < v_a) :
    StrictAntiOn (outerVelocityPotential v_a) (Set.Ioi v_a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi v_a) (continuousOn_outerVelocityPotential_Ioi hva) ?_
  intro v hv
  rw [interior_Ioi] at hv
  have hv_gt : v_a < v := Set.mem_Ioi.mp hv
  rw [(hasDerivAt_outerVelocityPotential hva hv_gt.ne').deriv]
  exact div_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hva) (hva.trans hv_gt))
    (sub_neg.mpr (pow_lt_pow_left₀ hv_gt hva.le (by norm_num)))

private lemma strictMonoOn_outerVelocityPotential_Ioo {v_a : ℝ} (hva : 0 < v_a) :
    StrictMonoOn (outerVelocityPotential v_a) (Set.Ioo 0 v_a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 v_a)
    ((continuousOn_outerVelocityPotential_Iio hva).mono Set.Ioo_subset_Iio_self) ?_
  intro v hv
  rw [interior_Ioo] at hv
  rcases Set.mem_Ioo.mp hv with ⟨hv_pos, hv_lt⟩
  rw [(hasDerivAt_outerVelocityPotential hva hv_lt.ne).deriv]
  exact div_pos (by positivity) (sub_pos.mpr (pow_lt_pow_left₀ hv_lt hv_pos.le (by norm_num)))

private lemma tendsto_outerVelocityPotential_nhdsNE {v_a : ℝ} (hva : 0 < v_a) :
    Filter.Tendsto (outerVelocityPotential v_a) (nhdsWithin v_a {v_a}ᶜ) Filter.atTop := by
  have hQ_cont : Continuous (fun v : ℝ ↦ v ^ 2 + v_a * v + v_a ^ 2) := by fun_prop
  have hQ_lim : Filter.Tendsto (fun v : ℝ ↦ v ^ 2 + v_a * v + v_a ^ 2)
      (nhdsWithin v_a {v_a}ᶜ) (nhds (3 * v_a ^ 2)) := by
    have hval : v_a ^ 2 + v_a * v_a + v_a ^ 2 = 3 * v_a ^ 2 := by ring
    rw [← hval]; exact hQ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsq_pos : ∀ᶠ v in nhdsWithin v_a {v_a}ᶜ, 0 < (v - v_a) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hv))
  have hsq_lim : Filter.Tendsto (fun v : ℝ ↦ (v - v_a) ^ 2)
      (nhdsWithin v_a {v_a}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hsq_pos⟩
    have hc : Continuous (fun v : ℝ ↦ (v - v_a) ^ 2) := by fun_prop
    have h0 : (v_a - v_a) ^ 2 = (0 : ℝ) := by ring
    rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hinv_atTop : Filter.Tendsto (fun v : ℝ ↦ ((v - v_a) ^ 2)⁻¹)
      (nhdsWithin v_a {v_a}ᶜ) Filter.atTop := tendsto_inv_nhdsGT_zero.comp hsq_lim
  have hQ_ev : ∀ᶠ v in nhdsWithin v_a {v_a}ᶜ, (v_a ^ 2 : ℝ) ≤ v ^ 2 + v_a * v + v_a ^ 2 := by
    have hlt : v_a ^ 2 < 3 * v_a ^ 2 := by nlinarith [sq_pos_of_pos hva]
    exact hQ_lim.eventually (Filter.Eventually.mono (lt_mem_nhds hlt) fun _ h ↦ h.le)
  have hquot_atTop : Filter.Tendsto
      (fun v : ℝ ↦ (v ^ 2 + v_a * v + v_a ^ 2) / (v - v_a) ^ 2)
      (nhdsWithin v_a {v_a}ᶜ) Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hQ_ev, hinv_atTop.eventually_ge_atTop (max (B / v_a ^ 2) 0), hsq_pos] with
      v hQv hinv hvsq
    have hv_nonneg : 0 ≤ v ^ 2 + v_a * v + v_a ^ 2 := (quad_factor_pos hva v).le
    have hvsq_nonneg : 0 ≤ ((v - v_a) ^ 2)⁻¹ := (inv_pos.mpr hvsq).le
    calc
      B ≤ v_a ^ 2 * (max (B / v_a ^ 2) 0) := by
        have h1 : B / v_a ^ 2 ≤ max (B / v_a ^ 2) 0 := le_max_left _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg v_a)
        rwa [mul_div_cancel₀ _ (sq_pos_of_pos hva).ne'] at h2
      _ ≤ (v ^ 2 + v_a * v + v_a ^ 2) * ((v - v_a) ^ 2)⁻¹ :=
        mul_le_mul hQv hinv (le_max_right _ _) hv_nonneg
      _ = (v ^ 2 + v_a * v + v_a ^ 2) / (v - v_a) ^ 2 := (div_eq_mul_inv _ _).symm
  have hlog_atTop : Filter.Tendsto
      (fun v : ℝ ↦ (1 / 2 : ℝ) * Real.log ((v ^ 2 + v_a * v + v_a ^ 2) / (v - v_a) ^ 2))
      (nhdsWithin v_a {v_a}ᶜ) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp hquot_atTop)
  have hatan_cont : Continuous
      (fun v : ℝ ↦ Real.sqrt 3 * Real.arctan ((2 * v + v_a) / (Real.sqrt 3 * v_a))) := by
    fun_prop
  have hatan_lim : Filter.Tendsto
      (fun v : ℝ ↦ Real.sqrt 3 * Real.arctan ((2 * v + v_a) / (Real.sqrt 3 * v_a)))
      (nhdsWithin v_a {v_a}ᶜ)
      (nhds (Real.sqrt 3 * Real.arctan ((2 * v_a + v_a) / (Real.sqrt 3 * v_a)))) :=
    (hatan_cont.continuousAt (x := v_a)).tendsto.mono_left nhdsWithin_le_nhds
  have hfun : outerVelocityPotential v_a = fun v ↦
      (1 / 2 : ℝ) * Real.log ((v ^ 2 + v_a * v + v_a ^ 2) / (v - v_a) ^ 2) +
        (-(Real.sqrt 3 * Real.arctan ((2 * v + v_a) / (Real.sqrt 3 * v_a)))) := by
    ext v; rw [outerVelocityPotential, sub_eq_add_neg]
  rw [hfun]; exact Filter.Tendsto.atTop_add hlog_atTop hatan_lim.neg

private lemma surjOn_outerVelocityPotential_Ioc {v_a b : ℝ} (hva : 0 < v_a) (hb : v_a < b) :
    Set.SurjOn (outerVelocityPotential v_a) (Set.Ioc v_a b)
      (Set.Ici (outerVelocityPotential v_a b)) := by
  intro y hy
  rw [Set.mem_Ici] at hy
  rcases eq_or_lt_of_le hy with rfl | hgt
  · exact ⟨b, Set.right_mem_Ioc.mpr hb, rfl⟩
  · have hlim_gt : Filter.Tendsto (outerVelocityPotential v_a)
        (nhdsWithin v_a (Set.Ioi v_a)) Filter.atTop :=
      (tendsto_outerVelocityPotential_nhdsNE hva).mono_left
        (nhdsWithin_mono v_a fun u hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hu).ne')
    rcases ((hlim_gt.eventually_gt_atTop y).and (Ioo_mem_nhdsGT hb)).exists with ⟨u, hyu, hu_mem⟩
    have hcont : ContinuousOn (outerVelocityPotential v_a) (Set.Icc u b) :=
      (continuousOn_outerVelocityPotential_Ioi hva).mono
        (fun w hw ↦ Set.mem_Ioi.mpr (hu_mem.1.trans_le hw.1))
    rcases intermediate_value_Icc' (hu_mem.2.le) hcont ⟨hgt.le, hyu.le⟩ with ⟨v, hv_mem, hv_eq⟩
    exact ⟨v, ⟨hu_mem.1.trans_le hv_mem.1, hv_mem.2⟩, hv_eq⟩

private lemma surjOn_outerVelocityPotential_Ico {v_a b : ℝ} (hb_pos : 0 < b) (hb : b < v_a) :
    Set.SurjOn (outerVelocityPotential v_a) (Set.Ico b v_a)
      (Set.Ici (outerVelocityPotential v_a b)) := by
  have hva : 0 < v_a := hb_pos.trans hb
  intro y hy
  rw [Set.mem_Ici] at hy
  rcases eq_or_lt_of_le hy with rfl | hgt
  · exact ⟨b, Set.left_mem_Ico.mpr hb, rfl⟩
  · have hlim_lt : Filter.Tendsto (outerVelocityPotential v_a)
        (nhdsWithin v_a (Set.Iio v_a)) Filter.atTop :=
      (tendsto_outerVelocityPotential_nhdsNE hva).mono_left
        (nhdsWithin_mono v_a fun u hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Iio.mp hu).ne)
    rcases ((hlim_lt.eventually_gt_atTop y).and (Ioo_mem_nhdsLT hb)).exists with ⟨u, hyu, hu_mem⟩
    have hcont : ContinuousOn (outerVelocityPotential v_a) (Set.Icc b u) :=
      (continuousOn_outerVelocityPotential_Iio hva).mono
        (fun w hw ↦ Set.mem_Iio.mpr (hw.2.trans_lt hu_mem.2))
    rcases intermediate_value_Icc (hu_mem.1.le) hcont ⟨hgt.le, hyu.le⟩ with ⟨v, hv_mem, hv_eq⟩
    exact ⟨v, ⟨hv_mem.1, hv_mem.2.trans_lt hu_mem.2⟩, hv_eq⟩

/-- Existence of a velocity `v ∈ (v_a, 2 v_f]` inverting `outerVelocityPotential v_a` on the
above-equilibrium range `[outerVelocityPotential v_a (2 v_f), ∞)`. -/
lemma exists_outerVelocity_gt_ext {v_a v_f : ℝ} (hva : 0 < v_a) (hvf : v_a < v_f)
    (y : ℝ) :
    ∃ v ∈ Set.Ioc v_a (2 * v_f),
      outerVelocityPotential v_a v = max y (outerVelocityPotential v_a (2 * v_f)) :=
  surjOn_outerVelocityPotential_Ioc hva (by linarith) (Set.mem_Ici.mpr (le_max_right _ _))

/-- Existence of a velocity `v ∈ [v_f / 2, v_a)` inverting `outerVelocityPotential v_a` on the
below-equilibrium range `[outerVelocityPotential v_a (v_f / 2), ∞)`. -/
lemma exists_outerVelocity_lt_ext {v_a v_f : ℝ} (hvf_pos : 0 < v_f) (hvf : v_f < v_a)
    (y : ℝ) :
    ∃ v ∈ Set.Ico (v_f / 2) v_a,
      outerVelocityPotential v_a v = max y (outerVelocityPotential v_a (v_f / 2)) :=
  surjOn_outerVelocityPotential_Ico (half_pos hvf_pos) (by linarith)
    (Set.mem_Ici.mpr (le_max_right _ _))

/-- Canonical global post-escape velocity trajectory `v(τ)` on `ℝ`, solving the outer velocity
differential equation on `[0, ∞)` with `v(0) = v_f` for any `m > 0`, `pAttack > 0`, `cZero > 0`,
and `v_f > 0`. -/
noncomputable def outerVelocitySolution (m pAttack cZero v_f τ : ℝ) : ℝ :=
  if hm : 0 < m ∧ 0 < pAttack ∧ 0 < cZero ∧ 0 < v_f then
    let v_a := (pAttack / cZero) ^ ((1 : ℝ) / 3)
    let y := outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * τ
    if hlt : v_f < v_a then
      Classical.choose (exists_outerVelocity_lt_ext hm.2.2.2 hlt y)
    else if hgt : v_a < v_f then
      Classical.choose (exists_outerVelocity_gt_ext
        (Real.rpow_pos_of_pos (div_pos hm.2.1 hm.2.2.1) _) hgt y)
    else
      v_a
  else
    v_f

/-- Definitional unfolding of `outerVelocitySolution`. -/
theorem outerVelocitySolution_def (m pAttack cZero v_f τ : ℝ) :
    outerVelocitySolution m pAttack cZero v_f τ =
      if hm : 0 < m ∧ 0 < pAttack ∧ 0 < cZero ∧ 0 < v_f then
        let v_a := (pAttack / cZero) ^ ((1 : ℝ) / 3)
        let y := outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * τ
        if hlt : v_f < v_a then
          Classical.choose (exists_outerVelocity_lt_ext hm.2.2.2 hlt y)
        else if hgt : v_a < v_f then
          Classical.choose (exists_outerVelocity_gt_ext
            (Real.rpow_pos_of_pos (div_pos hm.2.1 hm.2.2.1) _) hgt y)
        else
          v_a
      else
        v_f := by rfl

private lemma outerVelocity_inv_gt_props {v_a v_f : ℝ} (hva : 0 < v_a) (hvf : v_a < v_f) :
    let b := 2 * v_f
    let g := fun y ↦ Classical.choose (exists_outerVelocity_gt_ext hva hvf y)
    (∀ y ≥ outerVelocityPotential v_a b, g y ∈ Set.Ioc v_a b ∧
      outerVelocityPotential v_a (g y) = y) ∧
    StrictAntiOn g (Set.Ici (outerVelocityPotential v_a b)) ∧
    (∀ y > outerVelocityPotential v_a b,
      HasDerivAt g ((v_a ^ 3 - (g y) ^ 3) / (3 * v_a * g y)) y) ∧
    Filter.Tendsto g Filter.atTop (nhds v_a) := by
  intro b g
  have hb : v_a < b := by dsimp only [b]; linarith
  have hg_spec : ∀ y ≥ outerVelocityPotential v_a b,
      g y ∈ Set.Ioc v_a b ∧ outerVelocityPotential v_a (g y) = y := fun y hy ↦ by
    have hspec := Classical.choose_spec (exists_outerVelocity_gt_ext hva hvf y)
    have heq := max_eq_left hy
    exact ⟨hspec.1, hspec.2.trans heq⟩
  have hanti_psi := strictAntiOn_outerVelocityPotential_Ioi hva
  have hg_anti : StrictAntiOn g (Set.Ici (outerVelocityPotential v_a b)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rcases hg_spec y₁ hy₁ with ⟨hm₁, he₁⟩; rcases hg_spec y₂ hy₂ with ⟨hm₂, he₂⟩
    by_contra! hle
    have hge := hanti_psi.antitoneOn (Set.Ioc_subset_Ioi_self hm₁)
      (Set.Ioc_subset_Ioi_self hm₂) hle
    linarith
  have hg_cont : ∀ y > outerVelocityPotential v_a b, ContinuousAt g y := by
    intro y hy
    have hg_mono_dual : StrictMonoOn (fun u ↦ -g u) (Set.Ici (outerVelocityPotential v_a b)) :=
      fun u₁ hu₁ u₂ hu₂ hlt ↦ neg_lt_neg (hg_anti hu₁ hu₂ hlt)
    have hcont_neg : ContinuousAt (fun u ↦ -g u) y := by
      refine hg_mono_dual.continuousAt_of_exists_between (Ici_mem_nhds hy) ?_ ?_
      · intro c hc
        rcases hg_spec y hy.le with ⟨hgy_mem, hgy_eq⟩
        have hgy_lt_nc : g y < -c := by linarith
        have hgy_lt_b : g y < b := lt_of_le_of_ne hgy_mem.2 fun heq ↦ by
          have := congrArg (outerVelocityPotential v_a) heq; linarith
        set w := min b ((g y + -c) / 2)
        have hw_gt : g y < w := lt_min hgy_lt_b (by linarith)
        have hw_mem : w ∈ Set.Ioc v_a b := ⟨hgy_mem.1.trans hw_gt, min_le_left _ _⟩
        set yw := outerVelocityPotential v_a w
        have hyw_ge : outerVelocityPotential v_a b ≤ yw :=
          hanti_psi.antitoneOn (Set.Ioc_subset_Ioi_self hw_mem) (Set.mem_Ioi.mpr hb)
            (min_le_left _ _)
        have hyw_lt : yw < y := by
          rw [← hgy_eq]
          exact hanti_psi (Set.Ioc_subset_Ioi_self hgy_mem) (Set.Ioc_subset_Ioi_self hw_mem) hw_gt
        rcases hg_spec yw hyw_ge with ⟨hgyw_mem, hgyw_eq⟩
        have hgw : g yw = w := hanti_psi.injOn (Set.Ioc_subset_Ioi_self hgyw_mem)
          (Set.Ioc_subset_Ioi_self hw_mem) hgyw_eq
        have hlt_neg : -g yw < -g y := by rw [hgw]; linarith [hw_gt]
        have hge_c : c ≤ -g yw := by
          rw [hgw]; linarith [min_le_right b ((g y + -c) / 2)]
        exact ⟨yw, hyw_ge, hge_c, hlt_neg⟩
      · intro c hc
        rcases hg_spec y hy.le with ⟨hgy_mem, hgy_eq⟩
        have hnc_lt_gy : -c < g y := by linarith
        set w := max ((v_a + g y) / 2) ((-c + g y) / 2)
        have hw_lt : w < g y := max_lt (by linarith [hgy_mem.1]) (by linarith)
        have hw_mem : w ∈ Set.Ioc v_a b :=
          ⟨lt_of_lt_of_le (by linarith [hgy_mem.1]) (le_max_left _ _), hw_lt.le.trans hgy_mem.2⟩
        set yw := outerVelocityPotential v_a w
        have hy_lt : y < yw := by
          rw [← hgy_eq]
          exact hanti_psi (Set.Ioc_subset_Ioi_self hw_mem) (Set.Ioc_subset_Ioi_self hgy_mem) hw_lt
        rcases hg_spec yw (hy.le.trans hy_lt.le) with ⟨hgyw_mem, hgyw_eq⟩
        have hgw : g yw = w := hanti_psi.injOn (Set.Ioc_subset_Ioi_self hgyw_mem)
          (Set.Ioc_subset_Ioi_self hw_mem) hgyw_eq
        have hlt_neg : -g y < -g yw := by rw [hgw]; linarith [hw_lt]
        have hle_c : -g yw ≤ c := by
          rw [hgw]; linarith [le_max_right ((v_a + g y) / 2) ((-c + g y) / 2)]
        exact ⟨yw, hy.le.trans hy_lt.le, hlt_neg, hle_c⟩
    simpa using hcont_neg.neg
  have hg_deriv : ∀ y > outerVelocityPotential v_a b,
      HasDerivAt g ((v_a ^ 3 - (g y) ^ 3) / (3 * v_a * g y)) y := by
    intro y hy
    rcases hg_spec y hy.le with ⟨hgy_mem, _⟩
    have hgy_gt : v_a < g y := hgy_mem.1
    have hgy_pos : 0 < g y := hva.trans hgy_gt
    have hf' : 3 * v_a * g y / (v_a ^ 3 - (g y) ^ 3) ≠ 0 := div_ne_zero (by positivity)
      (sub_ne_zero.mpr (pow_lt_pow_left₀ hgy_gt hva.le (by norm_num)).ne)
    have hfg : ∀ᶠ z in nhds y, outerVelocityPotential v_a (g z) = z := by
      filter_upwards [Ici_mem_nhds hy] with z hz using (hg_spec z hz).2
    simpa [inv_div] using (hasDerivAt_outerVelocityPotential hva hgy_gt.ne').of_local_left_inverse
      (hg_cont y hy) hf' hfg
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds v_a) := by
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (outerVelocityPotential v_a b)] with y hy
      exact hl.trans (hg_spec y hy).1.1
    · set w := min b ((v_a + u) / 2)
      have hw_gt : v_a < w := lt_min hb (by linarith)
      set yw := outerVelocityPotential v_a w
      have hyw_ge : outerVelocityPotential v_a b ≤ yw :=
        hanti_psi.antitoneOn (Set.mem_Ioi.mpr hw_gt) (Set.mem_Ioi.mpr hb) (min_le_left _ _)
      rcases hg_spec yw hyw_ge with ⟨hgyw_mem, hgyw_eq⟩
      have hgw : g yw = w :=
        hanti_psi.injOn (Set.Ioc_subset_Ioi_self hgyw_mem) (Set.mem_Ioi.mpr hw_gt) hgyw_eq
      filter_upwards [Filter.eventually_gt_atTop yw] with y hy
      have hlt := hg_anti hyw_ge (hyw_ge.trans hy.le) hy
      linarith [min_le_right b ((v_a + u) / 2)]
  exact ⟨hg_spec, hg_anti, hg_deriv, hg_lim⟩

private lemma outerVelocity_inv_lt_props {v_a v_f : ℝ} (hvf_pos : 0 < v_f) (hvf : v_f < v_a) :
    let b := v_f / 2
    let g := fun y ↦ Classical.choose (exists_outerVelocity_lt_ext hvf_pos hvf y)
    (∀ y ≥ outerVelocityPotential v_a b, g y ∈ Set.Ico b v_a ∧
      outerVelocityPotential v_a (g y) = y) ∧
    StrictMonoOn g (Set.Ici (outerVelocityPotential v_a b)) ∧
    (∀ y > outerVelocityPotential v_a b,
      HasDerivAt g ((v_a ^ 3 - (g y) ^ 3) / (3 * v_a * g y)) y) ∧
    Filter.Tendsto g Filter.atTop (nhds v_a) := by
  intro b g
  have hva : 0 < v_a := hvf_pos.trans hvf
  have hb_pos : 0 < b := half_pos hvf_pos
  have hb : b < v_a := (half_lt_self hvf_pos).trans hvf
  have hg_spec : ∀ y ≥ outerVelocityPotential v_a b,
      g y ∈ Set.Ico b v_a ∧ outerVelocityPotential v_a (g y) = y := fun y hy ↦ by
    have hspec := Classical.choose_spec (exists_outerVelocity_lt_ext hvf_pos hvf y)
    have heq := max_eq_left hy
    exact ⟨hspec.1, hspec.2.trans heq⟩
  have hmono_psi := strictMonoOn_outerVelocityPotential_Ioo hva
  have hsub : Set.Ico b v_a ⊆ Set.Ioo 0 v_a := fun _ hu ↦ ⟨hb_pos.trans_le hu.1, hu.2⟩
  have hg_mono : StrictMonoOn g (Set.Ici (outerVelocityPotential v_a b)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rcases hg_spec y₁ hy₁ with ⟨hm₁, he₁⟩; rcases hg_spec y₂ hy₂ with ⟨hm₂, he₂⟩
    by_contra! hle
    have hge := hmono_psi.monotoneOn (hsub hm₂) (hsub hm₁) hle
    linarith
  have hg_cont : ∀ y > outerVelocityPotential v_a b, ContinuousAt g y := by
    intro y hy
    refine hg_mono.continuousAt_of_exists_between (Ici_mem_nhds hy) ?_ ?_
    · intro c hc
      rcases hg_spec y hy.le with ⟨hgy_mem, hgy_eq⟩
      have hb_lt_gy : b < g y := lt_of_le_of_ne hgy_mem.1 fun heq ↦ by
        have := congrArg (outerVelocityPotential v_a) heq.symm; linarith
      set w := max b ((c + g y) / 2)
      have hw_lt_gy : w < g y := max_lt hb_lt_gy (by linarith)
      have hw_mem : w ∈ Set.Ico b v_a := ⟨le_max_left _ _, hw_lt_gy.trans hgy_mem.2⟩
      set yw := outerVelocityPotential v_a w
      have hyw_ge : outerVelocityPotential v_a b ≤ yw :=
        hmono_psi.monotoneOn (hsub ⟨le_rfl, hb⟩) (hsub hw_mem) (le_max_left _ _)
      have hyw_lt : yw < y := by
        rw [← hgy_eq]; exact hmono_psi (hsub hw_mem) (hsub hgy_mem) hw_lt_gy
      rcases hg_spec yw hyw_ge with ⟨hgyw_mem, hgyw_eq⟩
      have hgw : g yw = w := hmono_psi.injOn (hsub hgyw_mem) (hsub hw_mem) hgyw_eq
      exact ⟨yw, hyw_ge, by rw [hgw]; linarith [le_max_right b ((c + g y) / 2)],
        by rw [hgw]; linarith⟩
    · intro c hc
      rcases hg_spec y hy.le with ⟨hgy_mem, hgy_eq⟩
      set w := min ((g y + v_a) / 2) ((g y + c) / 2)
      have hw_gt_gy : g y < w := lt_min (by linarith [hgy_mem.2]) (by linarith)
      have hw_mem : w ∈ Set.Ico b v_a :=
        ⟨hgy_mem.1.trans hw_gt_gy.le, (min_le_left _ _).trans_lt (by linarith [hgy_mem.2])⟩
      set yw := outerVelocityPotential v_a w
      have hy_lt_yw : y < yw := by
        rw [← hgy_eq]; exact hmono_psi (hsub hgy_mem) (hsub hw_mem) hw_gt_gy
      rcases hg_spec yw (hy.le.trans hy_lt_yw.le) with ⟨hgyw_mem, hgyw_eq⟩
      have hgw : g yw = w := hmono_psi.injOn (hsub hgyw_mem) (hsub hw_mem) hgyw_eq
      exact ⟨yw, hy.le.trans hy_lt_yw.le, by rw [hgw]; linarith,
        by rw [hgw]; linarith [min_le_right ((g y + v_a) / 2) ((g y + c) / 2)]⟩
  have hg_deriv : ∀ y > outerVelocityPotential v_a b,
      HasDerivAt g ((v_a ^ 3 - (g y) ^ 3) / (3 * v_a * g y)) y := by
    intro y hy
    rcases hg_spec y hy.le with ⟨hgy_mem, _⟩
    have hgy_lt : g y < v_a := hgy_mem.2
    have hgy_pos : 0 < g y := hb_pos.trans_le hgy_mem.1
    have hf' : 3 * v_a * g y / (v_a ^ 3 - (g y) ^ 3) ≠ 0 := div_ne_zero (by positivity)
      (sub_ne_zero.mpr (pow_lt_pow_left₀ hgy_lt hgy_pos.le (by norm_num)).ne')
    have hfg : ∀ᶠ z in nhds y, outerVelocityPotential v_a (g z) = z := by
      filter_upwards [Ici_mem_nhds hy] with z hz using (hg_spec z hz).2
    simpa [inv_div] using (hasDerivAt_outerVelocityPotential hva hgy_lt.ne).of_local_left_inverse
      (hg_cont y hy) hf' hfg
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds v_a) := by
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · set w := max b ((l + v_a) / 2)
      have hw_mem : w ∈ Set.Ico b v_a := ⟨le_max_left _ _, max_lt hb (by linarith)⟩
      set yw := outerVelocityPotential v_a w
      have hyw_ge : outerVelocityPotential v_a b ≤ yw :=
        hmono_psi.monotoneOn (hsub ⟨le_rfl, hb⟩) (hsub hw_mem) (le_max_left _ _)
      rcases hg_spec yw hyw_ge with ⟨hgyw_mem, hgyw_eq⟩
      have hgw : g yw = w := hmono_psi.injOn (hsub hgyw_mem) (hsub hw_mem) hgyw_eq
      filter_upwards [Filter.eventually_gt_atTop yw] with y hy
      have hgt := hg_mono hyw_ge (hyw_ge.trans hy.le) hy
      linarith [le_max_right b ((l + v_a) / 2)]
    · filter_upwards [Filter.eventually_ge_atTop (outerVelocityPotential v_a b)] with y hy
      exact (hg_spec y hy).1.2.trans hu
  exact ⟨hg_spec, hg_mono, hg_deriv, hg_lim⟩

private lemma outerVelocitySolution_eq_lt {m pAttack cZero v_f : ℝ}
    (hm : 0 < m) (hp : 0 < pAttack) (hc : 0 < cZero) (hvf : 0 < v_f)
    (hlt : v_f < (pAttack / cZero) ^ ((1 : ℝ) / 3)) :
    outerVelocitySolution m pAttack cZero v_f =
      fun τ ↦ Classical.choose (exists_outerVelocity_lt_ext hvf hlt
        (outerVelocityPotential ((pAttack / cZero) ^ ((1 : ℝ) / 3)) v_f +
          3 * (pAttack / cZero) ^ ((1 : ℝ) / 3) * cZero / m * τ)) := by
  ext τ
  have hcond : 0 < m ∧ 0 < pAttack ∧ 0 < cZero ∧ 0 < v_f := ⟨hm, hp, hc, hvf⟩
  unfold outerVelocitySolution
  rw [dite_eq_left hcond, dite_eq_left hlt]

private lemma outerVelocitySolution_eq_gt {m pAttack cZero v_f : ℝ}
    (hm : 0 < m) (hp : 0 < pAttack) (hc : 0 < cZero) (hvf : 0 < v_f)
    (hgt : (pAttack / cZero) ^ ((1 : ℝ) / 3) < v_f) :
    let v_a := (pAttack / cZero) ^ ((1 : ℝ) / 3)
    outerVelocitySolution m pAttack cZero v_f =
      fun τ ↦ Classical.choose (exists_outerVelocity_gt_ext
        (Real.rpow_pos_of_pos (div_pos hp hc) _) hgt
        (outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * τ)) := by
  ext τ
  have hcond : 0 < m ∧ 0 < pAttack ∧ 0 < cZero ∧ 0 < v_f := ⟨hm, hp, hc, hvf⟩
  have hnlt : ¬ v_f < (pAttack / cZero) ^ ((1 : ℝ) / 3) := not_lt.mpr hgt.le
  unfold outerVelocitySolution
  rw [dite_eq_left hcond, dite_eq_right hnlt, dite_eq_left hgt]

private lemma outerVelocitySolution_eq_const {m pAttack cZero v_f : ℝ}
    (hm : 0 < m) (hp : 0 < pAttack) (hc : 0 < cZero) (hvf : 0 < v_f)
    (heq : v_f = (pAttack / cZero) ^ ((1 : ℝ) / 3)) :
    outerVelocitySolution m pAttack cZero v_f =
      fun _ ↦ (pAttack / cZero) ^ ((1 : ℝ) / 3) := by
  ext τ
  have hcond : 0 < m ∧ 0 < pAttack ∧ 0 < cZero ∧ 0 < v_f := ⟨hm, hp, hc, hvf⟩
  have hnlt : ¬ v_f < (pAttack / cZero) ^ ((1 : ℝ) / 3) := by rw [heq]; exact lt_irrefl _
  have hngt : ¬ (pAttack / cZero) ^ ((1 : ℝ) / 3) < v_f := by rw [heq]; exact lt_irrefl _
  unfold outerVelocitySolution
  rw [dite_eq_left hcond, dite_eq_right hnlt, dite_eq_right hngt]

/-- `outerVelocitySolution` satisfies `outerVelocitySolution m pAttack cZero v_f 0 = v_f` and
globally solves `IsOuterVelocitySolution` on `[0, ∞)` for every `m > 0`, `pAttack > 0`,
`cZero > 0`, and `v_f > 0`. -/
theorem isOuterVelocitySolution_outerVelocitySolution {m pAttack cZero v_f : ℝ}
    (hm : 0 < m) (hp : 0 < pAttack) (hc : 0 < cZero) (hvf : 0 < v_f) :
    outerVelocitySolution m pAttack cZero v_f 0 = v_f ∧
      IsOuterVelocitySolution m pAttack cZero
        (outerVelocitySolution m pAttack cZero v_f) (Set.Ici 0) := by
  set v_a := (pAttack / cZero) ^ ((1 : ℝ) / 3)
  have hva_pos : 0 < v_a := Real.rpow_pos_of_pos (div_pos hp hc) _
  have hva_cube : v_a ^ 3 = pAttack / cZero := by
    dsimp only [v_a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hp hc).le]; norm_num
  have hp_eq : pAttack = cZero * v_a ^ 3 := by field_simp [hc.ne'] at hva_cube; linarith
  have hrate_pos : 0 < 3 * v_a * cZero / m := by positivity
  rcases lt_trichotomy v_f v_a with hlt | heq | hgt
  · rcases outerVelocity_inv_lt_props hvf hlt with ⟨hg_spec, _, hg_deriv, _⟩
    let g := fun y ↦ Classical.choose (exists_outerVelocity_lt_ext hvf hlt y)
    rw [outerVelocitySolution_eq_lt hm hp hc hvf hlt]
    have hpsi_lt := strictMonoOn_outerVelocityPotential_Ioo hva_pos
      ⟨half_pos hvf, (half_lt_self hvf).trans hlt⟩ ⟨hvf, hlt⟩ (half_lt_self hvf)
    have hg0 : g (outerVelocityPotential v_a v_f) = v_f := by
      rcases hg_spec (outerVelocityPotential v_a v_f) hpsi_lt.le with ⟨hm0, he0⟩
      exact (strictMonoOn_outerVelocityPotential_Ioo hva_pos).injOn
        ⟨(half_pos hvf).trans_le hm0.1, hm0.2⟩ ⟨hvf, hlt⟩ he0
    refine ⟨?_, fun τ hτ ↦ ?_⟩
    · change g (outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * 0) = v_f
      simpa [mul_zero, add_zero] using hg0
    · rw [Set.mem_Ici] at hτ
      set yτ := outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * τ
      have hyτ_gt : outerVelocityPotential v_a (v_f / 2) < yτ := by
        dsimp only [yτ]; linarith [mul_nonneg hrate_pos.le hτ]
      have hgy_pos : 0 < g yτ := (half_pos hvf).trans_le (hg_spec yτ hyτ_gt.le).1.1
      have hlin : HasDerivAt (fun s ↦ outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * s)
          (3 * v_a * cZero / m) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (3 * v_a * cZero / m)).const_add
          (outerVelocityPotential v_a v_f)
      have hcomp := (hg_deriv yτ hyτ_gt).comp τ hlin
      have hcomp' : HasDerivAt
          (fun s ↦ g (outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * s))
          ((pAttack * (g yτ)⁻¹ - cZero * (g yτ) ^ 2) / m) τ := by
        refine hcomp.congr_deriv ?_
        change (v_a ^ 3 - (g yτ) ^ 3) / (3 * v_a * g yτ) * (3 * v_a * cZero / m) =
          (pAttack * (g yτ)⁻¹ - cZero * (g yτ) ^ 2) / m
        rw [hp_eq]; field_simp [hva_pos.ne', hgy_pos.ne', hm.ne']
      exact ⟨hgy_pos, hcomp'⟩
  · rw [outerVelocitySolution_eq_const hm hp hc hvf heq]
    refine ⟨heq.symm, fun τ _ ↦ ⟨hva_pos, ?_⟩⟩
    have hzero : (pAttack * v_a⁻¹ - cZero * v_a ^ 2) / m = 0 := by
      rw [hp_eq]; field_simp [hva_pos.ne', hm.ne']; ring
    rw [hzero]; exact hasDerivAt_const τ v_a
  · rcases outerVelocity_inv_gt_props hva_pos hgt with ⟨hg_spec, _, hg_deriv, _⟩
    let g := fun y ↦ Classical.choose (exists_outerVelocity_gt_ext hva_pos hgt y)
    rw [outerVelocitySolution_eq_gt hm hp hc hvf hgt]
    have hpsi_lt : outerVelocityPotential v_a (2 * v_f) < outerVelocityPotential v_a v_f :=
      strictAntiOn_outerVelocityPotential_Ioi hva_pos
        (Set.mem_Ioi.mpr hgt) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
    have hg0 : g (outerVelocityPotential v_a v_f) = v_f := by
      rcases hg_spec (outerVelocityPotential v_a v_f) hpsi_lt.le with ⟨hm0, he0⟩
      exact (strictAntiOn_outerVelocityPotential_Ioi hva_pos).injOn
        (Set.Ioc_subset_Ioi_self hm0) (Set.mem_Ioi.mpr hgt) he0
    refine ⟨?_, fun τ hτ ↦ ?_⟩
    · change g (outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * 0) = v_f
      simpa [mul_zero, add_zero] using hg0
    · rw [Set.mem_Ici] at hτ
      set yτ := outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * τ
      have hyτ_gt : outerVelocityPotential v_a (2 * v_f) < yτ := by
        dsimp only [yτ]; linarith [mul_nonneg hrate_pos.le hτ]
      have hgy_pos : 0 < g yτ := hva_pos.trans (hg_spec yτ hyτ_gt.le).1.1
      have hlin : HasDerivAt (fun s ↦ outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * s)
          (3 * v_a * cZero / m) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (3 * v_a * cZero / m)).const_add
          (outerVelocityPotential v_a v_f)
      have hcomp := (hg_deriv yτ hyτ_gt).comp τ hlin
      have hcomp' : HasDerivAt
          (fun s ↦ g (outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * s))
          ((pAttack * (g yτ)⁻¹ - cZero * (g yτ) ^ 2) / m) τ := by
        refine hcomp.congr_deriv ?_
        change (v_a ^ 3 - (g yτ) ^ 3) / (3 * v_a * g yτ) * (3 * v_a * cZero / m) =
          (pAttack * (g yτ)⁻¹ - cZero * (g yτ) ^ 2) / m
        rw [hp_eq]; field_simp [hva_pos.ne', hgy_pos.ne', hm.ne']
      exact ⟨hgy_pos, hcomp'⟩

/-- Monotonicity and asymptotic convergence of `outerVelocitySolution` on `[0, ∞)`: it converges
to `v_a = (pAttack / cZero)^{1/3}`, strictly decreases when `v_a < v_f`, and strictly increases
when `v_f < v_a`. -/
theorem tendsto_outerVelocitySolution_atTop {m pAttack cZero v_f : ℝ}
    (hm : 0 < m) (hp : 0 < pAttack) (hc : 0 < cZero) (hvf : 0 < v_f) :
    let v_a := (pAttack / cZero) ^ ((1 : ℝ) / 3)
    Filter.Tendsto (outerVelocitySolution m pAttack cZero v_f) Filter.atTop (nhds v_a) ∧
      (v_a < v_f → StrictAntiOn (outerVelocitySolution m pAttack cZero v_f) (Set.Ici 0)) ∧
      (v_f < v_a → StrictMonoOn (outerVelocitySolution m pAttack cZero v_f) (Set.Ici 0)) := by
  intro v_a
  have hva_pos : 0 < v_a := Real.rpow_pos_of_pos (div_pos hp hc) _
  have hrate_pos : 0 < 3 * v_a * cZero / m := by positivity
  have hy_atTop : Filter.Tendsto
      (fun τ : ℝ ↦ outerVelocityPotential v_a v_f + 3 * v_a * cZero / m * τ)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop (outerVelocityPotential v_a v_f)
      (Filter.Tendsto.const_mul_atTop hrate_pos Filter.tendsto_id)
  rcases lt_trichotomy v_f v_a with hlt | heq | hgt
  · rcases outerVelocity_inv_lt_props hvf hlt with ⟨_, hg_mono, _, hg_lim⟩
    rw [outerVelocitySolution_eq_lt hm hp hc hvf hlt]
    have hpsi_lt := strictMonoOn_outerVelocityPotential_Ioo hva_pos
      ⟨half_pos hvf, (half_lt_self hvf).trans hlt⟩ ⟨hvf, hlt⟩ (half_lt_self hvf)
    refine ⟨hg_lim.comp hy_atTop, fun h ↦ absurd h hlt.asymm, fun _ τ₁ hτ₁ τ₂ hτ₂ hlt_τ ↦ ?_⟩
    rw [Set.mem_Ici] at hτ₁ hτ₂
    exact hg_mono (Set.mem_Ici.mpr (by nlinarith [mul_nonneg hrate_pos.le hτ₁]))
      (Set.mem_Ici.mpr (by nlinarith [mul_nonneg hrate_pos.le hτ₂])) (by nlinarith)
  · rw [outerVelocitySolution_eq_const hm hp hc hvf heq]
    exact ⟨tendsto_const_nhds, fun h ↦ absurd h (by rw [heq]; exact lt_irrefl _),
      fun h ↦ absurd h (by rw [heq]; exact lt_irrefl _)⟩
  · rcases outerVelocity_inv_gt_props hva_pos hgt with ⟨_, hg_anti, _, hg_lim⟩
    rw [outerVelocitySolution_eq_gt hm hp hc hvf hgt]
    have hpsi_lt : outerVelocityPotential v_a (2 * v_f) < outerVelocityPotential v_a v_f :=
      strictAntiOn_outerVelocityPotential_Ioi hva_pos
        (Set.mem_Ioi.mpr hgt) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
    refine ⟨hg_lim.comp hy_atTop, fun _ τ₁ hτ₁ τ₂ hτ₂ hlt_τ ↦ ?_, fun h ↦ absurd h hgt.asymm⟩
    rw [Set.mem_Ici] at hτ₁ hτ₂
    exact hg_anti (Set.mem_Ici.mpr (by nlinarith [mul_nonneg hrate_pos.le hτ₁]))
      (Set.mem_Ici.mpr (by nlinarith [mul_nonneg hrate_pos.le hτ₂])) (by nlinarith)

/-- Uniqueness of solutions to `IsOuterVelocitySolution m pAttack cZero · (Set.Ici 0)` with fixed
initial speed `v 0 = v_f` when `0 < m`, `0 ≤ pAttack`, and `0 < cZero`. -/
theorem outerVelocity_eq_on_Ici {m pAttack cZero : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hm : 0 < m) (hp : 0 ≤ pAttack) (hc : 0 < cZero)
    (h₁ : IsOuterVelocitySolution m pAttack cZero v₁ (Set.Ici 0))
    (h₂ : IsOuterVelocitySolution m pAttack cZero v₂ (Set.Ici 0))
    (h0 : v₁ 0 = v₂ 0) :
    Set.EqOn v₁ v₂ (Set.Ici 0) := by
  intro T hT
  rw [Set.mem_Ici] at hT
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact h0
  · let L : ℝ → ℝ := fun τ ↦ (v₁ τ - v₂ τ) ^ 2
    have hL_cont : ContinuousOn L (Set.Icc 0 T) := fun τ hτ ↦
      ((h₁ τ hτ.1).2.continuousAt.continuousWithinAt.sub
        (h₂ τ hτ.1).2.continuousAt.continuousWithinAt).pow 2
    rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT_pos.le) hL_cont with
      ⟨τₘ, hτₘ_mem, hτₘ_max⟩
    have hL_zero : L τₘ = 0 := by
      rcases eq_or_lt_of_le hτₘ_mem.1 with rfl | hτₘ_pos
      · simp [L, h0]
      · rcases h₁ τₘ hτₘ_pos.le with ⟨hv1_pos, hd1⟩
        rcases h₂ τₘ hτₘ_pos.le with ⟨hv2_pos, hd2⟩
        let derivVal : ℝ :=
          2 * (v₁ τₘ - v₂ τₘ) *
            ((pAttack * (v₁ τₘ)⁻¹ - cZero * (v₁ τₘ) ^ 2) / m -
              (pAttack * (v₂ τₘ)⁻¹ - cZero * (v₂ τₘ) ^ 2) / m)
        have hL_deriv : HasDerivAt L derivVal τₘ := by
          refine ((hd1.sub hd2).pow 2).congr_deriv ?_
          dsimp only [derivVal]; change ↑2 * (v₁ τₘ - v₂ τₘ) ^ (2 - 1) * _ = _; ring
        have hnonneg_deriv : 0 ≤ derivVal := by
          by_contra! hneg
          have hleft : HasDerivWithinAt L derivVal (Set.Iio τₘ) τₘ :=
            hL_deriv.hasDerivWithinAt
          rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hleft
          rcases ((hleft.eventually (gt_mem_nhds hneg)).and
            (Ioo_mem_nhdsLT hτₘ_pos)).exists with ⟨s, hslope, hs_mem⟩
          rw [slope_def_field] at hslope
          have hs_lt : s - τₘ < 0 := sub_neg.mpr hs_mem.2
          have hLs_gt : L τₘ < L s := by
            have hmul := mul_pos_of_neg_of_neg hslope hs_lt
            rw [div_mul_cancel₀ _ hs_lt.ne] at hmul; linarith
          exact not_lt_of_ge (hτₘ_max ⟨hs_mem.1.le, hs_mem.2.le.trans hτₘ_mem.2⟩) hLs_gt
        by_cases heq_m : v₁ τₘ = v₂ τₘ
        · simp [L, heq_m]
        · exfalso
          have hprod : derivVal =
              -(2 * (v₁ τₘ - v₂ τₘ) ^ 2 *
                (pAttack / (v₁ τₘ * v₂ τₘ) + cZero * (v₁ τₘ + v₂ τₘ)) / m) := by
            dsimp only [derivVal]; field_simp [hv1_pos.ne', hv2_pos.ne', hm.ne']; ring
          rw [hprod] at hnonneg_deriv
          have hsq_pos : 0 < (v₁ τₘ - v₂ τₘ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq_m)
          have hfac_pos : 0 < pAttack / (v₁ τₘ * v₂ τₘ) + cZero * (v₁ τₘ + v₂ τₘ) :=
            add_pos_of_nonneg_of_pos (div_nonneg hp (mul_pos hv1_pos hv2_pos).le)
              (mul_pos hc (add_pos hv1_pos hv2_pos))
          have : 0 < 2 * (v₁ τₘ - v₂ τₘ) ^ 2 *
              (pAttack / (v₁ τₘ * v₂ τₘ) + cZero * (v₁ τₘ + v₂ τₘ)) / m := by positivity
          linarith
    have hL_T_le : L T ≤ L τₘ := hτₘ_max ⟨hT, le_rfl⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Global existence and uniqueness on `[0, ∞)` for the outer post-escape velocity differential
equation with positive parameters `m`, `pAttack`, `cZero`, and `v_f > 0`, converging as
`τ → +∞` to `(pAttack / cZero)^{1/3}`. -/
theorem existsUnique_isOuterVelocitySolution {m pAttack cZero v_f : ℝ}
    (hm : 0 < m) (hp : 0 < pAttack) (hc : 0 < cZero) (hvf : 0 < v_f) :
    (IsOuterVelocitySolution m pAttack cZero
        (outerVelocitySolution m pAttack cZero v_f) (Set.Ici 0) ∧
      outerVelocitySolution m pAttack cZero v_f 0 = v_f ∧
      Filter.Tendsto (outerVelocitySolution m pAttack cZero v_f)
        Filter.atTop (nhds ((pAttack / cZero) ^ ((1 : ℝ) / 3)))) ∧
      ∀ v : ℝ → ℝ, IsOuterVelocitySolution m pAttack cZero v (Set.Ici 0) → v 0 = v_f →
        Set.EqOn v (outerVelocitySolution m pAttack cZero v_f) (Set.Ici 0) := by
  have hsol := isOuterVelocitySolution_outerVelocitySolution hm hp hc hvf
  have hlim := (tendsto_outerVelocitySolution_atTop hm hp hc hvf).1
  refine ⟨⟨hsol.2, hsol.1, hlim⟩, fun v hv hv0 ↦
    outerVelocity_eq_on_Ici hm hp.le hc hv hsol.2 (hv0.trans hsol.1.symm)⟩

end Papers.arxiv_2507_02992

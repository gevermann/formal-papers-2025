module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timir Karmakar, Amrita Mandal, "Intelligent
   backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity
   in a composite porous channel filled with an anisotropic porous layer", arXiv:2510.08745
   (v1), https://arxiv.org/abs/2510.08745v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Darcy-Number Matched Asymptotic Analysis

Formalization of the singular perturbation and matched asymptotic expansion for small Darcy number
(`Da \ll 1`, `\epsilon = Da^{-1/2} \gg 1`) in steady unidirectional Couette-Poiseuille flow through
a composite channel with a lower anisotropic Brinkman-Forchheimer-Darcy porous layer
(`0 \le y \le \lambda`) and an upper variable-viscosity Newtonian fluid layer
(`\lambda \le y \le 1`), following Section 4.2 of Karmakar and
Mandal (`arXiv:2510.08745v1`).

## Main declarations
- `smallDaPorousOp`, `smallDaPorousOp_eq_div_sq`: Rescaled singular perturbation porous
  differential operator `(M / \epsilon^2) u'' - a u - (F b / \epsilon) u^2 + 1 / \epsilon^2`
  and its algebraic equivalence with the governing porous ODE divided by `\epsilon^2`.
- `smallDaOuter`, `smallDaOuter_pos`, `smallDaOuter_eq_root`, `existsUnique_pos_outer_root`,
  `smallDaOuter_asymptotic_bound`: Outer porous velocity `u_p^{out}`, positivity, quadratic root
  characterization, uniqueness among positive roots, and `O(\epsilon^{-5})` gap bound below
  `1 / (a \epsilon^2)`.
- `smallDaInner`, `smallDaComp`, `tendsto_smallDaInner_atTop`, `prandtl_matching_identity`: Inner
  boundary-layer profile in the stretched variable `\xi = \epsilon y`, Prandtl matching limit
  `\lim_{\xi \to \infty} u_p^{in}(\xi) = u_p^{out}`, and composite solution `u^{comp}`.
- `smallDaInner_repaired_ode`, `erratum_smallDa_inner_homog_obstruction`: Verification of the
  repaired inhomogeneous inner ODE `(u_p^{in})'' - (a / M) u_p^{in} + (a / M) u_p^{out} = 0` and
  proof that any `C^2` solution of the printed homogeneous ODE vanishing at `0` with a finite
  far-field limit must vanish identically.
- `smallDaPorousOp_smallDaComp_eq`, `abs_smallDaPorousOp_smallDaComp_le`: Exact composite ODE
  residual identity and exponential boundary-layer decay bound.
- `smallDaFluid`, `smallDaT1`, `smallDaT2`, `smallDaT1Printed`, `smallDaT2Printed`,
  `smallDaFluid_ode`, `smallDaFluid_interface_eq`, `smallDaFluid_upper_eq`,
  `erratum_smallDa_constants_counterexample`: Matched fluid-layer velocity profile, exact ODE
  verification, unique repaired constants `T_1, T_2` satisfying interface velocity continuity and
  upper-plate no-slip, and a concrete counterexample on Fig. 2(a) / Table 1 parameters showing
  that the printed constants `T_1, T_2` violate interface continuity.

## Source correspondence
- Eq. (42): `smallDaPorousOp`, `smallDaPorousOp_def`, `smallDaPorousOp_apply`,
  `smallDaPorousOp_eq_div_sq`.
- Eq. (43): `smallDaOuter`, `smallDaOuter_def`, `smallDaOuter_pos`,
  `smallDaOuter_eq_root`, `smallDaOuter_nondim_eq`, `existsUnique_pos_outer_root`,
  `smallDaOuter_asymptotic_bound`.
- Eqs. (44)–(46): `smallDaInner`, `smallDaComp`,
  `smallDaInner_at_eps_mul`, `smallDaComp_zero`, `tendsto_smallDaInner_atTop`,
  `prandtl_matching_identity`, `smallDaInner_repaired_ode`,
  `erratum_smallDa_inner_homog_obstruction`, `smallDaPorousOp_smallDaComp_eq`,
  `abs_smallDaPorousOp_smallDaComp_le`.
- Eqs. (47)–(49): `smallDaFluid`, `smallDaT1`, `smallDaT2`,
  `smallDaT1Printed`, `smallDaT2Printed`, `smallDaFluid_ode`, `smallDaFluid_interface_eq`,
  `smallDaFluid_upper_eq`, `existsUnique_smallDa_fluid_constants`,
  `erratum_smallDa_constants_counterexample`.

## Formalization Notes
1. **Inner boundary-layer ODE**: Rescaling the porous momentum equation with
   `\xi = \epsilon y` and `u_p = O(\epsilon^{-2})` retains the leading-order pressure-gradient
   source `+(a / M) u_p^{out}`, yielding `(u_p^{in})'' - (a / M) u_p^{in} + (a / M) u_p^{out} = 0`.
   The printed homogeneous equation `(u_p^{in})'' - (a / M) u_p^{in} = 0` has only the trivial
   bounded solution `w = 0` vanishing at `\xi = 0` (`erratum_smallDa_inner_homog_obstruction`),
   which cannot match `u_p^{out} > 0` as `\xi \to +\infty`.
2. **Fluid-layer integration constants (Eqs. (48)–(49))**: Both formulas
   print `e^{-\sqrt{a / M}} \epsilon \lambda` with `\epsilon \lambda` outside the exponential
   braces instead of `e^{-\sqrt{a / M} \epsilon \lambda}`, breaking interface velocity continuity
   `u_f(\lambda) = u^{comp}(\lambda)` (`erratum_smallDa_constants_counterexample`).
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2510_08745

/-! ### Rescaled Singular Perturbation Operator -/

/-- Rescaled singular perturbation differential operator in the anisotropic porous layer for small
Darcy number: `(M / ε ^ 2) u''(y) - a u(y) - (F b / ε) u(y) ^ 2 + 1 / ε ^ 2`. -/
@[expose] noncomputable def smallDaPorousOp (M a F b ε : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  (M / ε ^ 2) * deriv (deriv u) y - a * u y - (F * b / ε) * u y ^ 2 + 1 / ε ^ 2

/-- Definitional unfolding lemma for `smallDaPorousOp`. -/
theorem smallDaPorousOp_def (M a F b ε : ℝ) (u : ℝ → ℝ) (y : ℝ) :
    smallDaPorousOp M a F b ε u y =
      (M / ε ^ 2) * deriv (deriv u) y - a * u y - (F * b / ε) * u y ^ 2 + 1 / ε ^ 2 :=
  rfl

/-- Evaluation lemma for `smallDaPorousOp`. -/
@[simp, grind =]
theorem smallDaPorousOp_apply (M a F b ε : ℝ) (u : ℝ → ℝ) (y : ℝ) :
    smallDaPorousOp M a F b ε u y =
      (M / ε ^ 2) * deriv (deriv u) y - a * u y - (F * b / ε) * u y ^ 2 + 1 / ε ^ 2 :=
  rfl

/-- Equivalence between the rescaled singular perturbation operator and the non-dimensional porous
momentum operator divided by `ε ^ 2` when `ε ≠ 0`. -/
theorem smallDaPorousOp_eq_div_sq {M a F b ε : ℝ} (hε : ε ≠ 0) (u : ℝ → ℝ) (y : ℝ) :
    smallDaPorousOp M a F b ε u y =
      (1 + M * deriv (deriv u) y - ε ^ 2 * a * u y - F * b * ε * u y ^ 2) / ε ^ 2 := by
  rw [smallDaPorousOp_def]
  field_simp [hε]
  ring

/-! ### Outer Solution for Small Darcy Number -/

/-- Leading-order outer velocity `u_p^{out}` in the porous layer for small Darcy number:
`(1 / 2) * (-(a ε / (F b)) + sqrt ((a ε / (F b)) ^ 2 + 4 / (F b ε)))`. -/
@[expose] noncomputable def smallDaOuter (a F b ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(a * ε / (F * b)) + Real.sqrt ((a * ε / (F * b)) ^ 2 + 4 / (F * b * ε)))

/-- Definitional unfolding lemma for `smallDaOuter`. -/
theorem smallDaOuter_def (a F b ε : ℝ) :
    smallDaOuter a F b ε =
      (1 / 2 : ℝ) * (-(a * ε / (F * b)) + Real.sqrt ((a * ε / (F * b)) ^ 2 + 4 / (F * b * ε))) :=
  rfl

/-- Strict positivity of the outer velocity `smallDaOuter a F b ε` for `0 < F`, `0 < b`, `0 < ε`. -/
theorem smallDaOuter_pos {a F b ε : ℝ} (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    0 < smallDaOuter a F b ε := by
  rw [smallDaOuter_def]
  set B : ℝ := a * ε / (F * b)
  set C : ℝ := 4 / (F * b * ε)
  have hC : 0 < C := by positivity
  have hlt : B ^ 2 < B ^ 2 + C := lt_add_of_pos_right (B ^ 2) hC
  have hsqrt : |B| < Real.sqrt (B ^ 2 + C) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) hlt
  have hB_lt : B < Real.sqrt (B ^ 2 + C) := (le_abs_self B).trans_lt hsqrt
  linarith

/-- Quadratic root identity satisfied by `smallDaOuter a F b ε`:
`(F b / ε) (u_p^{out}) ^ 2 + a u_p^{out} - 1 / ε ^ 2 = 0`. -/
theorem smallDaOuter_eq_root {a F b ε : ℝ} (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    (F * b / ε) * (smallDaOuter a F b ε) ^ 2 + a * smallDaOuter a F b ε - 1 / ε ^ 2 = 0 := by
  have h2u :
      2 * smallDaOuter a F b ε + a * ε / (F * b) =
        Real.sqrt ((a * ε / (F * b)) ^ 2 + 4 / (F * b * ε)) := by
    rw [smallDaOuter_def]
    ring
  have hsq :
      (2 * smallDaOuter a F b ε + a * ε / (F * b)) ^ 2 =
        (a * ε / (F * b)) ^ 2 + 4 / (F * b * ε) := by
    rw [h2u, Real.sq_sqrt (by positivity)]
  calc
    (F * b / ε) * (smallDaOuter a F b ε) ^ 2 + a * smallDaOuter a F b ε - 1 / ε ^ 2
      = (F * b / (4 * ε)) * ((2 * smallDaOuter a F b ε + a * ε / (F * b)) ^ 2 -
          ((a * ε / (F * b)) ^ 2 + 4 / (F * b * ε))) := by
        field_simp [hF.ne', hb.ne', hε.ne']
        ring
    _ = 0 := by rw [hsq, sub_self, mul_zero]

/-- Cleared-denominator quadratic root identity `ε ^ 2 a u_p^{out} + F b ε (u_p^{out}) ^ 2 = 1`. -/
theorem smallDaOuter_nondim_eq {a F b ε : ℝ} (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    ε ^ 2 * a * smallDaOuter a F b ε + F * b * ε * (smallDaOuter a F b ε) ^ 2 = 1 := by
  have hroot := smallDaOuter_eq_root (a := a) hF hb hε
  have hmul :
      ε ^ 2 * ((F * b / ε) * (smallDaOuter a F b ε) ^ 2 +
        a * smallDaOuter a F b ε - 1 / ε ^ 2) = 0 := by
    rw [hroot, mul_zero]
  have hid :
      ε ^ 2 * ((F * b / ε) * (smallDaOuter a F b ε) ^ 2 +
        a * smallDaOuter a F b ε - 1 / ε ^ 2) =
      ε ^ 2 * a * smallDaOuter a F b ε + F * b * ε * (smallDaOuter a F b ε) ^ 2 - 1 := by
    field_simp [hε.ne']
    ring
  linarith

/-- `smallDaOuter a F b ε` is the unique positive real root of
`(F b / ε) u ^ 2 + a u - 1 / ε ^ 2 = 0` when `0 < a`, `0 < F`, `0 < b`, `0 < ε`. -/
theorem existsUnique_pos_outer_root {a F b ε : ℝ}
    (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    ∃! u : ℝ, 0 < u ∧ (F * b / ε) * u ^ 2 + a * u - 1 / ε ^ 2 = 0 := by
  refine ⟨smallDaOuter a F b ε,
    ⟨smallDaOuter_pos hF hb hε, smallDaOuter_eq_root hF hb hε⟩, ?_⟩
  rintro u ⟨hu_pos, hu_eq⟩
  have hroot := smallDaOuter_eq_root (a := a) hF hb hε
  have hdiff :
      (u - smallDaOuter a F b ε) *
        ((F * b / ε) * (u + smallDaOuter a F b ε) + a) = 0 := by
    linear_combination hu_eq - hroot
  have hpos_factor : 0 < (F * b / ε) * (u + smallDaOuter a F b ε) + a := by
    have hout_pos : 0 < smallDaOuter a F b ε := smallDaOuter_pos hF hb hε
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos_factor.ne')

/-- Asymptotic gap bound showing `0 < 1 / (a ε ^ 2) - smallDaOuter a F b ε ≤ F b / (a ^ 3 ε ^ 5)`
for all `0 < a`, `0 < F`, `0 < b`, `0 < ε`. -/
theorem smallDaOuter_asymptotic_bound {a F b ε : ℝ}
    (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) :
    0 < 1 / (a * ε ^ 2) - smallDaOuter a F b ε ∧
      1 / (a * ε ^ 2) - smallDaOuter a F b ε ≤ F * b / (a ^ 3 * ε ^ 5) := by
  set u := smallDaOuter a F b ε
  have hu_pos : 0 < u := smallDaOuter_pos hF hb hε
  have hroot : (F * b / ε) * u ^ 2 + a * u - 1 / ε ^ 2 = 0 :=
    smallDaOuter_eq_root hF hb hε
  have hgap : 1 / (a * ε ^ 2) - u = (F * b / (a * ε)) * u ^ 2 := by
    have ha_ne : a ≠ 0 := ha.ne'
    have h1 : a * (1 / (a * ε ^ 2) - u) = (F * b / ε) * u ^ 2 := by
      calc
        a * (1 / (a * ε ^ 2) - u) = 1 / ε ^ 2 - a * u := by field_simp [ha_ne]
        _ = (F * b / ε) * u ^ 2 := by linarith
    calc
      1 / (a * ε ^ 2) - u = (a * (1 / (a * ε ^ 2) - u)) / a := by field_simp [ha_ne]
      _ = ((F * b / ε) * u ^ 2) / a := by rw [h1]
      _ = (F * b / (a * ε)) * u ^ 2 := by ring
  have hgap_pos : 0 < 1 / (a * ε ^ 2) - u := by
    rw [hgap]
    positivity
  refine ⟨hgap_pos, ?_⟩
  have hu_le : u ≤ 1 / (a * ε ^ 2) := by linarith
  have hu_sq_le : u ^ 2 ≤ (1 / (a * ε ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith) hu_le
  rw [hgap]
  calc
    (F * b / (a * ε)) * u ^ 2 ≤ (F * b / (a * ε)) * (1 / (a * ε ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hu_sq_le (by positivity)
    _ = F * b / (a ^ 3 * ε ^ 5) := by ring

/-! ### Inner Boundary Layer, Prandtl Matching, and Composite Residual -/

/-- Inner boundary-layer velocity profile `u_p^{in}(ξ) = u_p^{out} (1 - exp (-sqrt (a / M) * ξ))`
in the stretched coordinate `ξ = ε y`. -/
@[expose]
noncomputable def smallDaInner (M a F b ε ξ : ℝ) : ℝ :=
  smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * ξ))

/-- Definitional unfolding lemma for `smallDaInner`. -/
theorem smallDaInner_def (M a F b ε ξ : ℝ) :
    smallDaInner M a F b ε ξ =
      smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * ξ)) :=
  rfl

/-- Evaluation lemma for `smallDaInner`. -/
@[simp, grind =]
theorem smallDaInner_apply (M a F b ε ξ : ℝ) :
    smallDaInner M a F b ε ξ =
      smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * ξ)) :=
  rfl

/-- Composite matched asymptotic velocity profile
`u^{comp}(y) = u_p^{out} (1 - exp (-sqrt (a / M) * (ε * y)))` in the porous layer. -/
@[expose]
noncomputable def smallDaComp (M a F b ε y : ℝ) : ℝ :=
  smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * (ε * y)))

/-- Definitional unfolding lemma for `smallDaComp`. -/
theorem smallDaComp_def (M a F b ε y : ℝ) :
    smallDaComp M a F b ε y =
      smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * (ε * y))) :=
  rfl

/-- Evaluation lemma for `smallDaComp`. -/
@[simp, grind =]
theorem smallDaComp_apply (M a F b ε y : ℝ) :
    smallDaComp M a F b ε y =
      smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * (ε * y))) :=
  rfl

/-- Relation `u_p^{in}(ε y) = u^{comp}(y)` between the inner and composite profiles. -/
theorem smallDaInner_at_eps_mul (M a F b ε y : ℝ) :
    smallDaInner M a F b ε (ε * y) = smallDaComp M a F b ε y :=
  rfl

/-- No-slip boundary value `u_p^{in}(0) = 0` at the stationary lower wall. -/
theorem smallDaInner_zero (M a F b ε : ℝ) : smallDaInner M a F b ε 0 = 0 := by
  simp

/-- No-slip boundary value `u^{comp}(0) = 0` at the stationary lower wall. -/
theorem smallDaComp_zero (M a F b ε : ℝ) : smallDaComp M a F b ε 0 = 0 := by
  simp

/-- Prandtl far-field matching limit `\lim_{ξ \to +\infty} u_p^{in}(ξ) = u_p^{out}` for
`0 < a` and `0 < M`. -/
theorem tendsto_smallDaInner_atTop {M a : ℝ} (ha : 0 < a) (hM : 0 < M) (F b ε : ℝ) :
    Filter.Tendsto (fun ξ ↦ smallDaInner M a F b ε ξ) Filter.atTop
      (nhds (smallDaOuter a F b ε)) := by
  have hk : 0 < Real.sqrt (a / M) := Real.sqrt_pos.mpr (div_pos ha hM)
  have hneg : Filter.Tendsto (fun ξ : ℝ ↦ -Real.sqrt (a / M) * ξ) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp (-Real.sqrt (a / M) * ξ))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hsub : Filter.Tendsto (fun ξ : ℝ ↦ 1 - Real.exp (-Real.sqrt (a / M) * ξ))
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hmul : Filter.Tendsto
      (fun ξ : ℝ ↦ smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * ξ)))
      Filter.atTop (nhds (smallDaOuter a F b ε * (1 - 0))) :=
    tendsto_const_nhds.mul hsub
  simpa [smallDaInner_def] using hmul

/-- Prandtl composite matching identity `u^{out} + u^{in}(ε y) - (u^{in})^{out} = u^{comp}(y)`,
where `(u^{in})^{out} = \lim_{ξ \to +\infty} u^{in}(ξ)`. -/
theorem prandtl_matching_identity {M a : ℝ} (ha : 0 < a) (hM : 0 < M) (F b ε y : ℝ) :
    ∃ u_in_out : ℝ,
      Filter.Tendsto (fun ξ ↦ smallDaInner M a F b ε ξ) Filter.atTop (nhds u_in_out) ∧
      smallDaOuter a F b ε + smallDaInner M a F b ε (ε * y) - u_in_out =
        smallDaComp M a F b ε y := by
  refine ⟨smallDaOuter a F b ε, tendsto_smallDaInner_atTop ha hM F b ε, ?_⟩
  rw [smallDaInner_at_eps_mul]
  ring

private lemma hasDerivAt_smallDaInner (M a F b ε ξ : ℝ) :
    HasDerivAt (smallDaInner M a F b ε)
      (smallDaOuter a F b ε * Real.sqrt (a / M) *
        Real.exp (-Real.sqrt (a / M) * ξ)) ξ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -Real.sqrt (a / M) * x) (-Real.sqrt (a / M)) ξ := by
    simpa using (hasDerivAt_id' ξ).const_mul (-Real.sqrt (a / M))
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.sqrt (a / M) * x))
      (Real.exp (-Real.sqrt (a / M) * ξ) * (-Real.sqrt (a / M))) ξ :=
    hlin.exp
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-Real.sqrt (a / M) * x))
      (-(Real.exp (-Real.sqrt (a / M) * ξ) * (-Real.sqrt (a / M)))) ξ :=
    hexp.const_sub 1
  refine (hsub.const_mul (smallDaOuter a F b ε)).congr_deriv ?_
  ring

/-- First derivative of `smallDaInner` with respect to the stretched variable `ξ`. -/
theorem deriv_smallDaInner (M a F b ε ξ : ℝ) :
    deriv (smallDaInner M a F b ε) ξ =
      smallDaOuter a F b ε * Real.sqrt (a / M) *
        Real.exp (-Real.sqrt (a / M) * ξ) :=
  (hasDerivAt_smallDaInner M a F b ε ξ).deriv

private lemma hasDerivAt_deriv_smallDaInner {M a : ℝ} (ha : 0 < a) (hM : 0 < M)
    (F b ε ξ : ℝ) :
    HasDerivAt (deriv (smallDaInner M a F b ε))
      (-smallDaOuter a F b ε * (a / M) * Real.exp (-Real.sqrt (a / M) * ξ)) ξ := by
  have hfn : deriv (smallDaInner M a F b ε) = fun x : ℝ ↦
      smallDaOuter a F b ε * Real.sqrt (a / M) * Real.exp (-Real.sqrt (a / M) * x) := by
    ext x
    exact deriv_smallDaInner M a F b ε x
  rw [hfn]
  have hlin : HasDerivAt (fun x : ℝ ↦ -Real.sqrt (a / M) * x) (-Real.sqrt (a / M)) ξ := by
    simpa using (hasDerivAt_id' ξ).const_mul (-Real.sqrt (a / M))
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.sqrt (a / M) * x))
      (Real.exp (-Real.sqrt (a / M) * ξ) * (-Real.sqrt (a / M))) ξ :=
    hlin.exp
  refine (hexp.const_mul (smallDaOuter a F b ε * Real.sqrt (a / M))).congr_deriv ?_
  have hsq : Real.sqrt (a / M) ^ 2 = a / M := Real.sq_sqrt (div_pos ha hM).le
  calc
    smallDaOuter a F b ε * Real.sqrt (a / M) *
        (Real.exp (-Real.sqrt (a / M) * ξ) * (-Real.sqrt (a / M)))
      = -smallDaOuter a F b ε * Real.sqrt (a / M) ^ 2 *
          Real.exp (-Real.sqrt (a / M) * ξ) := by ring
    _ = -smallDaOuter a F b ε * (a / M) *
          Real.exp (-Real.sqrt (a / M) * ξ) := by rw [hsq]

/-- Second derivative of `smallDaInner` with respect to `ξ` when `0 < a` and `0 < M`. -/
theorem deriv_deriv_smallDaInner {M a : ℝ} (ha : 0 < a) (hM : 0 < M) (F b ε ξ : ℝ) :
    deriv (deriv (smallDaInner M a F b ε)) ξ =
      -smallDaOuter a F b ε * (a / M) * Real.exp (-Real.sqrt (a / M) * ξ) :=
  (hasDerivAt_deriv_smallDaInner ha hM F b ε ξ).deriv

/-- Repaired inhomogeneous inner boundary-layer ODE:
`d^2 u_p^{in} / dξ^2 - (a / M) u_p^{in} + (a / M) u_p^{out} = 0` for all `ξ : ℝ`. -/
theorem smallDaInner_repaired_ode {M a : ℝ} (ha : 0 < a) (hM : 0 < M) (F b ε ξ : ℝ) :
    deriv (deriv (smallDaInner M a F b ε)) ξ - (a / M) * smallDaInner M a F b ε ξ +
      (a / M) * smallDaOuter a F b ε = 0 := by
  rw [deriv_deriv_smallDaInner ha hM, smallDaInner_def]
  ring

/-- Nonzero residual of `smallDaInner` under the printed homogeneous inner ODE operator:
`d^2 u_p^{in} / dξ^2 - (a / M) u_p^{in} = -(a / M) u_p^{out}`. -/
theorem smallDaInner_homog_residual {M a : ℝ} (ha : 0 < a) (hM : 0 < M) (F b ε ξ : ℝ) :
    deriv (deriv (smallDaInner M a F b ε)) ξ - (a / M) * smallDaInner M a F b ε ξ =
      -(a / M) * smallDaOuter a F b ε := by
  have h := smallDaInner_repaired_ode ha hM F b ε ξ
  linarith

/-- Any `C ^ 2` function `w : ℝ → ℝ` satisfying the printed homogeneous inner ODE
`w''(ξ) - (a / M) w(ξ) = 0` with `w(0) = 0` and a finite far-field limit `w(ξ) → L` as
`ξ → +∞` must satisfy `L = 0` and `w = 0`. -/
theorem homog_inner_solution_eq_zero {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hode : ∀ ξ, deriv (deriv w) ξ - (a / M) * w ξ = 0)
    (hw0 : w 0 = 0) {L : ℝ} (hlim : Filter.Tendsto w Filter.atTop (nhds L)) :
    L = 0 ∧ w = 0 := by
  set k : ℝ := Real.sqrt (a / M)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos ha hM)
  have hk_sq : k ^ 2 = a / M := Real.sq_sqrt (div_pos ha hM).le
  have hw_diff : Differentiable ℝ w := hw.differentiable (by decide)
  have hw2 : ContDiff ℝ ((1 : ℕ) + 1) w := hw
  have hw'_diff : Differentiable ℝ (deriv w) :=
    (contDiff_succ_iff_deriv.mp hw2).2.2.differentiable (by decide)
  set gPlus : ℝ → ℝ := fun ξ ↦ Real.exp (-k * ξ) * (deriv w ξ + k * w ξ)
  set gMinus : ℝ → ℝ := fun ξ ↦ Real.exp (k * ξ) * (deriv w ξ - k * w ξ)
  have hgPlus_const : ∀ ξ : ℝ, gPlus ξ = deriv w 0 := by
    have hderiv0 : ∀ ξ : ℝ, HasDerivAt gPlus 0 ξ := by
      intro ξ
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-k * x))
          (Real.exp (-k * ξ) * (-k)) ξ := by
        simpa using ((hasDerivAt_id' ξ).const_mul (-k)).exp
      have hcomb : HasDerivAt (fun x : ℝ ↦ deriv w x + k * w x)
          (deriv (deriv w) ξ + k * deriv w ξ) ξ :=
        (hw'_diff ξ).hasDerivAt.add ((hw_diff ξ).hasDerivAt.const_mul k)
      refine (hexp.mul hcomb).congr_deriv ?_
      calc
        Real.exp (-k * ξ) * (-k) * (deriv w ξ + k * w ξ) +
            Real.exp (-k * ξ) * (deriv (deriv w) ξ + k * deriv w ξ)
          = Real.exp (-k * ξ) * (deriv (deriv w) ξ - k ^ 2 * w ξ) := by ring
        _ = Real.exp (-k * ξ) * (deriv (deriv w) ξ - (a / M) * w ξ) := by rw [hk_sq]
        _ = 0 := by rw [hode ξ, mul_zero]
    have hdiff : Differentiable ℝ gPlus := fun ξ ↦ (hderiv0 ξ).differentiableAt
    intro ξ
    have hconst := is_const_of_deriv_eq_zero hdiff (fun x ↦ (hderiv0 x).deriv) ξ 0
    have hg0 : gPlus 0 = deriv w 0 := by
      simp [gPlus, hw0]
    exact hconst.trans hg0
  have hgMinus_const : ∀ ξ : ℝ, gMinus ξ = deriv w 0 := by
    have hderiv0 : ∀ ξ : ℝ, HasDerivAt gMinus 0 ξ := by
      intro ξ
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (k * x))
          (Real.exp (k * ξ) * k) ξ := by
        simpa using ((hasDerivAt_id' ξ).const_mul k).exp
      have hcomb : HasDerivAt (fun x : ℝ ↦ deriv w x - k * w x)
          (deriv (deriv w) ξ - k * deriv w ξ) ξ :=
        (hw'_diff ξ).hasDerivAt.sub ((hw_diff ξ).hasDerivAt.const_mul k)
      refine (hexp.mul hcomb).congr_deriv ?_
      calc
        Real.exp (k * ξ) * k * (deriv w ξ - k * w ξ) +
            Real.exp (k * ξ) * (deriv (deriv w) ξ - k * deriv w ξ)
          = Real.exp (k * ξ) * (deriv (deriv w) ξ - k ^ 2 * w ξ) := by ring
        _ = Real.exp (k * ξ) * (deriv (deriv w) ξ - (a / M) * w ξ) := by rw [hk_sq]
        _ = 0 := by rw [hode ξ, mul_zero]
    have hdiff : Differentiable ℝ gMinus := fun ξ ↦ (hderiv0 ξ).differentiableAt
    intro ξ
    have hconst := is_const_of_deriv_eq_zero hdiff (fun x ↦ (hderiv0 x).deriv) ξ 0
    have hg0 : gMinus 0 = deriv w 0 := by
      simp [gMinus, hw0]
    exact hconst.trans hg0
  have hrep : ∀ ξ : ℝ, 2 * k * w ξ = deriv w 0 * (Real.exp (k * ξ) - Real.exp (-k * ξ)) := by
    intro ξ
    have hp := hgPlus_const ξ
    have hm := hgMinus_const ξ
    have h1 : deriv w ξ + k * w ξ = deriv w 0 * Real.exp (k * ξ) := by
      have hexp_mul : Real.exp (k * ξ) * Real.exp (-k * ξ) = 1 := by
        rw [← Real.exp_add]
        have hzero : k * ξ + -k * ξ = 0 := by ring
        rw [hzero, Real.exp_zero]
      calc
        deriv w ξ + k * w ξ
          = Real.exp (k * ξ) * Real.exp (-k * ξ) * (deriv w ξ + k * w ξ) := by
            rw [hexp_mul, one_mul]
        _ = Real.exp (k * ξ) * gPlus ξ := by simp [gPlus]; ring
        _ = deriv w 0 * Real.exp (k * ξ) := by rw [hp]; ring
    have h2 : deriv w ξ - k * w ξ = deriv w 0 * Real.exp (-k * ξ) := by
      have hexp_mul : Real.exp (-k * ξ) * Real.exp (k * ξ) = 1 := by
        rw [← Real.exp_add]
        have hzero : -k * ξ + k * ξ = 0 := by ring
        rw [hzero, Real.exp_zero]
      calc
        deriv w ξ - k * w ξ
          = Real.exp (-k * ξ) * Real.exp (k * ξ) * (deriv w ξ - k * w ξ) := by
            rw [hexp_mul, one_mul]
        _ = Real.exp (-k * ξ) * gMinus ξ := by simp [gMinus]; ring
        _ = deriv w 0 * Real.exp (-k * ξ) := by rw [hm]; ring
    linarith
  have hd0 : deriv w 0 = 0 := by
    by_contra hc
    have hdiv : ∀ ξ : ℝ,
        Real.exp (k * ξ) - Real.exp (-k * ξ) = (2 * k / deriv w 0) * w ξ := by
      intro ξ
      have h := hrep ξ
      calc
        Real.exp (k * ξ) - Real.exp (-k * ξ)
          = (deriv w 0 * (Real.exp (k * ξ) - Real.exp (-k * ξ))) / deriv w 0 := by
            field_simp [hc]
        _ = (2 * k * w ξ) / deriv w 0 := by rw [h]
        _ = (2 * k / deriv w 0) * w ξ := by ring
    have hnhds : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp (k * ξ) - Real.exp (-k * ξ))
        Filter.atTop (nhds ((2 * k / deriv w 0) * L)) := by
      simp_rw [hdiv]
      exact hlim.const_mul (2 * k / deriv w 0)
    have hatTop1 : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp (k * ξ)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hk Filter.tendsto_id)
    have hbot : Filter.Tendsto (fun ξ : ℝ ↦ -k * ξ) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) Filter.tendsto_id
    have hzero : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp (-k * ξ)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hbot
    have hatTop : Filter.Tendsto (fun ξ : ℝ ↦ Real.exp (k * ξ) - Real.exp (-k * ξ))
        Filter.atTop Filter.atTop := by
      simpa [sub_eq_add_neg] using hatTop1.atTop_add hzero.neg
    exact not_tendsto_atTop_of_tendsto_nhds hnhds hatTop
  have hw_eq : w = 0 := by
    ext ξ
    have h := hrep ξ
    rw [hd0, zero_mul] at h
    have h2k : 2 * k ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left h2k
  refine ⟨?_, hw_eq⟩
  have hlim0 : Filter.Tendsto w Filter.atTop (nhds 0) := by
    rw [hw_eq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim0

/-- Obstruction showing why the printed homogeneous inner equation cannot satisfy far-field
Prandtl matching: any `C ^ 2` solution `w` of `w'' - (a / M) w = 0` with `w(0) = 0` and
`w(ξ) → L` satisfies `L = 0` and `w = 0`, so `L ≠ smallDaOuter a F b ε`, while
`smallDaInner` has nonzero homogeneous residual `-(a / M) * smallDaOuter a F b ε ≠ 0`. -/
theorem erratum_smallDa_inner_homog_obstruction {M a F b ε : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hode : ∀ ξ, deriv (deriv w) ξ - (a / M) * w ξ = 0)
    (hw0 : w 0 = 0) {L : ℝ} (hlim : Filter.Tendsto w Filter.atTop (nhds L)) :
    L = 0 ∧ w = 0 ∧ L ≠ smallDaOuter a F b ε ∧
      (∀ ξ, deriv (deriv (smallDaInner M a F b ε)) ξ -
        (a / M) * smallDaInner M a F b ε ξ = -(a / M) * smallDaOuter a F b ε) ∧
      -(a / M) * smallDaOuter a F b ε ≠ 0 := by
  obtain ⟨hL, hw_eq⟩ := homog_inner_solution_eq_zero hM ha hw hode hw0 hlim
  have hout : 0 < smallDaOuter a F b ε := smallDaOuter_pos hF hb hε
  have hne_out : L ≠ smallDaOuter a F b ε := by
    rw [hL]
    exact hout.ne
  have hres_ne : -(a / M) * smallDaOuter a F b ε ≠ 0 := by
    have hpos : 0 < (a / M) * smallDaOuter a F b ε := mul_pos (div_pos ha hM) hout
    linarith
  exact ⟨hL, hw_eq, hne_out, smallDaInner_homog_residual ha hM F b ε, hres_ne⟩

private lemma hasDerivAt_smallDaComp (M a F b ε y : ℝ) :
    HasDerivAt (smallDaComp M a F b ε)
      (smallDaOuter a F b ε * (Real.sqrt (a / M) * ε) *
        Real.exp (-Real.sqrt (a / M) * (ε * y))) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(Real.sqrt (a / M) * ε) * t)
      (-(Real.sqrt (a / M) * ε)) y := by
    simpa using (hasDerivAt_id' y).const_mul (-(Real.sqrt (a / M) * ε))
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(Real.sqrt (a / M) * ε) * t))
      (Real.exp (-(Real.sqrt (a / M) * ε) * y) * (-(Real.sqrt (a / M) * ε))) y :=
    hlin.exp
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(Real.sqrt (a / M) * ε) * t))
      (-(Real.exp (-(Real.sqrt (a / M) * ε) * y) * (-(Real.sqrt (a / M) * ε)))) y :=
    hexp.const_sub 1
  have hfn : (fun t : ℝ ↦ smallDaOuter a F b ε *
      (1 - Real.exp (-(Real.sqrt (a / M) * ε) * t))) = smallDaComp M a F b ε := by
    ext t
    rw [smallDaComp_def, show -Real.sqrt (a / M) * (ε * t) = -(Real.sqrt (a / M) * ε) * t by ring]
  rw [← hfn]
  refine (hsub.const_mul (smallDaOuter a F b ε)).congr_deriv ?_
  rw [show -(Real.sqrt (a / M) * ε) * y = -Real.sqrt (a / M) * (ε * y) by ring]
  ring

/-- First derivative of `smallDaComp` with respect to `y`. -/
theorem deriv_smallDaComp (M a F b ε y : ℝ) :
    deriv (smallDaComp M a F b ε) y =
      smallDaOuter a F b ε * (Real.sqrt (a / M) * ε) *
        Real.exp (-Real.sqrt (a / M) * (ε * y)) :=
  (hasDerivAt_smallDaComp M a F b ε y).deriv

private lemma hasDerivAt_deriv_smallDaComp {M a : ℝ} (ha : 0 < a) (hM : 0 < M)
    (F b ε y : ℝ) :
    HasDerivAt (deriv (smallDaComp M a F b ε))
      (-smallDaOuter a F b ε * (a / M) * ε ^ 2 *
        Real.exp (-Real.sqrt (a / M) * (ε * y))) y := by
  have hfn : deriv (smallDaComp M a F b ε) = fun t : ℝ ↦
      smallDaOuter a F b ε * (Real.sqrt (a / M) * ε) *
        Real.exp (-(Real.sqrt (a / M) * ε) * t) := by
    ext t
    rw [deriv_smallDaComp,
      show -Real.sqrt (a / M) * (ε * t) = -(Real.sqrt (a / M) * ε) * t by ring]
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ -(Real.sqrt (a / M) * ε) * t)
      (-(Real.sqrt (a / M) * ε)) y := by
    simpa using (hasDerivAt_id' y).const_mul (-(Real.sqrt (a / M) * ε))
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(Real.sqrt (a / M) * ε) * t))
      (Real.exp (-(Real.sqrt (a / M) * ε) * y) * (-(Real.sqrt (a / M) * ε))) y :=
    hlin.exp
  refine (hexp.const_mul (smallDaOuter a F b ε * (Real.sqrt (a / M) * ε))).congr_deriv ?_
  have hsq : Real.sqrt (a / M) ^ 2 = a / M := Real.sq_sqrt (div_pos ha hM).le
  rw [show -(Real.sqrt (a / M) * ε) * y = -Real.sqrt (a / M) * (ε * y) by ring]
  calc
    smallDaOuter a F b ε * (Real.sqrt (a / M) * ε) *
        (Real.exp (-Real.sqrt (a / M) * (ε * y)) * (-(Real.sqrt (a / M) * ε)))
      = -smallDaOuter a F b ε * Real.sqrt (a / M) ^ 2 * ε ^ 2 *
          Real.exp (-Real.sqrt (a / M) * (ε * y)) := by ring
    _ = -smallDaOuter a F b ε * (a / M) * ε ^ 2 *
          Real.exp (-Real.sqrt (a / M) * (ε * y)) := by rw [hsq]

/-- Second derivative of `smallDaComp` with respect to `y` when `0 < a` and `0 < M`. -/
theorem deriv_deriv_smallDaComp {M a : ℝ} (ha : 0 < a) (hM : 0 < M) (F b ε y : ℝ) :
    deriv (deriv (smallDaComp M a F b ε)) y =
      -smallDaOuter a F b ε * (a / M) * ε ^ 2 *
        Real.exp (-Real.sqrt (a / M) * (ε * y)) :=
  (hasDerivAt_deriv_smallDaComp ha hM F b ε y).deriv

/-- Exact identity for the rescaled singular perturbation porous ODE residual evaluated on the
composite solution `smallDaComp M a F b ε`. -/
theorem smallDaPorousOp_smallDaComp_eq {M a F b ε : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) (y : ℝ) :
    smallDaPorousOp M a F b ε (smallDaComp M a F b ε) y =
      (F * b / ε) * (smallDaOuter a F b ε) ^ 2 *
        (Real.exp (-Real.sqrt (a / M) * (ε * y)) *
          (2 - Real.exp (-Real.sqrt (a / M) * (ε * y)))) := by
  have hroot := smallDaOuter_eq_root (a := a) hF hb hε
  have hinv : 1 / ε ^ 2 = (F * b / ε) * (smallDaOuter a F b ε) ^ 2 + a * smallDaOuter a F b ε := by
    linarith
  rw [smallDaPorousOp_def, deriv_deriv_smallDaComp ha hM, smallDaComp_def, hinv]
  field_simp [hM.ne', hε.ne']
  ring

/-- Pointwise exponential-decay bound for the composite porous ODE residual on `0 ≤ y`:
`|smallDaPorousOp M a F b ε (smallDaComp M a F b ε) y| ≤
  (2 F b / ε) (u_p^{out}) ^ 2 exp (-sqrt (a / M) ε y)`. -/
theorem abs_smallDaPorousOp_smallDaComp_le {M a F b ε y : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) (hy : 0 ≤ y) :
    |smallDaPorousOp M a F b ε (smallDaComp M a F b ε) y| ≤
      (2 * F * b / ε) * (smallDaOuter a F b ε) ^ 2 *
        Real.exp (-Real.sqrt (a / M) * (ε * y)) := by
  rw [smallDaPorousOp_smallDaComp_eq hM ha hF hb hε y]
  have hu_pos : 0 < smallDaOuter a F b ε := smallDaOuter_pos hF hb hε
  set E : ℝ := Real.exp (-Real.sqrt (a / M) * (ε * y))
  have hE_pos : 0 < E := Real.exp_pos _
  have harg_nonpos : -Real.sqrt (a / M) * (ε * y) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (mul_nonneg hε.le hy)
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr harg_nonpos
  have h2E_nonneg : 0 ≤ 2 - E := by linarith
  have h2E_le : 2 - E ≤ 2 := by linarith
  have hnonneg :
      0 ≤ (F * b / ε) * (smallDaOuter a F b ε) ^ 2 * (E * (2 - E)) := by
    positivity
  rw [abs_of_nonneg hnonneg]
  calc
    (F * b / ε) * (smallDaOuter a F b ε) ^ 2 * (E * (2 - E))
      ≤ (F * b / ε) * (smallDaOuter a F b ε) ^ 2 * (E * 2) := by
        gcongr
    _ = (2 * F * b / ε) * (smallDaOuter a F b ε) ^ 2 * E := by ring

/-- Uniform `O(ε ^ (-5))` composite porous ODE residual bound on `0 ≤ y`:
`|smallDaPorousOp M a F b ε (smallDaComp M a F b ε) y| ≤ 2 F b / (a ^ 2 ε ^ 5)`. -/
theorem abs_smallDaPorousOp_smallDaComp_uniform_le {M a F b ε y : ℝ}
    (hM : 0 < M) (ha : 0 < a) (hF : 0 < F) (hb : 0 < b) (hε : 0 < ε) (hy : 0 ≤ y) :
    |smallDaPorousOp M a F b ε (smallDaComp M a F b ε) y| ≤
      2 * F * b / (a ^ 2 * ε ^ 5) := by
  have hpt := abs_smallDaPorousOp_smallDaComp_le hM ha hF hb hε hy
  have hgap := (smallDaOuter_asymptotic_bound ha hF hb hε).1
  have hu_pos : 0 < smallDaOuter a F b ε := smallDaOuter_pos hF hb hε
  have hu_le : smallDaOuter a F b ε ≤ 1 / (a * ε ^ 2) := by linarith
  have hu_sq_le : (smallDaOuter a F b ε) ^ 2 ≤ (1 / (a * ε ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith) hu_le
  have harg_nonpos : -Real.sqrt (a / M) * (ε * y) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (mul_nonneg hε.le hy)
  have hE_le : Real.exp (-Real.sqrt (a / M) * (ε * y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr harg_nonpos
  calc
    |smallDaPorousOp M a F b ε (smallDaComp M a F b ε) y|
      ≤ (2 * F * b / ε) * (smallDaOuter a F b ε) ^ 2 *
          Real.exp (-Real.sqrt (a / M) * (ε * y)) := hpt
    _ ≤ (2 * F * b / ε) * (smallDaOuter a F b ε) ^ 2 * 1 := by
        gcongr
    _ ≤ (2 * F * b / ε) * (1 / (a * ε ^ 2)) ^ 2 * 1 := by
        gcongr
    _ = 2 * F * b / (a ^ 2 * ε ^ 5) := by ring

/-! ### Fluid-Layer Matched Solution and Constants -/

/-- Matched asymptotic velocity profile in the variable-viscosity fluid layer (`λ ≤ y ≤ 1`):
`-Q y / f - (ln(f (y - λ) + 1) / f) (Q λ - T₁ - Q / f) + T₂`. -/
@[expose]
noncomputable def smallDaFluid (Q f lam T₁ T₂ y : ℝ) : ℝ :=
  -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - T₁ - Q / f) + T₂

/-- Definitional unfolding lemma for `smallDaFluid`. -/
theorem smallDaFluid_def (Q f lam T₁ T₂ y : ℝ) :
    smallDaFluid Q f lam T₁ T₂ y =
      -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - T₁ - Q / f) + T₂ :=
  rfl

/-- Evaluation lemma for `smallDaFluid`. -/
@[simp, grind =]
theorem smallDaFluid_apply (Q f lam T₁ T₂ y : ℝ) :
    smallDaFluid Q f lam T₁ T₂ y =
      -Q * y / f - (Real.log (f * (y - lam) + 1) / f) * (Q * lam - T₁ - Q / f) + T₂ :=
  rfl

private lemma hasDerivAt_smallDaFluid {Q f lam T₁ T₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < f * (y - lam) + 1) :
    HasDerivAt (smallDaFluid Q f lam T₁ T₂)
      (-Q / f - (Q * lam - T₁ - Q / f) / (f * (y - lam) + 1)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Q * t / f) (-Q * 1 / f) y :=
    ((hasDerivAt_id' y).const_mul (-Q)).div_const f
  have hlin : HasDerivAt (fun t : ℝ ↦ f * (t - lam) + 1) (f * 1) y :=
    ((hasDerivAt_id' y).sub_const lam).const_mul f |>.add_const 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (f * (t - lam) + 1) / f)
      ((f * 1 / (f * (y - lam) + 1)) / f) y :=
    (hlin.log hy.ne').div_const f
  have hmul := hlog.mul_const (Q * lam - T₁ - Q / f)
  refine ((h1.sub hmul).add_const T₂).congr_deriv ?_
  field_simp [hf, hy.ne']

/-- First derivative of `smallDaFluid` on the positive-viscosity locus `0 < f (y - λ) + 1`. -/
theorem deriv_smallDaFluid {Q f lam T₁ T₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < f * (y - lam) + 1) :
    deriv (smallDaFluid Q f lam T₁ T₂) y =
      -Q / f - (Q * lam - T₁ - Q / f) / (f * (y - lam) + 1) :=
  (hasDerivAt_smallDaFluid hf hy).deriv

/-- Exact ODE verification for `smallDaFluid`:
`d/dy ((1 + f (y - λ)) du_f/dy) + Q = 0` when `f ≠ 0` and `0 < f (y - λ) + 1`. -/
theorem smallDaFluid_ode {Q f lam T₁ T₂ y : ℝ}
    (hf : f ≠ 0) (hy : 0 < f * (y - lam) + 1) :
    deriv (fun t ↦ (1 + f * (t - lam)) * deriv (smallDaFluid Q f lam T₁ T₂) t) y + Q = 0 := by
  have hopen : IsOpen {t : ℝ | 0 < f * (t - lam) + 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hev : (fun t ↦ (1 + f * (t - lam)) * deriv (smallDaFluid Q f lam T₁ T₂) t) =ᶠ[nhds y]
      (fun t ↦ -(Q / f) * (1 + f * (t - lam)) - (Q * lam - T₁ - Q / f)) := by
    filter_upwards [hopen.mem_nhds hy] with t ht
    rw [deriv_smallDaFluid hf ht]
    have h1 : 1 + f * (t - lam) = f * (t - lam) + 1 := by ring
    have hne : f * (t - lam) + 1 ≠ 0 := ht.ne'
    rw [h1]
    field_simp [hf, hne]
  have hlin : HasDerivAt
      (fun t : ℝ ↦ -(Q / f) * (1 + f * (t - lam)) - (Q * lam - T₁ - Q / f))
      (-(Q / f) * (f * 1)) y :=
    (((((hasDerivAt_id' y).sub_const lam).const_mul f).const_add 1).const_mul (-(Q / f))).sub_const
      (Q * lam - T₁ - Q / f)
  rw [(hlin.congr_of_eventuallyEq hev).deriv]
  field_simp [hf]
  ring

/-- Repaired fluid-layer integration constant `T₁` placing `ε λ` inside the exponential
`exp (-sqrt (a / M) * (ε * λ))`. -/
@[expose]
noncomputable def smallDaT1 (M a F b ε Q f lam U : ℝ) : ℝ :=
  (Real.exp (-Real.sqrt (a / M) * (ε * lam)) * f ^ 2 * smallDaOuter a F b ε +
    Q * (f * lam - 1) * Real.log (-f * lam + f + 1) -
    f * ((-U + smallDaOuter a F b ε) * f + Q * (lam - 1))) /
    (Real.log (-f * lam + f + 1) * f)

/-- Definitional unfolding lemma for `smallDaT1`. -/
theorem smallDaT1_def (M a F b ε Q f lam U : ℝ) :
    smallDaT1 M a F b ε Q f lam U =
      (Real.exp (-Real.sqrt (a / M) * (ε * lam)) * f ^ 2 * smallDaOuter a F b ε +
        Q * (f * lam - 1) * Real.log (-f * lam + f + 1) -
        f * ((-U + smallDaOuter a F b ε) * f + Q * (lam - 1))) /
        (Real.log (-f * lam + f + 1) * f) :=
  rfl

/-- Repaired fluid-layer integration constant `T₂` placing `ε λ` inside the exponential
`exp (-sqrt (a / M) * (ε * λ))`. -/
@[expose]
noncomputable def smallDaT2 (M a F b ε Q f lam : ℝ) : ℝ :=
  -(smallDaOuter a F b ε * Real.exp (-Real.sqrt (a / M) * (ε * lam)) * f -
    Q * lam - smallDaOuter a F b ε * f) / f

/-- Definitional unfolding lemma for `smallDaT2`. -/
theorem smallDaT2_def (M a F b ε Q f lam : ℝ) :
    smallDaT2 M a F b ε Q f lam =
      -(smallDaOuter a F b ε * Real.exp (-Real.sqrt (a / M) * (ε * lam)) * f -
        Q * lam - smallDaOuter a F b ε * f) / f :=
  rfl

/-- Literal printed fluid-layer constant `T₁` with `ε λ` outside the exponential braces
`exp (-sqrt (a / M)) * ε * λ`. -/
@[expose]
noncomputable def smallDaT1Printed (M a F b ε Q f lam U : ℝ) : ℝ :=
  (Real.exp (-Real.sqrt (a / M)) * ε * lam * f ^ 2 * smallDaOuter a F b ε +
    Q * (f * lam - 1) * Real.log (-f * lam + f + 1) -
    f * ((-U + smallDaOuter a F b ε) * f + Q * (lam - 1))) /
    (Real.log (-f * lam + f + 1) * f)

/-- Definitional unfolding lemma for `smallDaT1Printed`. -/
theorem smallDaT1Printed_def (M a F b ε Q f lam U : ℝ) :
    smallDaT1Printed M a F b ε Q f lam U =
      (Real.exp (-Real.sqrt (a / M)) * ε * lam * f ^ 2 * smallDaOuter a F b ε +
        Q * (f * lam - 1) * Real.log (-f * lam + f + 1) -
        f * ((-U + smallDaOuter a F b ε) * f + Q * (lam - 1))) /
        (Real.log (-f * lam + f + 1) * f) :=
  rfl

/-- Literal printed fluid-layer constant `T₂` with `ε λ` outside the exponential braces
`exp (-sqrt (a / M)) * ε * λ`. -/
@[expose]
noncomputable def smallDaT2Printed (M a F b ε Q f lam : ℝ) : ℝ :=
  -(smallDaOuter a F b ε * Real.exp (-Real.sqrt (a / M)) * ε * lam * f -
    Q * lam - smallDaOuter a F b ε * f) / f

/-- Definitional unfolding lemma for `smallDaT2Printed`. -/
theorem smallDaT2Printed_def (M a F b ε Q f lam : ℝ) :
    smallDaT2Printed M a F b ε Q f lam =
      -(smallDaOuter a F b ε * Real.exp (-Real.sqrt (a / M)) * ε * lam * f -
        Q * lam - smallDaOuter a F b ε * f) / f :=
  rfl

/-- Exact interface velocity continuity `u_f(λ) = u^{comp}(λ)` for the repaired constants
`smallDaT1` and `smallDaT2` whenever `f ≠ 0`. -/
theorem smallDaFluid_interface_eq {M a F b ε Q f lam U : ℝ} (hf : f ≠ 0) :
    smallDaFluid Q f lam (smallDaT1 M a F b ε Q f lam U) (smallDaT2 M a F b ε Q f lam) lam =
      smallDaComp M a F b ε lam := by
  rw [smallDaFluid_def, smallDaT2_def, smallDaComp_def]
  have harg : f * (lam - lam) + 1 = 1 := by ring
  rw [harg, Real.log_one]
  field_simp [hf]
  ring

/-- Exact upper-plate velocity boundary condition `u_f(1) = U` for the repaired constants
`smallDaT1` and `smallDaT2` whenever `f ≠ 0` and `ln(-f λ + f + 1) ≠ 0`. -/
theorem smallDaFluid_upper_eq {M a F b ε Q f lam U : ℝ}
    (hf : f ≠ 0) (hlog : Real.log (-f * lam + f + 1) ≠ 0) :
    smallDaFluid Q f lam (smallDaT1 M a F b ε Q f lam U) (smallDaT2 M a F b ε Q f lam) 1 = U := by
  rw [smallDaFluid_def, smallDaT1_def, smallDaT2_def]
  have harg : f * (1 - lam) + 1 = -f * lam + f + 1 := by ring
  rw [harg]
  set L : ℝ := Real.log (-f * lam + f + 1)
  have hL : L ≠ 0 := hlog
  field_simp [hf, hL]
  ring

/-- Uniqueness of the pair `(T₁, T₂)` matching `u_f(λ) = u^{comp}(λ)` and `u_f(1) = U`. -/
theorem existsUnique_smallDa_fluid_constants {M a F b ε Q f lam U : ℝ}
    (hf : f ≠ 0) (hlog : Real.log (-f * lam + f + 1) ≠ 0) :
    ∃! c : ℝ × ℝ,
      smallDaFluid Q f lam c.1 c.2 lam = smallDaComp M a F b ε lam ∧
      smallDaFluid Q f lam c.1 c.2 1 = U := by
  refine ⟨(smallDaT1 M a F b ε Q f lam U, smallDaT2 M a F b ε Q f lam),
    ⟨smallDaFluid_interface_eq hf, smallDaFluid_upper_eq hf hlog⟩, ?_⟩
  rintro ⟨T₁, T₂⟩ ⟨hlam, h1⟩
  dsimp only at hlam h1
  have hT₂ : T₂ = smallDaT2 M a F b ε Q f lam := by
    rw [smallDaFluid_def, smallDaComp_def] at hlam
    have harg : f * (lam - lam) + 1 = 1 := by ring
    rw [harg, Real.log_one, zero_div, zero_mul, sub_zero] at hlam
    have hsub : T₂ = smallDaOuter a F b ε * (1 - Real.exp (-Real.sqrt (a / M) * (ε * lam))) +
        Q * lam / f := by
      have hneg : -Q * lam / f = -(Q * lam / f) := by ring
      linarith
    rw [hsub, smallDaT2_def]
    field_simp [hf]
    ring
  subst hT₂
  have hT₁ : T₁ = smallDaT1 M a F b ε Q f lam U := by
    rw [smallDaFluid_def] at h1
    have harg : f * (1 - lam) + 1 = -f * lam + f + 1 := by ring
    rw [harg] at h1
    set L : ℝ := Real.log (-f * lam + f + 1)
    set E : ℝ := Real.exp (-Real.sqrt (a / M) * (ε * lam))
    have hL : L ≠ 0 := hlog
    calc
      T₁ = T₁ - (f / L) * (-Q * 1 / f - (L / f) * (Q * lam - T₁ - Q / f) +
          smallDaT2 M a F b ε Q f lam - U) := by
        rw [h1, sub_self, mul_zero, sub_zero]
      _ = smallDaT1 M a F b ε Q f lam U := by
        rw [smallDaT1_def, smallDaT2_def]
        change T₁ - (f / L) * (-Q * 1 / f - (L / f) * (Q * lam - T₁ - Q / f) +
          (-(smallDaOuter a F b ε * E * f - Q * lam - smallDaOuter a F b ε * f) / f) - U) =
          (E * f ^ 2 * smallDaOuter a F b ε + Q * (f * lam - 1) * L -
            f * ((-U + smallDaOuter a F b ε) * f + Q * (lam - 1))) / (L * f)
        field_simp [hf, hL]
        ring
  rw [hT₁]

/-- Concrete counterexample on genuine parameter values from the small-Darcy regime
(`M = 1, a = 1, F = 1, b = 1, ε = 10, λ = 1 / 2, Q = 1, f = 1, U = 1`, corresponding to
`Da = 0.01, K = 1, φ = 0`): evaluating `smallDaFluid` with the literal printed constants
`smallDaT1Printed` and `smallDaT2Printed` yields a strictly negative interface velocity
`u_out (1 - 5 exp (-1)) < 0`, contradicting interface velocity continuity
`u_f(λ) = u^{comp}(λ) = u_out (1 - exp (-5)) > 0`. -/
theorem erratum_smallDa_constants_counterexample :
    let M : ℝ := 1
    let a : ℝ := 1
    let F : ℝ := 1
    let b : ℝ := 1
    let ε : ℝ := 10
    let lam : ℝ := 1 / 2
    let Q : ℝ := 1
    let f : ℝ := 1
    let U : ℝ := 1
    let T₁Printed := smallDaT1Printed M a F b ε Q f lam U
    let T₂Printed := smallDaT2Printed M a F b ε Q f lam
    smallDaFluid Q f lam T₁Printed T₂Printed lam ≠ smallDaComp M a F b ε lam := by
  dsimp only
  set uOut := smallDaOuter 1 1 1 10
  have huOut : 0 < uOut := smallDaOuter_pos one_pos one_pos (by norm_num)
  have hsqrt : Real.sqrt ((1 : ℝ) / 1) = 1 := by norm_num
  have hfluid :
      smallDaFluid 1 1 (1 / 2)
        (smallDaT1Printed 1 1 1 1 10 1 1 (1 / 2) 1)
        (smallDaT2Printed 1 1 1 1 10 1 1 (1 / 2)) (1 / 2) =
        uOut * (1 - 5 * Real.exp (-1)) := by
    rw [smallDaFluid_def, smallDaT2Printed_def]
    have harg : (1 : ℝ) * (1 / 2 - 1 / 2) + 1 = 1 := by norm_num
    rw [harg, Real.log_one, hsqrt]
    change -(1 : ℝ) * (1 / 2) / 1 - (0 / 1) * _ +
      (-(uOut * Real.exp (-1) * 10 * (1 / 2) * 1 - 1 * (1 / 2) - uOut * 1) / 1) =
      uOut * (1 - 5 * Real.exp (-1))
    ring
  have hcomp : smallDaComp 1 1 1 1 10 (1 / 2) = uOut * (1 - Real.exp (-5)) := by
    rw [smallDaComp_def, hsqrt]
    change uOut * (1 - Real.exp (-1 * (10 * (1 / 2)))) = uOut * (1 - Real.exp (-5))
    ring_nf
  have hexp1_lt : Real.exp 1 < 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp_neg1_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp1_lt
  have hneg_factor : 1 - 5 * Real.exp (-1) < 0 := by linarith
  have hfluid_neg :
      smallDaFluid 1 1 (1 / 2)
        (smallDaT1Printed 1 1 1 1 10 1 1 (1 / 2) 1)
        (smallDaT2Printed 1 1 1 1 10 1 1 (1 / 2)) (1 / 2) < 0 := by
    rw [hfluid]
    exact mul_neg_of_pos_of_neg huOut hneg_factor
  have hexp_neg5_lt : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos_factor : 0 < 1 - Real.exp (-5) := by linarith
  have hcomp_pos : 0 < smallDaComp 1 1 1 1 10 (1 / 2) := by
    rw [hcomp]
    exact mul_pos huOut hpos_factor
  linarith

/-- Non-vacuity witness on the small-Darcy benchmark parameter set
(`M = 1, a = 1, F = 1, b = 1, ε = 10, λ = 1 / 2, Q = 1, f = 1, U = 1`, corresponding to
`Da = 0.01, K = 1, φ = 0`): with the repaired constants `T₁, T₂`, the matched composite and
fluid velocity fields satisfy lower-wall no-slip, interface velocity continuity, upper-plate
velocity, the exact variable-viscosity fluid ODE on `[1 / 2, 1]`, and the exponential
boundary-layer porous ODE residual bound on `[0, 1 / 2]`. -/
theorem fig2a_smallDa_nonvacuity_witness :
    let M : ℝ := 1
    let a : ℝ := 1
    let F : ℝ := 1
    let b : ℝ := 1
    let ε : ℝ := 10
    let lam : ℝ := 1 / 2
    let Q : ℝ := 1
    let f : ℝ := 1
    let U : ℝ := 1
    let T₁ := smallDaT1 M a F b ε Q f lam U
    let T₂ := smallDaT2 M a F b ε Q f lam
    0 < smallDaOuter a F b ε ∧
    smallDaComp M a F b ε 0 = 0 ∧
    smallDaFluid Q f lam T₁ T₂ lam = smallDaComp M a F b ε lam ∧
    smallDaFluid Q f lam T₁ T₂ 1 = U ∧
    (∀ y ∈ Set.Icc lam 1,
      deriv (fun t ↦ (1 + f * (t - lam)) * deriv (smallDaFluid Q f lam T₁ T₂) t) y + Q = 0) ∧
    (∀ y ∈ Set.Icc 0 lam,
      |smallDaPorousOp M a F b ε (smallDaComp M a F b ε) y| ≤
        (2 * F * b / ε) * (smallDaOuter a F b ε) ^ 2 *
          Real.exp (-Real.sqrt (a / M) * (ε * y))) := by
  dsimp only
  have hlog : Real.log (-(1 : ℝ) * (1 / 2) + 1 + 1) ≠ 0 := by
    have harg : -(1 : ℝ) * (1 / 2) + 1 + 1 = 3 / 2 := by norm_num
    rw [harg]
    exact (Real.log_pos (by norm_num)).ne'
  refine ⟨smallDaOuter_pos one_pos one_pos (by norm_num),
    smallDaComp_zero 1 1 1 1 10,
    smallDaFluid_interface_eq one_ne_zero,
    smallDaFluid_upper_eq one_ne_zero hlog, ?_, ?_⟩
  · intro y hy
    have hvisc : 0 < (1 : ℝ) * (y - 1 / 2) + 1 := by linarith [hy.1]
    exact smallDaFluid_ode one_ne_zero hvisc
  · intro y hy
    exact abs_smallDaPorousOp_smallDaComp_le
      one_pos one_pos one_pos one_pos (by norm_num) hy.1

attribute [nolint defsWithUnderscore]
  smallDaPorousOp smallDaOuter smallDaInner smallDaComp smallDaFluid smallDaT1 smallDaT2
  smallDaT1Printed smallDaT2Printed

end Papers.arxiv_2510_08745

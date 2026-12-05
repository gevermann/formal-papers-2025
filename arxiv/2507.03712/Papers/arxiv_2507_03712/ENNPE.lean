module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03712.Defs
public import Papers.arxiv_2507_03712.OpenCalculus
public import Papers.arxiv_2507_03712.Calculus

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Electro-Neutral Nernst-Planck Equations (ENNPE) and Staggered-Grid Discretization

Formalization of Section 6.3 (`\label{sec:ENNPE}`, Example `\label{ex:hc_model_example}`) and
Appendix B of `paper_BIT.tex` under standard Lean axioms:
- Exact analytical solution `(c, a, w)`, positivity `c(x, t) > 0` for `t ≥ 0`
  (`ennpeAnalyticConc_pos`),
  homogeneous Robin no-flux boundary conditions for both cation and anion,
  and PDE verification (`\label{eq:hc_model_equation}`, `ennpeAnalytic_satisfies_pde`,
  `ennpeAnalytic_satisfies_pde_of_pos`).
- Sign discrepancy in the printed analytic initial condition `\label{eq:analytic_IC}`
  (`paper_BIT.tex:1497`) versus the repaired formula matching `w(x, 0)` and
  `\label{eq:semi_discrete_IC}`, with explicit discrepancy and universal negation theorems.
- Staggered-grid finite-volume/difference semi-discretization, printed anion RHS comparison
  (`ennpeDiscreteFPrinted`), conservation
  failure witness, and universal negation (`not_forall_ennpeDiscreteFPrinted_anion_conservation`),
  discrete initial profile `C_j(0) = A_j(0) = 2 + \cos(\pi x_j)`, consistent index-2 initial
  electric potential gradient `W_l(0)`, trajectory conservation of
  total cation and anion mass, cell-0 electroneutrality propagation (`Appendix B`), index-2
  invertibility of `g_y f_z`, open-domain `C^1` regularity of `index2ZDot`, and Section 6.3.1
  terminal QoI weights (`ennpeZetaDiffAll`, `ennpeZetaAlgAll`, `ennpeZetaMinus`, `ennpeZetaPlus`,
  `qoiTerminalError_ennpeZeta_split`) plus four-way inner-product splitting (`paper_BIT.tex:1532`).

## Source Notes

- In `\label{eq:analytic_IC}` (`paper_BIT.tex:1497`), the printed formula for `w(x, 0)` omits the
  leading minus sign required by `0 = \partial_t(c - a) = \partial_x(D_c c_x - D_a a_x +
  (D_c c + D_a a) w)` and the no-flux boundary conditions; see `ennpeAnalyticICRepaired`,
  `exists_ennpeAnalyticICPrinted_discrepancy`, and `not_forall_ennpeAnalyticICPrinted`.
- In `\label{eq:hc_index_2_equation}` (`paper_BIT.tex:1426`, `1453`), the printed anion equation
  has `- D_c B_A` and `C_{N_s}` in the last entry of `B_A` instead of `- D_a B_A` and `A_{N_s}`
  (as confirmed by Appendix B `paper_BIT.tex:1872` and discrete mass conservation); see
  `ennpeDiscreteFPrinted`, `exists_ennpeDiscreteFPrinted_anion_conservation_failure`, and
  `not_forall_ennpeDiscreteFPrinted_anion_conservation`.
-/

@[expose] public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Topology

/-! ### 1. Analytical ENNPE Solution, Boundary Conditions, and PDE Verification -/

section AnalyticENNPE

/-- Effective ambipolar diffusivity `D_eff = 2 D_c D_a / (D_c + D_a)` of the ENNPE system. -/
noncomputable def ennpeDEff (Dc Da : ℝ) : ℝ := 2 * Dc * Da / (Dc + Da)

/-- Definitional formula for `ennpeDEff`. -/
theorem ennpeDEff_def (Dc Da : ℝ) : ennpeDEff Dc Da = 2 * Dc * Da / (Dc + Da) := rfl

/-- Exact analytical ion concentration `c(x, t) = a(x, t) = 2 + exp(-π^2 D_eff t) cos(π x)`. -/
noncomputable def ennpeAnalyticConc (Dc Da x t : ℝ) : ℝ :=
  2 + Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t) * Real.cos (Real.pi * x)

/-- Definitional formula for `ennpeAnalyticConc`. -/
theorem ennpeAnalyticConc_def (Dc Da x t : ℝ) :
    ennpeAnalyticConc Dc Da x t =
      2 + Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t) * Real.cos (Real.pi * x) := rfl

/-- Exact analytical electric potential gradient `w(x, t) = ∂Ψ/∂x` of the ENNPE system. -/
noncomputable def ennpeAnalyticPotGrad (Dc Da x t : ℝ) : ℝ :=
  ((Da - Dc) / (Da + Dc)) *
    (-Real.pi * Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t) * Real.sin (Real.pi * x)) /
    ennpeAnalyticConc Dc Da x t

/-- Definitional formula for `ennpeAnalyticPotGrad`. -/
theorem ennpeAnalyticPotGrad_def (Dc Da x t : ℝ) :
    ennpeAnalyticPotGrad Dc Da x t =
      ((Da - Dc) / (Da + Dc)) *
        (-Real.pi * Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t) * Real.sin (Real.pi * x)) /
        ennpeAnalyticConc Dc Da x t := rfl

private theorem hasDerivAt_ennpeAnalyticConc_x (Dc Da x t : ℝ) :
    HasDerivAt (fun u ↦ ennpeAnalyticConc Dc Da u t)
      (-Real.pi * Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t) * Real.sin (Real.pi * x)) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (Real.pi * u))
      (-Real.sin (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
  have hmul := (hcos.const_mul (Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t))).const_add (2 : ℝ)
  change HasDerivAt (fun u ↦ 2 + Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t) *
    Real.cos (Real.pi * u)) _ x
  convert hmul using 1; ring

private theorem hasDerivAt_const_mul_sin_pi (c x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ c * Real.sin (Real.pi * ξ))
      (c * (Real.cos (Real.pi * x) * Real.pi)) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ Real.pi * ξ) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  simpa [Function.comp_def] using ((Real.hasDerivAt_sin (Real.pi * x)).comp x hlin).const_mul c

/-- Homogeneous Robin (no-flux) boundary condition `∂_x c + c w = 0` at `x = 0`. -/
theorem ennpeAnalyticConc_robin_zero (Dc Da t : ℝ) :
    deriv (fun x ↦ ennpeAnalyticConc Dc Da x t) 0 +
      ennpeAnalyticConc Dc Da 0 t * ennpeAnalyticPotGrad Dc Da 0 t = 0 := by
  rw [(hasDerivAt_ennpeAnalyticConc_x Dc Da 0 t).deriv, ennpeAnalyticPotGrad_def]; simp

/-- Homogeneous Robin (no-flux) boundary condition `∂_x c + c w = 0` at `x = 1`. -/
theorem ennpeAnalyticConc_robin_one (Dc Da t : ℝ) :
    deriv (fun x ↦ ennpeAnalyticConc Dc Da x t) 1 +
      ennpeAnalyticConc Dc Da 1 t * ennpeAnalyticPotGrad Dc Da 1 t = 0 := by
  rw [(hasDerivAt_ennpeAnalyticConc_x Dc Da 1 t).deriv, ennpeAnalyticPotGrad_def]; simp

/-- Homogeneous Robin (no-flux) boundary condition `∂_x a - a w = 0` at `x = 0`. -/
theorem ennpeAnalyticAnion_robin_zero (Dc Da t : ℝ) :
    deriv (fun x ↦ ennpeAnalyticConc Dc Da x t) 0 -
      ennpeAnalyticConc Dc Da 0 t * ennpeAnalyticPotGrad Dc Da 0 t = 0 := by
  rw [(hasDerivAt_ennpeAnalyticConc_x Dc Da 0 t).deriv, ennpeAnalyticPotGrad_def]; simp

/-- Homogeneous Robin (no-flux) boundary condition `∂_x a - a w = 0` at `x = 1`. -/
theorem ennpeAnalyticAnion_robin_one (Dc Da t : ℝ) :
    deriv (fun x ↦ ennpeAnalyticConc Dc Da x t) 1 -
      ennpeAnalyticConc Dc Da 1 t * ennpeAnalyticPotGrad Dc Da 1 t = 0 := by
  rw [(hasDerivAt_ennpeAnalyticConc_x Dc Da 1 t).deriv, ennpeAnalyticPotGrad_def]; simp

/-- Exact initial profile `c(x, 0) = 2 + cos(π x)` at `t = 0`. -/
theorem ennpeAnalyticConc_initial (Dc Da x : ℝ) :
    ennpeAnalyticConc Dc Da x 0 = 2 + Real.cos (Real.pi * x) := by
  simp [ennpeAnalyticConc_def]

/-- Exact verification that `(c, c, w)` satisfies both cation and anion ENNPE transport PDEs
whenever `D_c + D_a ≠ 0` and `c(x, t) ≠ 0`. -/
theorem ennpeAnalytic_satisfies_pde (Dc Da x t : ℝ) (hD : Dc + Da ≠ 0)
    (hc : ennpeAnalyticConc Dc Da x t ≠ 0) :
    deriv (fun s ↦ ennpeAnalyticConc Dc Da x s) t =
      Dc * (deriv (fun ξ ↦ deriv (fun u ↦ ennpeAnalyticConc Dc Da u t) ξ) x +
        deriv (fun ξ ↦ ennpeAnalyticConc Dc Da ξ t * ennpeAnalyticPotGrad Dc Da ξ t) x) ∧
    deriv (fun s ↦ ennpeAnalyticConc Dc Da x s) t =
      Da * (deriv (fun ξ ↦ deriv (fun u ↦ ennpeAnalyticConc Dc Da u t) ξ) x -
        deriv (fun ξ ↦ ennpeAnalyticConc Dc Da ξ t * ennpeAnalyticPotGrad Dc Da ξ t) x) := by
  let E : ℝ := Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t)
  have hdt : deriv (fun s ↦ ennpeAnalyticConc Dc Da x s) t =
      -Real.pi ^ 2 * ennpeDEff Dc Da * E * Real.cos (Real.pi * x) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-Real.pi ^ 2 * ennpeDEff Dc Da) * s)
        (-Real.pi ^ 2 * ennpeDEff Dc Da * 1) t :=
      (hasDerivAt_id t).const_mul (-Real.pi ^ 2 * ennpeDEff Dc Da)
    have hexp := (Real.hasDerivAt_exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t)).comp t hlin
    have hmul : HasDerivAt
        (fun s : ℝ ↦ 2 + Real.exp ((-Real.pi ^ 2 * ennpeDEff Dc Da) * s) * Real.cos (Real.pi * x))
        (Real.exp (-Real.pi ^ 2 * ennpeDEff Dc Da * t) * (-Real.pi ^ 2 * ennpeDEff Dc Da) *
          Real.cos (Real.pi * x)) t := by
      simpa [Function.comp_def] using (hexp.mul_const (Real.cos (Real.pi * x))).const_add (2 : ℝ)
    have heq_s : (fun s ↦ ennpeAnalyticConc Dc Da x s) =
        fun s : ℝ ↦ 2 + Real.exp ((-Real.pi ^ 2 * ennpeDEff Dc Da) * s) * Real.cos (Real.pi * x) :=
      funext fun s ↦ by simp [ennpeAnalyticConc_def, mul_assoc]
    rw [heq_s, hmul.deriv]; dsimp only [E]; ring
  have hdxx : deriv (fun ξ ↦ deriv (fun u ↦ ennpeAnalyticConc Dc Da u t) ξ) x =
      -Real.pi ^ 2 * E * Real.cos (Real.pi * x) := by
    have h1 : (fun ξ ↦ deriv (fun u ↦ ennpeAnalyticConc Dc Da u t) ξ) =
        fun ξ ↦ (-Real.pi * E) * Real.sin (Real.pi * ξ) :=
      funext fun ξ ↦ (hasDerivAt_ennpeAnalyticConc_x Dc Da ξ t).deriv
    rw [h1, (hasDerivAt_const_mul_sin_pi (-Real.pi * E) x).deriv]; ring
  have hflux : deriv (fun ξ ↦ ennpeAnalyticConc Dc Da ξ t * ennpeAnalyticPotGrad Dc Da ξ t) x =
      ((Da - Dc) / (Da + Dc)) * (-Real.pi ^ 2 * E * Real.cos (Real.pi * x)) := by
    have hcont : Continuous fun ξ : ℝ ↦ ennpeAnalyticConc Dc Da ξ t := by
      unfold ennpeAnalyticConc; fun_prop
    have hev : (fun ξ ↦ ennpeAnalyticConc Dc Da ξ t * ennpeAnalyticPotGrad Dc Da ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ (((Da - Dc) / (Da + Dc)) * (-Real.pi * E)) * Real.sin (Real.pi * ξ) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hc)] with ξ hξ
      rw [ennpeAnalyticPotGrad_def, mul_div_cancel₀ _ hξ]; dsimp only [E]; ring
    rw [hev.deriv_eq,
      (hasDerivAt_const_mul_sin_pi (((Da - Dc) / (Da + Dc)) * (-Real.pi * E)) x).deriv]; ring
  have hDaDc : Da + Dc ≠ 0 := by rwa [add_comm]
  rw [hdt, hdxx, hflux, ennpeDEff_def]
  exact ⟨by field_simp [hD, hDaDc]; ring, by field_simp [hD, hDaDc]; ring⟩

/-- Positivity `c(x, t) > 0` of the exact analytical ENNPE concentration whenever `0 < D_c`,
`0 < D_a`, and `0 ≤ t`. -/
theorem ennpeAnalyticConc_pos (Dc Da x t : ℝ) (hDc : 0 < Dc) (hDa : 0 < Da) (ht : 0 ≤ t) :
    0 < ennpeAnalyticConc Dc Da x t := by
  rw [ennpeAnalyticConc_def, ennpeDEff_def]
  have harg : -Real.pi ^ 2 * (2 * Dc * Da / (Dc + Da)) * t ≤ 0 := by
    have h1 : 0 ≤ Real.pi ^ 2 * (2 * Dc * Da / (Dc + Da)) * t := by positivity
    linarith
  have hexp_pos : 0 < Real.exp (-Real.pi ^ 2 * (2 * Dc * Da / (Dc + Da)) * t) :=
    Real.exp_pos _
  have hmul : -Real.exp (-Real.pi ^ 2 * (2 * Dc * Da / (Dc + Da)) * t) ≤
      Real.exp (-Real.pi ^ 2 * (2 * Dc * Da / (Dc + Da)) * t) * Real.cos (Real.pi * x) := by
    simpa [mul_neg_one] using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) hexp_pos.le
  linarith [Real.exp_le_one_iff.mpr harg]

/-- Unconditional PDE verification for `(c, c, w)` whenever `0 < D_c`, `0 < D_a`, and `0 ≤ t`,
discharging the non-vanishing concentration assumption via `ennpeAnalyticConc_pos`. -/
theorem ennpeAnalytic_satisfies_pde_of_pos (Dc Da x t : ℝ) (hDc : 0 < Dc) (hDa : 0 < Da)
    (ht : 0 ≤ t) :
    deriv (fun s ↦ ennpeAnalyticConc Dc Da x s) t =
      Dc * (deriv (fun ξ ↦ deriv (fun u ↦ ennpeAnalyticConc Dc Da u t) ξ) x +
        deriv (fun ξ ↦ ennpeAnalyticConc Dc Da ξ t * ennpeAnalyticPotGrad Dc Da ξ t) x) ∧
    deriv (fun s ↦ ennpeAnalyticConc Dc Da x s) t =
      Da * (deriv (fun ξ ↦ deriv (fun u ↦ ennpeAnalyticConc Dc Da u t) ξ) x -
        deriv (fun ξ ↦ ennpeAnalyticConc Dc Da ξ t * ennpeAnalyticPotGrad Dc Da ξ t) x) :=
  ennpeAnalytic_satisfies_pde Dc Da x t (add_pos hDc hDa).ne'
    (ennpeAnalyticConc_pos Dc Da x t hDc hDa ht).ne'

end AnalyticENNPE

/-! ### 2. Sign Discrepancy in the Analytic Initial Condition -/

section AnalyticICDiscrepancy

/-- Repaired analytic initial condition `-(D_c ∂_x c - D_a ∂_x a) / (D_c c + D_a a)` for the
electric potential gradient `w(x, 0)`. -/
noncomputable def ennpeAnalyticICRepaired (Dc Da : ℝ) (c a : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Dc * deriv c x - Da * deriv a x) / (Dc * c x + Da * a x)

/-- Definitional formula for `ennpeAnalyticICRepaired`. -/
theorem ennpeAnalyticICRepaired_def (Dc Da : ℝ) (c a : ℝ → ℝ) (x : ℝ) :
    ennpeAnalyticICRepaired Dc Da c a x =
      -(Dc * deriv c x - Da * deriv a x) / (Dc * c x + Da * a x) := rfl

/-- Printed analytic initial condition `(D_c ∂_x c - D_a ∂_x a) / (D_c c + D_a a)` from
`\label{eq:analytic_IC}` (`paper_BIT.tex:1497`), which omits the leading minus sign. -/
noncomputable def ennpeAnalyticICPrinted (Dc Da : ℝ) (c a : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Dc * deriv c x - Da * deriv a x) / (Dc * c x + Da * a x)

/-- Definitional formula for `ennpeAnalyticICPrinted`. -/
theorem ennpeAnalyticICPrinted_def (Dc Da : ℝ) (c a : ℝ → ℝ) (x : ℝ) :
    ennpeAnalyticICPrinted Dc Da c a x =
      (Dc * deriv c x - Da * deriv a x) / (Dc * c x + Da * a x) := rfl

/-- At `t = 0`, `ennpeAnalyticPotGrad Dc Da x 0` agrees with `ennpeAnalyticICRepaired`. -/
theorem ennpeAnalyticPotGrad_zero_eq_repaired (Dc Da x : ℝ) (hD : Dc + Da ≠ 0)
    (hc : 2 + Real.cos (Real.pi * x) ≠ 0) :
    ennpeAnalyticPotGrad Dc Da x 0 =
      ennpeAnalyticICRepaired Dc Da
        (fun u ↦ ennpeAnalyticConc Dc Da u 0)
        (fun u ↦ ennpeAnalyticConc Dc Da u 0) x := by
  have hDaDc : Da + Dc ≠ 0 := by rwa [add_comm]
  rw [ennpeAnalyticPotGrad_def, ennpeAnalyticICRepaired_def,
    (hasDerivAt_ennpeAnalyticConc_x Dc Da x 0).deriv, ennpeAnalyticConc_initial]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hD, hDaDc, hc]; ring

/-- Concrete witness `(D_c, D_a, x) = (0.5, 0.05, 1/2)` showing that `w(x, 0)` matches
`ennpeAnalyticICRepaired` and differs from the printed sign in `\label{eq:analytic_IC}`. -/
theorem exists_ennpeAnalyticICPrinted_discrepancy :
    ∃ Dc Da x : ℝ, Dc = 0.5 ∧ Da = 0.05 ∧ x = 1 / 2 ∧
      ennpeAnalyticPotGrad Dc Da x 0 =
        ennpeAnalyticICRepaired Dc Da
          (fun u ↦ ennpeAnalyticConc Dc Da u 0)
          (fun u ↦ ennpeAnalyticConc Dc Da u 0) x ∧
      ennpeAnalyticPotGrad Dc Da x 0 ≠
        ennpeAnalyticICPrinted Dc Da
          (fun u ↦ ennpeAnalyticConc Dc Da u 0)
          (fun u ↦ ennpeAnalyticConc Dc Da u 0) x := by
  refine ⟨0.5, 0.05, 1 / 2, rfl, rfl, rfl, ?_, ?_⟩
  · refine ennpeAnalyticPotGrad_zero_eq_repaired 0.5 0.05 (1 / 2) (by norm_num) ?_
    have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by
      convert Real.cos_pi_div_two using 2; ring
    rw [hcos]; norm_num
  · rw [ennpeAnalyticPotGrad_def, ennpeAnalyticICPrinted_def,
      (hasDerivAt_ennpeAnalyticConc_x 0.5 0.05 (1 / 2) 0).deriv, ennpeAnalyticConc_initial]
    have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by
      convert Real.cos_pi_div_two using 2; ring
    have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
      convert Real.sin_pi_div_two using 2; ring
    simp only [mul_zero, Real.exp_zero, mul_one, hcos, hsin]
    intro h
    ring_nf at h
    linarith [Real.pi_pos]

/-- Universal negation of the printed analytic initial condition `\label{eq:analytic_IC}`
(`paper_BIT.tex:1497`) for the electric potential gradient `w(x, 0)`. -/
theorem not_forall_ennpeAnalyticICPrinted :
    ¬ (∀ (Dc Da x : ℝ), Dc + Da ≠ 0 → 2 + Real.cos (Real.pi * x) ≠ 0 →
      ennpeAnalyticPotGrad Dc Da x 0 =
        ennpeAnalyticICPrinted Dc Da
          (fun u ↦ ennpeAnalyticConc Dc Da u 0)
          (fun u ↦ ennpeAnalyticConc Dc Da u 0) x) := by
  intro hforall
  obtain ⟨Dc, Da, x, hDc, hDa, hx, _, hne⟩ := exists_ennpeAnalyticICPrinted_discrepancy
  apply hne
  apply hforall Dc Da x
  · rw [hDc, hDa]; norm_num
  · rw [hx]
    have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by
      convert Real.cos_pi_div_two using 2; ring
    rw [hcos]; norm_num

end AnalyticICDiscrepancy

/-! ### 3. Staggered-Grid ENNPE Discretization, Conservation, and Consistency -/

section DiscreteENNPE

/-- Interior cell-edge numerical flux
`(C_{l+1} - C_l) / Δx^2 + sign * ((C_l + C_{l+1}) / (2 Δx)) * W_l` on the staggered grid. -/
noncomputable def ennpeEdgeFlux (Ns : ℕ) (sign : ℝ) (C : Fin Ns → ℝ) (W : Fin (Ns - 1) → ℝ)
    (l : Fin (Ns - 1)) : ℝ :=
  let dx : ℝ := 1 / (Ns : ℝ)
  let cL := C ⟨l.1, by omega⟩
  let cR := C ⟨l.1 + 1, by omega⟩
  (cR - cL) / dx ^ 2 + sign * ((cL + cR) / (2 * dx)) * W l

/-- Definitional formula for `ennpeEdgeFlux`. -/
theorem ennpeEdgeFlux_def (Ns : ℕ) (sign : ℝ) (C : Fin Ns → ℝ) (W : Fin (Ns - 1) → ℝ)
    (l : Fin (Ns - 1)) :
    ennpeEdgeFlux Ns sign C W l =
      let dx : ℝ := 1 / (Ns : ℝ)
      let cL := C ⟨l.1, by omega⟩
      let cR := C ⟨l.1 + 1, by omega⟩
      (cR - cL) / dx ^ 2 + sign * ((cL + cR) / (2 * dx)) * W l := rfl

/-- Conservative cell divergence `(M C + sign • B_C)_j` incorporating the zero-flux Robin boundary
conditions at `x = 0` and `x = 1`. -/
noncomputable def ennpeCellDiv (Ns : ℕ) (sign : ℝ) (C : Fin Ns → ℝ) (W : Fin (Ns - 1) → ℝ)
    (j : Fin Ns) : ℝ :=
  (if h : j.1 < Ns - 1 then ennpeEdgeFlux Ns sign C W ⟨j.1, h⟩ else 0) -
    (if h : 0 < j.1 then ennpeEdgeFlux Ns sign C W ⟨j.1 - 1, by omega⟩ else 0)

/-- Definitional formula for `ennpeCellDiv`. -/
theorem ennpeCellDiv_def (Ns : ℕ) (sign : ℝ) (C : Fin Ns → ℝ) (W : Fin (Ns - 1) → ℝ) (j : Fin Ns) :
    ennpeCellDiv Ns sign C W j =
      (if h : j.1 < Ns - 1 then ennpeEdgeFlux Ns sign C W ⟨j.1, h⟩ else 0) -
        (if h : 0 < j.1 then ennpeEdgeFlux Ns sign C W ⟨j.1 - 1, by omega⟩ else 0) := rfl

/-- Staggered-grid semi-discrete differential right-hand side `[D_c (M C + B_C), D_a (M A - B_A)]^T`
on `ℝ^{2 N_s}`. -/
noncomputable def ennpeDiscreteF (Dc Da : ℝ) (Ns : ℕ) (y : EuclideanSpace ℝ (Fin (2 * Ns)))
    (z : EuclideanSpace ℝ (Fin (Ns - 1))) (_t : ℝ) : EuclideanSpace ℝ (Fin (2 * Ns)) :=
  let e := finCongr (two_mul Ns)
  let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
  let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
  WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦
    Fin.addCases (fun j ↦ Dc * ennpeCellDiv Ns 1 C z j)
      (fun j ↦ Da * ennpeCellDiv Ns (-1) A z j) (e i))

/-- Definitional formula for `ennpeDiscreteF`. -/
theorem ennpeDiscreteF_def (Dc Da : ℝ) (Ns : ℕ) (y : EuclideanSpace ℝ (Fin (2 * Ns)))
    (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ) :
    ennpeDiscreteF Dc Da Ns y z t =
      let e := finCongr (two_mul Ns)
      let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
      let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
      WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦
        Fin.addCases (fun j ↦ Dc * ennpeCellDiv Ns 1 C z j)
          (fun j ↦ Da * ennpeCellDiv Ns (-1) A z j) (e i)) := rfl

@[simp, grind =] theorem ennpeDiscreteF_apply (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ)
    (i : Fin (2 * Ns)) :
    ennpeDiscreteF Dc Da Ns y z t i =
      let e := finCongr (two_mul Ns)
      Fin.addCases (fun j ↦ Dc * ennpeCellDiv Ns 1 (fun k ↦ y (e.symm (Fin.castAdd Ns k))) z j)
        (fun j ↦ Da * ennpeCellDiv Ns (-1) (fun k ↦ y (e.symm (Fin.natAdd Ns k))) z j)
        (e i) := rfl

/-- Reduced electroneutrality constraint `g(y, t) = Π(C) - Π(A)` on `ℝ^{N_s - 1}` evaluating at
cell centers `j = 2, …, N_s`. -/
noncomputable def ennpeDiscreteG (Ns : ℕ) (y : EuclideanSpace ℝ (Fin (2 * Ns))) (_t : ℝ) :
    EuclideanSpace ℝ (Fin (Ns - 1)) :=
  let e := finCongr (two_mul Ns)
  WithLp.toLp 2 (fun l : Fin (Ns - 1) ↦
    y (e.symm (Fin.castAdd Ns ⟨l.1 + 1, by omega⟩)) -
      y (e.symm (Fin.natAdd Ns ⟨l.1 + 1, by omega⟩)))

/-- Definitional formula for `ennpeDiscreteG`. -/
theorem ennpeDiscreteG_def (Ns : ℕ) (y : EuclideanSpace ℝ (Fin (2 * Ns))) (t : ℝ) :
    ennpeDiscreteG Ns y t =
      let e := finCongr (two_mul Ns)
      WithLp.toLp 2 (fun l : Fin (Ns - 1) ↦
        y (e.symm (Fin.castAdd Ns ⟨l.1 + 1, by omega⟩)) -
          y (e.symm (Fin.natAdd Ns ⟨l.1 + 1, by omega⟩))) := rfl

@[simp, grind =] theorem ennpeDiscreteG_apply (Ns : ℕ) (y : EuclideanSpace ℝ (Fin (2 * Ns)))
    (t : ℝ) (l : Fin (Ns - 1)) :
    ennpeDiscreteG Ns y t l =
      let e := finCongr (two_mul Ns)
      y (e.symm (Fin.castAdd Ns ⟨l.1 + 1, by omega⟩)) -
        y (e.symm (Fin.natAdd Ns ⟨l.1 + 1, by omega⟩)) := rfl

/-- Discrete consistent initial electric potential gradient `W_l(0)` for `l = 1, …, N_s - 1`. -/
noncomputable def ennpeDiscreteZ0 (Dc Da : ℝ) (Ns : ℕ) (C A : Fin Ns → ℝ) :
    EuclideanSpace ℝ (Fin (Ns - 1)) :=
  WithLp.toLp 2 (fun l : Fin (Ns - 1) ↦
    let dx : ℝ := 1 / (Ns : ℝ)
    let cL := C ⟨l.1, by omega⟩
    let cR := C ⟨l.1 + 1, by omega⟩
    let aL := A ⟨l.1, by omega⟩
    let aR := A ⟨l.1 + 1, by omega⟩
    (Dc * ((cL - cR) / dx) - Da * ((aL - aR) / dx)) /
      (Dc * ((cL + cR) / 2) + Da * ((aL + aR) / 2)))

/-- Definitional formula for `ennpeDiscreteZ0`. -/
theorem ennpeDiscreteZ0_def (Dc Da : ℝ) (Ns : ℕ) (C A : Fin Ns → ℝ) :
    ennpeDiscreteZ0 Dc Da Ns C A =
      WithLp.toLp 2 (fun l : Fin (Ns - 1) ↦
        let dx : ℝ := 1 / (Ns : ℝ)
        let cL := C ⟨l.1, by omega⟩
        let cR := C ⟨l.1 + 1, by omega⟩
        let aL := A ⟨l.1, by omega⟩
        let aR := A ⟨l.1 + 1, by omega⟩
        (Dc * ((cL - cR) / dx) - Da * ((aL - aR) / dx)) /
          (Dc * ((cL + cR) / 2) + Da * ((aL + aR) / 2))) := rfl

@[simp, grind =] theorem ennpeDiscreteZ0_apply (Dc Da : ℝ) (Ns : ℕ) (C A : Fin Ns → ℝ)
    (l : Fin (Ns - 1)) :
    ennpeDiscreteZ0 Dc Da Ns C A l =
      let dx : ℝ := 1 / (Ns : ℝ)
      let cL := C ⟨l.1, by omega⟩
      let cR := C ⟨l.1 + 1, by omega⟩
      let aL := A ⟨l.1, by omega⟩
      let aR := A ⟨l.1 + 1, by omega⟩
      (Dc * ((cL - cR) / dx) - Da * ((aL - aR) / dx)) /
        (Dc * ((cL + cR) / 2) + Da * ((aL + aR) / 2)) := rfl

/-- Discrete initial cell-center concentration profile `2 + \cos(\pi (2 j + 1) / (2 N_s))`. -/
noncomputable def ennpeDiscreteInitConc (Ns : ℕ) : Fin Ns → ℝ :=
  fun j ↦ 2 + Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) / (2 * (Ns : ℝ))))

/-- Definitional formula for `ennpeDiscreteInitConc`. -/
theorem ennpeDiscreteInitConc_def (Ns : ℕ) :
    ennpeDiscreteInitConc Ns =
      fun j ↦ 2 + Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) / (2 * (Ns : ℝ)))) := rfl

@[simp, grind =] theorem ennpeDiscreteInitConc_apply (Ns : ℕ) (j : Fin Ns) :
    ennpeDiscreteInitConc Ns j =
      2 + Real.cos (Real.pi * ((2 * (j.1 : ℝ) + 1) / (2 * (Ns : ℝ)))) := rfl

private theorem sum_ennpeCellDiv_eq_zero (Ns : ℕ) (sign : ℝ) (C : Fin Ns → ℝ)
    (W : Fin (Ns - 1) → ℝ) : ∑ j : Fin Ns, ennpeCellDiv Ns sign C W j = 0 := by
  simp_rw [ennpeCellDiv_def, Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin Ns, if h : j.1 < Ns - 1 then ennpeEdgeFlux Ns sign C W ⟨j.1, h⟩ else 0) =
      ∑ l : Fin (Ns - 1), ennpeEdgeFlux Ns sign C W l := by
    refine Finset.sum_bij_ne_zero
      (fun j _ hne ↦ ⟨j.1, by by_contra h; simp [h] at hne⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val (n := Ns - 1)) heq))
      (fun l _ hne ↦ ⟨⟨l.1, by omega⟩, Finset.mem_univ _, by simp [l.2, hne], rfl⟩)
      (fun j _ hne ↦ by
        have hp : j.1 < Ns - 1 := by by_contra h; simp [h] at hne
        simp [hp])
  have h2 : (∑ j : Fin Ns,
      if h : 0 < j.1 then ennpeEdgeFlux Ns sign C W ⟨j.1 - 1, by omega⟩ else 0) =
      ∑ l : Fin (Ns - 1), ennpeEdgeFlux Ns sign C W l := by
    refine Finset.sum_bij_ne_zero
      (fun j _ hne ↦ ⟨j.1 - 1, by
        have hp : 0 < j.1 := by by_contra h; simp [h] at hne
        omega⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ h₁ j₂ _ h₂ heq ↦ by
        have hp₁ : 0 < j₁.1 := by by_contra h; simp [h] at h₁
        have hp₂ : 0 < j₂.1 := by by_contra h; simp [h] at h₂
        have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg (Fin.val (n := Ns - 1)) heq
        ext; omega)
      (fun l _ hne ↦ ⟨⟨l.1 + 1, by omega⟩, Finset.mem_univ _,
        by simp [Nat.succ_pos l.1, hne], by ext; simp⟩)
      (fun j _ hne ↦ by
        have hp : 0 < j.1 := by by_contra h; simp [h] at hne
        simp [hp])
  rw [h1, h2, sub_self]

/-- Discrete cation mass conservation `\sum_{j=1}^{N_s} \dot{C}_j = 0` for the staggered-grid
ENNPE semi-discretization. -/
theorem ennpeDiscreteF_sum_cation_eq_zero (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ) :
    ∑ j : Fin Ns,
      (ennpeDiscreteF Dc Da Ns y z t) ((finCongr (two_mul Ns)).symm (Fin.castAdd Ns j)) = 0 := by
  simp only [ennpeDiscreteF_apply, Equiv.apply_symm_apply, Fin.addCases_left, ← Finset.mul_sum,
    sum_ennpeCellDiv_eq_zero, mul_zero]

/-- Discrete anion mass conservation `\sum_{j=1}^{N_s} \dot{A}_j = 0` for the staggered-grid
ENNPE semi-discretization. -/
theorem ennpeDiscreteF_sum_anion_eq_zero (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ) :
    ∑ j : Fin Ns,
      (ennpeDiscreteF Dc Da Ns y z t) ((finCongr (two_mul Ns)).symm (Fin.natAdd Ns j)) = 0 := by
  simp only [ennpeDiscreteF_apply, Equiv.apply_symm_apply, Fin.addCases_right, ← Finset.mul_sum,
    sum_ennpeCellDiv_eq_zero, mul_zero]

/-- Literal printed semi-discrete differential right-hand side
`[D_c (M C + B_C), D_a M A - D_c B_A]^T` from `\label{eq:hc_index_2_equation}`
(`paper_BIT.tex:1426, 1453`), which uses `-D_c B_A` and replaces `A_{N_s}` with `C_{N_s}` in the
last component of `B_A`. -/
noncomputable def ennpeDiscreteFPrinted (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (_t : ℝ) :
    EuclideanSpace ℝ (Fin (2 * Ns)) :=
  let e := finCongr (two_mul Ns)
  let dx : ℝ := 1 / (Ns : ℝ)
  let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
  let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
  let mA (j : Fin Ns) : ℝ :=
    (if h : j.1 < Ns - 1 then (A ⟨j.1 + 1, by omega⟩ - A j) / dx ^ 2 else 0) -
      (if 0 < j.1 then (A j - A ⟨j.1 - 1, by omega⟩) / dx ^ 2 else 0)
  let bAPrinted (j : Fin Ns) : ℝ :=
    (if h : j.1 < Ns - 1 then
      ((A j + A ⟨j.1 + 1, by omega⟩) / (2 * dx)) * z ⟨j.1, h⟩ else 0) -
    (if h : 0 < j.1 then
      ((A ⟨j.1 - 1, by omega⟩ + if j.1 = Ns - 1 then C j else A j) / (2 * dx)) *
        z ⟨j.1 - 1, by omega⟩ else 0)
  WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦
    Fin.addCases (fun j ↦ Dc * ennpeCellDiv Ns 1 C z j)
      (fun j ↦ Da * mA j - Dc * bAPrinted j) (e i))

/-- Definitional formula for `ennpeDiscreteFPrinted`. -/
theorem ennpeDiscreteFPrinted_def (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ) :
    ennpeDiscreteFPrinted Dc Da Ns y z t =
      let e := finCongr (two_mul Ns)
      let dx : ℝ := 1 / (Ns : ℝ)
      let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
      let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
      let mA (j : Fin Ns) : ℝ :=
        (if h : j.1 < Ns - 1 then (A ⟨j.1 + 1, by omega⟩ - A j) / dx ^ 2 else 0) -
          (if 0 < j.1 then (A j - A ⟨j.1 - 1, by omega⟩) / dx ^ 2 else 0)
      let bAPrinted (j : Fin Ns) : ℝ :=
        (if h : j.1 < Ns - 1 then
          ((A j + A ⟨j.1 + 1, by omega⟩) / (2 * dx)) * z ⟨j.1, h⟩ else 0) -
        (if h : 0 < j.1 then
          ((A ⟨j.1 - 1, by omega⟩ + if j.1 = Ns - 1 then C j else A j) / (2 * dx)) *
            z ⟨j.1 - 1, by omega⟩ else 0)
      WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦
        Fin.addCases (fun j ↦ Dc * ennpeCellDiv Ns 1 C z j)
          (fun j ↦ Da * mA j - Dc * bAPrinted j) (e i)) := rfl

@[simp, grind =] theorem ennpeDiscreteFPrinted_apply (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ)
    (i : Fin (2 * Ns)) :
    ennpeDiscreteFPrinted Dc Da Ns y z t i =
      let e := finCongr (two_mul Ns)
      let dx : ℝ := 1 / (Ns : ℝ)
      let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
      let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
      let mA (j : Fin Ns) : ℝ :=
        (if h : j.1 < Ns - 1 then (A ⟨j.1 + 1, by omega⟩ - A j) / dx ^ 2 else 0) -
          (if 0 < j.1 then (A j - A ⟨j.1 - 1, by omega⟩) / dx ^ 2 else 0)
      let bAPrinted (j : Fin Ns) : ℝ :=
        (if h : j.1 < Ns - 1 then
          ((A j + A ⟨j.1 + 1, by omega⟩) / (2 * dx)) * z ⟨j.1, h⟩ else 0) -
        (if h : 0 < j.1 then
          ((A ⟨j.1 - 1, by omega⟩ + if j.1 = Ns - 1 then C j else A j) / (2 * dx)) *
            z ⟨j.1 - 1, by omega⟩ else 0)
      Fin.addCases (fun j ↦ Dc * ennpeCellDiv Ns 1 C z j)
        (fun j ↦ Da * mA j - Dc * bAPrinted j) (e i) := rfl

/-- Concrete witness on `N_s = 2`, `D_c = 0.5`, `D_a = 0.05` showing that the literal printed
right-hand side `ennpeDiscreteFPrinted` violates Appendix B discrete anion mass conservation. -/
theorem exists_ennpeDiscreteFPrinted_anion_conservation_failure :
    ∃ (y : EuclideanSpace ℝ (Fin (2 * 2))) (z : EuclideanSpace ℝ (Fin (2 - 1))),
      ∑ j : Fin 2,
        ennpeDiscreteFPrinted 0.5 0.05 2 y z 0
          ((finCongr (two_mul 2)).symm (Fin.natAdd 2 j)) ≠ 0 := by
  let y : EuclideanSpace ℝ (Fin (2 * 2)) := WithLp.toLp 2 ![0, 0, 0, 1]
  let z : EuclideanSpace ℝ (Fin (2 - 1)) := WithLp.toLp 2 ![1]
  refine ⟨y, z, ?_⟩
  rw [Fin.sum_univ_two]
  have hy1 : y ((finCongr (two_mul 2)).symm (Fin.castAdd 2 1)) = 0 := by
    change (![(0 : ℝ), 0, 0, 1] : Fin 4 → ℝ) 1 = 0; norm_num
  have hy2 : y ((finCongr (two_mul 2)).symm (Fin.natAdd 2 0)) = 0 := by
    change (![(0 : ℝ), 0, 0, 1] : Fin 4 → ℝ) 2 = 0; norm_num
  have hy3 : y ((finCongr (two_mul 2)).symm (Fin.natAdd 2 1)) = 1 := by
    change (![(0 : ℝ), 0, 0, 1] : Fin 4 → ℝ) 3 = 1; norm_num
  have hz0 : ∀ h : 0 < 2 - 1, z ⟨0, h⟩ = 1 := fun _ ↦ rfl
  have h10 : (⟨(0 : ℕ) + 1, by omega⟩ : Fin 2) = 1 := rfl
  have h01 : (⟨(1 : ℕ) - 1, by omega⟩ : Fin 2) = 0 := rfl
  simp only [ennpeDiscreteFPrinted_apply, Equiv.apply_symm_apply, Fin.addCases_right]
  dsimp only [Fin.val_zero, Fin.val_one]
  simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.zero_lt_one, Nat.reduceSub, Nat.zero_add, ↓reduceIte]
  rw [h10, h01, hy1, hy2, hy3, hz0]
  norm_num

/-- Universal negation of discrete anion mass conservation for the literal printed right-hand
side `ennpeDiscreteFPrinted` (`\label{eq:hc_index_2_equation}`, `paper_BIT.tex:1426, 1453`). -/
theorem not_forall_ennpeDiscreteFPrinted_anion_conservation :
    ¬ (∀ (Dc Da : ℝ) (Ns : ℕ)
        (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ),
        ∑ j : Fin Ns,
          (ennpeDiscreteFPrinted Dc Da Ns y z t)
            ((finCongr (two_mul Ns)).symm (Fin.natAdd Ns j)) = 0) := by
  intro hforall
  obtain ⟨y, z, hne⟩ := exists_ennpeDiscreteFPrinted_anion_conservation_failure
  exact hne (hforall 0.5 0.05 2 y z 0)

private noncomputable def ennpeDiscreteGCLM (Ns : ℕ) :
    EuclideanSpace ℝ (Fin (2 * Ns)) →L[ℝ] EuclideanSpace ℝ (Fin (Ns - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ennpeDiscreteG Ns v 0
      map_add' := fun u v ↦ by ext l; simp [ennpeDiscreteG_apply]; ring
      map_smul' := fun c v ↦ by ext l; simp [ennpeDiscreteG_apply]; ring }

/-- Exact discrete index-2 initial consistency (both explicit `g(y_0, 0) = 0` and hidden
`g_y(y_0, 0) f(y_0, z_0, 0) + g_t(y_0, 0) = 0`) for the staggered-grid ENNPE DAE using
`ennpeDiscreteZ0`. -/
theorem isConsistentIndex2IC_ennpeDiscrete (Dc Da : ℝ) (Ns : ℕ) (_hNs : 2 ≤ Ns)
    (C0 A0 : Fin Ns → ℝ) (hCA : C0 = A0)
    (hdenom : ∀ l : Fin (Ns - 1),
      Dc * ((C0 ⟨l.1, by omega⟩ + C0 ⟨l.1 + 1, by omega⟩) / 2) +
        Da * ((A0 ⟨l.1, by omega⟩ + A0 ⟨l.1 + 1, by omega⟩) / 2) ≠ 0) :
    IsConsistentIndex2IC (ennpeDiscreteF Dc Da Ns) (ennpeDiscreteG Ns)
      (WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦ Fin.addCases C0 A0 (finCongr (two_mul Ns) i)))
      (ennpeDiscreteZ0 Dc Da Ns C0 A0) := by
  let e := finCongr (two_mul Ns)
  let y0 : EuclideanSpace ℝ (Fin (2 * Ns)) :=
    WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦ Fin.addCases C0 A0 (e i))
  let z0 : EuclideanSpace ℝ (Fin (Ns - 1)) := ennpeDiscreteZ0 Dc Da Ns C0 A0
  have hNs_ne : (Ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hedge : ∀ l : Fin (Ns - 1),
      Dc * ennpeEdgeFlux Ns 1 C0 z0 l - Da * ennpeEdgeFlux Ns (-1) A0 z0 l = 0 := fun l ↦ by
    have hd := hdenom l
    simp only [ennpeEdgeFlux_def, z0, ennpeDiscreteZ0_apply]
    set cL := C0 ⟨l.1, by omega⟩
    set cR := C0 ⟨l.1 + 1, by omega⟩
    set aL := A0 ⟨l.1, by omega⟩
    set aR := A0 ⟨l.1 + 1, by omega⟩
    apply mul_right_cancel₀ hd
    rw [zero_mul]
    simp only [sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
    field_simp [hNs_ne]; ring
  rw [isConsistentIndex2IC_iff]
  refine ⟨?_, ?_⟩
  · ext l
    change y0 (e.symm (Fin.castAdd Ns ⟨l.1 + 1, by omega⟩)) -
      y0 (e.symm (Fin.natAdd Ns ⟨l.1 + 1, by omega⟩)) = 0
    dsimp only [y0]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.addCases_left, Fin.addCases_right,
      hCA, sub_self]
  · have hgy : hessenbergFDerivY (ennpeDiscreteG Ns) y0 0 = ennpeDiscreteGCLM Ns := by
      rw [hessenbergFDerivY_def]; exact (ennpeDiscreteGCLM Ns).hasFDerivAt.fderiv
    have ht : deriv (fun _ : ℝ ↦ ennpeDiscreteG Ns y0 0) 0 = 0 :=
      deriv_const (0 : ℝ) (ennpeDiscreteG Ns y0 0)
    change (hessenbergFDerivY (ennpeDiscreteG Ns) y0 0)
      (ennpeDiscreteF Dc Da Ns y0 z0 0) + deriv (fun _ : ℝ ↦ ennpeDiscreteG Ns y0 0) 0 = 0
    rw [hgy, ht, add_zero]
    ext l
    change ennpeDiscreteG Ns (ennpeDiscreteF Dc Da Ns y0 z0 0) 0 l = 0
    simp only [ennpeDiscreteG_apply, ennpeDiscreteF_apply, Equiv.apply_symm_apply,
      Fin.addCases_left, Fin.addCases_right]
    have hC0 : (fun k : Fin Ns ↦ y0 (e.symm (Fin.castAdd Ns k))) = C0 :=
      funext fun k ↦ by dsimp only [y0]; rw [Equiv.apply_symm_apply, Fin.addCases_left]
    have hA0 : (fun k : Fin Ns ↦ y0 (e.symm (Fin.natAdd Ns k))) = A0 :=
      funext fun k ↦ by dsimp only [y0]; rw [Equiv.apply_symm_apply, Fin.addCases_right]
    rw [hC0, hA0]
    simp only [ennpeCellDiv_def, Nat.add_sub_cancel]
    split_ifs with h₁ h₂
    · linear_combination hedge ⟨l.1 + 1, h₁⟩ - hedge l
    · exfalso; omega
    · linear_combination -hedge l
    · exfalso; omega

/-- Index-2 initial consistency for the ENNPE cosine initial profile `ennpeDiscreteInitConc`
whenever `0 < D_c`, `0 < D_a`, and `2 ≤ N_s`. -/
theorem isConsistentIndex2IC_ennpeDiscrete_initProfile (Dc Da : ℝ) (hDc : 0 < Dc) (hDa : 0 < Da)
    (Ns : ℕ) (hNs : 2 ≤ Ns) :
    IsConsistentIndex2IC (ennpeDiscreteF Dc Da Ns) (ennpeDiscreteG Ns)
      (WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦
        Fin.addCases (ennpeDiscreteInitConc Ns) (ennpeDiscreteInitConc Ns)
          (finCongr (two_mul Ns) i)))
      (ennpeDiscreteZ0 Dc Da Ns (ennpeDiscreteInitConc Ns) (ennpeDiscreteInitConc Ns)) := by
  refine isConsistentIndex2IC_ennpeDiscrete Dc Da Ns hNs _ _ rfl fun l ↦ ?_
  have hpos : ∀ k : Fin Ns, 0 < ennpeDiscreteInitConc Ns k := fun k ↦ by
    rw [ennpeDiscreteInitConc_apply]
    linarith [Real.neg_one_le_cos (Real.pi * ((2 * (k.1 : ℝ) + 1) / (2 * (Ns : ℝ))))]
  have hcL := hpos ⟨l.1, by omega⟩
  have hcR := hpos ⟨l.1 + 1, by omega⟩
  have hprod : 0 < (Dc + Da) * ((ennpeDiscreteInitConc Ns ⟨l.1, by omega⟩ +
      ennpeDiscreteInitConc Ns ⟨l.1 + 1, by omega⟩) / 2) :=
    mul_pos (add_pos hDc hDa) (by linarith)
  linarith [show Dc * ((ennpeDiscreteInitConc Ns ⟨l.1, by omega⟩ +
      ennpeDiscreteInitConc Ns ⟨l.1 + 1, by omega⟩) / 2) +
    Da * ((ennpeDiscreteInitConc Ns ⟨l.1, by omega⟩ +
      ennpeDiscreteInitConc Ns ⟨l.1 + 1, by omega⟩) / 2) =
    (Dc + Da) * ((ennpeDiscreteInitConc Ns ⟨l.1, by omega⟩ +
      ennpeDiscreteInitConc Ns ⟨l.1 + 1, by omega⟩) / 2) by ring]

private theorem ennpeDiscrete_sol_block_sum_const (T : ℝ) (Ns : ℕ)
    (idx : Fin Ns → Fin (2 * Ns)) {y : ℝ → EuclideanSpace ℝ (Fin (2 * Ns))}
    (hy_diff : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y s)
    (hsum_zero : ∀ s ∈ Set.Icc (0 : ℝ) T, ∑ j : Fin Ns, (deriv y s) (idx j) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ j : Fin Ns, y t (idx j) = ∑ j : Fin Ns, y 0 (idx j) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ ∑ j : Fin Ns, y τ (idx j)) 0 s := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hcoord : ∀ j : Fin Ns, HasDerivAt (fun τ ↦ y τ (idx j)) ((deriv y s) (idx j)) s :=
      fun j ↦ by
        let proj : EuclideanSpace ℝ (Fin (2 * Ns)) →L[ℝ] ℝ := EuclideanSpace.proj (idx j)
        exact proj.hasFDerivAt.comp_hasDerivAt s (hy_diff s hsT).hasDerivAt
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hcoord j
    rwa [hsum_zero s hsT] at hsum
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint.symm

/-- Conservation of total discrete cation mass `\sum_{j=1}^{N_s} C_j(t)` along any differentiable
trajectory of the semi-discrete ENNPE system on `[0, T]`. -/
theorem ennpeDiscrete_sol_sum_cation_const (Dc Da T : ℝ) (_hT : 0 ≤ T) (Ns : ℕ)
    {y : ℝ → EuclideanSpace ℝ (Fin (2 * Ns))}
    {z : ℝ → EuclideanSpace ℝ (Fin (Ns - 1))}
    (hy_diff : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y s)
    (hy_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, deriv y s = ennpeDiscreteF Dc Da Ns (y s) (z s) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ j : Fin Ns, y t ((finCongr (two_mul Ns)).symm (Fin.castAdd Ns j)) =
      ∑ j : Fin Ns, y 0 ((finCongr (two_mul Ns)).symm (Fin.castAdd Ns j)) :=
  ennpeDiscrete_sol_block_sum_const T Ns _ hy_diff
    (fun s hs ↦ by rw [hy_ode s hs]; exact ennpeDiscreteF_sum_cation_eq_zero Dc Da Ns (y s) (z s) s)
    ht

/-- Conservation of total discrete anion mass `\sum_{j=1}^{N_s} A_j(t)` along any differentiable
trajectory of the semi-discrete ENNPE system on `[0, T]`. -/
theorem ennpeDiscrete_sol_sum_anion_const (Dc Da T : ℝ) (_hT : 0 ≤ T) (Ns : ℕ)
    {y : ℝ → EuclideanSpace ℝ (Fin (2 * Ns))}
    {z : ℝ → EuclideanSpace ℝ (Fin (Ns - 1))}
    (hy_diff : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y s)
    (hy_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, deriv y s = ennpeDiscreteF Dc Da Ns (y s) (z s) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ j : Fin Ns, y t ((finCongr (two_mul Ns)).symm (Fin.natAdd Ns j)) =
      ∑ j : Fin Ns, y 0 ((finCongr (two_mul Ns)).symm (Fin.natAdd Ns j)) :=
  ennpeDiscrete_sol_block_sum_const T Ns _ hy_diff
    (fun s hs ↦ by rw [hy_ode s hs]; exact ennpeDiscreteF_sum_anion_eq_zero Dc Da Ns (y s) (z s) s)
    ht

/-- Appendix B electroneutrality propagation (`paper_BIT.tex:1879-1882`): if `C_j(0) = A_j(0)` for
all cells `j` and the reduced constraint `Π(C - A) = 0` holds at cells `j = 2, …, N_s`, then
discrete mass conservation forces `C_1(t) = A_1(t)` (cell index `0` in `Fin N_s`) and hence
`C_j(t) = A_j(t)` for every cell `j : Fin N_s`. -/
theorem ennpeDiscrete_sol_cell_zero_electroneutrality (Dc Da T : ℝ) (hT : 0 ≤ T)
    (Ns : ℕ) (hNs : 0 < Ns)
    {y : ℝ → EuclideanSpace ℝ (Fin (2 * Ns))}
    {z : ℝ → EuclideanSpace ℝ (Fin (Ns - 1))}
    (hy_diff : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y s)
    (hy_ode : ∀ s ∈ Set.Icc (0 : ℝ) T, deriv y s = ennpeDiscreteF Dc Da Ns (y s) (z s) s)
    (h0 : ∀ j : Fin Ns,
      y 0 ((finCongr (two_mul Ns)).symm (Fin.castAdd Ns j)) =
        y 0 ((finCongr (two_mul Ns)).symm (Fin.natAdd Ns j)))
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) T, ennpeDiscreteG Ns (y s) s = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    y t ((finCongr (two_mul Ns)).symm (Fin.castAdd Ns ⟨0, hNs⟩)) =
      y t ((finCongr (two_mul Ns)).symm (Fin.natAdd Ns ⟨0, hNs⟩)) ∧
    ∀ j : Fin Ns,
      y t ((finCongr (two_mul Ns)).symm (Fin.castAdd Ns j)) =
        y t ((finCongr (two_mul Ns)).symm (Fin.natAdd Ns j)) := by
  let e := finCongr (two_mul Ns)
  have hsumC := ennpeDiscrete_sol_sum_cation_const Dc Da T hT Ns hy_diff hy_ode ht
  have hsumA := ennpeDiscrete_sol_sum_anion_const Dc Da T hT Ns hy_diff hy_ode ht
  have hsum0 : ∑ j : Fin Ns, y 0 (e.symm (Fin.castAdd Ns j)) =
      ∑ j : Fin Ns, y 0 (e.symm (Fin.natAdd Ns j)) :=
    Finset.sum_congr rfl fun j _ ↦ h0 j
  have hsum_eq : ∑ j : Fin Ns, y t (e.symm (Fin.castAdd Ns j)) =
      ∑ j : Fin Ns, y t (e.symm (Fin.natAdd Ns j)) := by linarith
  have htail : ∀ j : Fin Ns, j ≠ ⟨0, hNs⟩ →
      y t (e.symm (Fin.castAdd Ns j)) = y t (e.symm (Fin.natAdd Ns j)) := by
    intro j hj
    have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun hzero ↦ hj (Fin.ext hzero)
    let l : Fin (Ns - 1) := ⟨j.1 - 1, by omega⟩
    have hl_eq : (⟨l.1 + 1, by omega⟩ : Fin Ns) = j := by ext; simp [l]; omega
    have hgl := congrFun (congrArg WithLp.ofLp (hg t ht)) l
    simp only [ennpeDiscreteG_apply, WithLp.ofLp_zero, Pi.zero_apply, hl_eq] at hgl
    exact sub_eq_zero.mp hgl
  have hzero : y t (e.symm (Fin.castAdd Ns ⟨0, hNs⟩)) =
      y t (e.symm (Fin.natAdd Ns ⟨0, hNs⟩)) := by
    have hsplitC := Finset.add_sum_erase Finset.univ
      (fun j : Fin Ns ↦ y t (e.symm (Fin.castAdd Ns j))) (Finset.mem_univ (⟨0, hNs⟩ : Fin Ns))
    have hsplitA := Finset.add_sum_erase Finset.univ
      (fun j : Fin Ns ↦ y t (e.symm (Fin.natAdd Ns j))) (Finset.mem_univ (⟨0, hNs⟩ : Fin Ns))
    have herase : ∑ j ∈ Finset.univ.erase (⟨0, hNs⟩ : Fin Ns), y t (e.symm (Fin.castAdd Ns j)) =
        ∑ j ∈ Finset.univ.erase (⟨0, hNs⟩ : Fin Ns), y t (e.symm (Fin.natAdd Ns j)) :=
      Finset.sum_congr rfl fun j hj ↦ htail j (Finset.ne_of_mem_erase hj)
    linarith
  refine ⟨hzero, fun j ↦ ?_⟩
  by_cases hj : j = ⟨0, hNs⟩
  · subst hj; exact hzero
  · exact htail j hj

end DiscreteENNPE

/-! ### 4. Index-2 Invertibility of the Staggered-Grid ENNPE DAE -/

section Index2Invertibility

private noncomputable def ennpeFDerivZCLM (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) :
    EuclideanSpace ℝ (Fin (Ns - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * Ns)) :=
  let e := finCongr (two_mul Ns)
  let dx : ℝ := 1 / (Ns : ℝ)
  let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
  let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
  let edgeC (w : EuclideanSpace ℝ (Fin (Ns - 1))) (l : Fin (Ns - 1)) : ℝ :=
    ((C ⟨l.1, by omega⟩ + C ⟨l.1 + 1, by omega⟩) / (2 * dx)) * w l
  let edgeA (w : EuclideanSpace ℝ (Fin (Ns - 1))) (l : Fin (Ns - 1)) : ℝ :=
    -((A ⟨l.1, by omega⟩ + A ⟨l.1 + 1, by omega⟩) / (2 * dx)) * w l
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (fun i : Fin (2 * Ns) ↦
        Fin.addCases
          (fun j ↦ Dc * ((if h : j.1 < Ns - 1 then edgeC w ⟨j.1, h⟩ else 0) -
            (if h : 0 < j.1 then edgeC w ⟨j.1 - 1, by omega⟩ else 0)))
          (fun j ↦ Da * ((if h : j.1 < Ns - 1 then edgeA w ⟨j.1, h⟩ else 0) -
            (if h : 0 < j.1 then edgeA w ⟨j.1 - 1, by omega⟩ else 0)))
          (e i))
      map_add' := fun w₁ w₂ ↦ by
        ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, edgeC, edgeA]
        cases h : e i using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;> ring
      map_smul' := fun c w ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, edgeC, edgeA]
        cases h : e i using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;> ring }

private theorem daeFDerivZ_ennpeDiscreteF_eq (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ) :
    daeFDerivZ (ennpeDiscreteF Dc Da Ns) y z t = ennpeFDerivZCLM Dc Da Ns y := by
  have heq : (fun v ↦ ennpeDiscreteF Dc Da Ns y v t) =
      fun v ↦ ennpeFDerivZCLM Dc Da Ns y v + ennpeDiscreteF Dc Da Ns y 0 t := by
    ext v i
    let e := finCongr (two_mul Ns)
    simp only [ennpeDiscreteF_apply, ennpeFDerivZCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add, Pi.add_apply]
    cases h : e i using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left, ennpeCellDiv_def, ennpeEdgeFlux_def, WithLp.ofLp_zero,
        Pi.zero_apply]
      split_ifs <;> ring
    | right j =>
      simp only [Fin.addCases_right, ennpeCellDiv_def, ennpeEdgeFlux_def, WithLp.ofLp_zero,
        Pi.zero_apply]
      split_ifs <;> ring
  rw [daeFDerivZ_def, heq]
  exact ((ennpeFDerivZCLM Dc Da Ns y).hasFDerivAt.add_const _).fderiv

private theorem sum_ite_le_sub_succ {n : ℕ} (f : Fin n → ℝ) (l : Fin n) :
    (∑ m : Fin n, if l.1 ≤ m.1 then f m else 0) -
      (∑ m : Fin n, if l.1 + 1 ≤ m.1 then f m else 0) = f l := by
  rw [← Finset.sum_sub_distrib]
  have hsingle : ∀ m : Fin n,
      (if l.1 ≤ m.1 then f m else 0) - (if l.1 + 1 ≤ m.1 then f m else 0) =
        if m = l then f l else 0 := fun m ↦ by
    by_cases hm : m = l
    · subst hm; simp
    · have hv : m.1 ≠ l.1 := fun h ↦ hm (Fin.ext h)
      split_ifs <;> simp_all <;> omega
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Index-2 invertibility of `(g_y f_z)` for the staggered-grid ENNPE DAE whenever the cell-edge
conductivity `D_c (C_l + C_{l+1})/2 + D_a (A_l + A_{l+1})/2` is nonzero on every interior edge. -/
theorem isUnit_hessenberg_ennpeDiscrete (Dc Da : ℝ) (Ns : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * Ns))) (z : EuclideanSpace ℝ (Fin (Ns - 1))) (t : ℝ)
    (hdenom : ∀ l : Fin (Ns - 1),
      let e := finCongr (two_mul Ns)
      let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
      let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
      Dc * ((C ⟨l.1, by omega⟩ + C ⟨l.1 + 1, by omega⟩) / 2) +
        Da * ((A ⟨l.1, by omega⟩ + A ⟨l.1 + 1, by omega⟩) / 2) ≠ 0) :
    IsUnit ((hessenbergFDerivY (ennpeDiscreteG Ns) y t).comp
      (daeFDerivZ (ennpeDiscreteF Dc Da Ns) y z t)) := by
  let e := finCongr (two_mul Ns)
  let dx : ℝ := 1 / (Ns : ℝ)
  let C : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.castAdd Ns j))
  let A : Fin Ns → ℝ := fun j ↦ y (e.symm (Fin.natAdd Ns j))
  let α : Fin (Ns - 1) → ℝ := fun l ↦
    Dc * ((C ⟨l.1, by omega⟩ + C ⟨l.1 + 1, by omega⟩) / 2) +
      Da * ((A ⟨l.1, by omega⟩ + A ⟨l.1 + 1, by omega⟩) / 2)
  have hgy : hessenbergFDerivY (ennpeDiscreteG Ns) y t = ennpeDiscreteGCLM Ns := by
    rw [hessenbergFDerivY_def]; exact (ennpeDiscreteGCLM Ns).hasFDerivAt.fderiv
  rw [hgy, daeFDerivZ_ennpeDiscreteF_eq]
  set L : EuclideanSpace ℝ (Fin (Ns - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (Ns - 1)) :=
    (ennpeDiscreteGCLM Ns).comp (ennpeFDerivZCLM Dc Da Ns y)
  have hL_apply : ∀ (w : EuclideanSpace ℝ (Fin (Ns - 1))) (l : Fin (Ns - 1)),
      L w l = (if h : l.1 + 1 < Ns - 1 then (α ⟨l.1 + 1, h⟩ / dx) * w ⟨l.1 + 1, h⟩ else 0) -
        (α l / dx) * w l := by
    intro w l
    change (ennpeDiscreteGCLM Ns) ((ennpeFDerivZCLM Dc Da Ns y) w) l = _
    simp only [ennpeDiscreteGCLM, ennpeFDerivZCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, ennpeDiscreteG_apply, Equiv.apply_symm_apply,
      Fin.addCases_left, Fin.addCases_right, Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte]
    split_ifs <;> · dsimp only [α, dx, C, A]; ring
  let Linv : EuclideanSpace ℝ (Fin (Ns - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (Ns - 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ WithLp.toLp 2 (fun l : Fin (Ns - 1) ↦
          -((1 / (Ns : ℝ)) / α l) * ∑ k : Fin (Ns - 1), if l.1 ≤ k.1 then r k else 0)
        map_add' := fun r₁ r₂ ↦ by
          ext l
          simp only [WithLp.ofLp_add, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]; ring
        map_smul' := fun c r ↦ by
          ext l
          have hsum : (∑ k : Fin (Ns - 1), if l.1 ≤ k.1 then (c • r) k else 0) =
              c * ∑ k : Fin (Ns - 1), if l.1 ≤ k.1 then r k else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            split_ifs <;> ring
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsum ⊢
          rw [hsum]; ring }
  refine ⟨⟨L, Linv, ?_, ?_⟩, rfl⟩
  · ext r l
    by_cases hNs : Ns ≤ 1
    · exact Fin.elim0 ⟨l.1, by omega⟩
    · have hNs_ne : (Ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdx : dx ≠ 0 := one_div_ne_zero hNs_ne
      change L (Linv r) l = r l
      rw [hL_apply]
      have hterm : ∀ k : Fin (Ns - 1), (α k / dx) * (Linv r k) =
          -(∑ m : Fin (Ns - 1), if k.1 ≤ m.1 then r m else 0) := fun k ↦ by
        have hαk : α k ≠ 0 := hdenom k
        change (α k / dx) * (-((1 / (Ns : ℝ)) / α k) *
          ∑ m : Fin (Ns - 1), if k.1 ≤ m.1 then r m else 0) = _
        dsimp only [dx]; field_simp [hdx, hαk, hNs_ne]
      rw [hterm l]
      split_ifs with h
      · rw [hterm ⟨l.1 + 1, h⟩]
        linarith [sum_ite_le_sub_succ (fun m ↦ r m) l]
      · have hzero : (∑ m : Fin (Ns - 1), if l.1 + 1 ≤ m.1 then r m else 0) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h_abs ↦ False.elim (by omega)
        linarith [sum_ite_le_sub_succ (fun m ↦ r m) l]
  · ext w l
    by_cases hNs : Ns ≤ 1
    · exact Fin.elim0 ⟨l.1, by omega⟩
    · have hNs_ne : (Ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdx : dx ≠ 0 := one_div_ne_zero hNs_ne
      have hα : α l ≠ 0 := hdenom l
      change Linv (L w) l = w l
      let g : Fin (Ns - 1) → ℝ := fun k ↦ (α k / dx) * w k
      have hsum_shift :
          (∑ k : Fin (Ns - 1), if l.1 ≤ k.1 then
            (if h : k.1 + 1 < Ns - 1 then g ⟨k.1 + 1, h⟩ else 0) else 0) =
          ∑ m : Fin (Ns - 1), if l.1 + 1 ≤ m.1 then g m else 0 := by
        refine Finset.sum_bij_ne_zero
          (fun k _ hne ↦ ⟨k.1 + 1, by by_contra h; simp [h] at hne⟩)
          (fun _ _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ _ _ heq ↦ by
            have hv : _ + 1 = _ + 1 := congrArg (Fin.val (n := Ns - 1)) heq
            ext; omega)
          (fun m _ hne ↦ by
            have hm1 : l.1 + 1 ≤ m.1 := by by_contra h; simp [h] at hne
            refine ⟨⟨m.1 - 1, by omega⟩, Finset.mem_univ _, ?_, by ext; dsimp; omega⟩
            have hl_le : l.1 ≤ m.1 - 1 := by omega
            have hm_lt : m.1 - 1 + 1 < Ns - 1 := by omega
            simp only [hl_le, ite_true, hm_lt, ↓reduceDIte]
            have hm_eq : (⟨m.1 - 1 + 1, hm_lt⟩ : Fin (Ns - 1)) = m := by
              ext; dsimp; omega
            rw [hm_eq]
            exact fun h0 ↦ hne (by simp [hm1, h0]))
          (fun k _ hne ↦ by
            have hl_le : l.1 ≤ k.1 := by by_contra h; simp [h] at hne
            have hk_lt : k.1 + 1 < Ns - 1 := by by_contra h; simp [h] at hne
            simp [hl_le, hk_lt])
      have htele : (∑ k : Fin (Ns - 1), if l.1 ≤ k.1 then L w k else 0) = -g l := by
        have hLw : ∀ k : Fin (Ns - 1), (if l.1 ≤ k.1 then L w k else 0) =
            (if l.1 ≤ k.1 then (if h : k.1 + 1 < Ns - 1 then g ⟨k.1 + 1, h⟩ else 0) else 0) -
              (if l.1 ≤ k.1 then g k else 0) := fun k ↦ by
          rw [hL_apply]; dsimp only [g]; split_ifs <;> ring
        simp_rw [hLw, Finset.sum_sub_distrib, hsum_shift]
        linarith [sum_ite_le_sub_succ g l]
      change (-((1 / (Ns : ℝ)) / α l) *
        ∑ k : Fin (Ns - 1), if l.1 ≤ k.1 then L w k else 0) = w l
      rw [htele]; dsimp only [g, dx]; field_simp [hdx, hα, hNs_ne]

end Index2Invertibility

/-! ### 5. Smoothness, Open Regularity Domain, and `index2ZDot` Regularity -/

section DiscreteRegularity

private theorem contDiff_ennpeEdgeFlux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ns : ℕ} (sign : ℝ) {C : X → Fin Ns → ℝ} {W : X → Fin (Ns - 1) → ℝ}
    (hC : ∀ k : Fin Ns, ContDiff ℝ 2 (fun x ↦ C x k))
    (hW : ∀ l : Fin (Ns - 1), ContDiff ℝ 2 (fun x ↦ W x l)) (l : Fin (Ns - 1)) :
    ContDiff ℝ 2 (fun x ↦ ennpeEdgeFlux Ns sign (C x) (W x) l) := by
  simp only [ennpeEdgeFlux_def]
  exact (((hC _).sub (hC _)).div_const _).add
    ((contDiff_const.mul (((hC _).add (hC _)).div_const _)).mul (hW l))

private theorem contDiff_ennpeCellDiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ns : ℕ} (sign : ℝ) {C : X → Fin Ns → ℝ} {W : X → Fin (Ns - 1) → ℝ}
    (hC : ∀ k : Fin Ns, ContDiff ℝ 2 (fun x ↦ C x k))
    (hW : ∀ l : Fin (Ns - 1), ContDiff ℝ 2 (fun x ↦ W x l)) (j : Fin Ns) :
    ContDiff ℝ 2 (fun x ↦ ennpeCellDiv Ns sign (C x) (W x) j) := by
  simp only [ennpeCellDiv_def]
  refine ContDiff.sub ?_ ?_
  · by_cases h : j.1 < Ns - 1 <;> simp only [h, ↓reduceDIte]
    · exact contDiff_ennpeEdgeFlux sign hC hW ⟨j.1, h⟩
    · exact contDiff_const
  · by_cases h : 0 < j.1 <;> simp only [h, ↓reduceDIte]
    · exact contDiff_ennpeEdgeFlux sign hC hW ⟨j.1 - 1, by omega⟩
    · exact contDiff_const

/-- `C^2` smoothness of `ennpeDiscreteF` in `(y, z, t)`. -/
theorem contDiff_ennpeDiscreteF (Dc Da : ℝ) (Ns : ℕ) :
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) ×
        EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
      ennpeDiscreteF Dc Da Ns p.1 p.2.1 p.2.2) := by
  let e := finCongr (two_mul Ns)
  have hproj : ∀ k : Fin (2 * Ns), ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        p.1 k) := fun k ↦ by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (2 * Ns)) k).contDiff (n := (2 : ℕ∞))
    exact h.comp contDiff_fst
  have hC : ∀ k : Fin Ns, ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        p.1 (e.symm (Fin.castAdd Ns k))) := fun k ↦
    hproj (e.symm (Fin.castAdd Ns k))
  have hA : ∀ k : Fin Ns, ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        p.1 (e.symm (Fin.natAdd Ns k))) := fun k ↦
    hproj (e.symm (Fin.natAdd Ns k))
  have hW : ∀ l : Fin (Ns - 1), ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        p.2.1 l) := fun l ↦ by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (Ns - 1)) l).contDiff (n := (2 : ℕ∞))
    exact h.comp (contDiff_fst.comp contDiff_snd)
  have hcoord : ∀ i : Fin (2 * Ns), ContDiff ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        ennpeDiscreteF Dc Da Ns p.1 p.2.1 p.2.2 i) := fun i ↦ by
    cases h : e i using Fin.addCases with
    | left j =>
      have heq : (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) ×
            EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
            ennpeDiscreteF Dc Da Ns p.1 p.2.1 p.2.2 i) =
          fun p ↦ Dc * ennpeCellDiv Ns 1 (fun k ↦ p.1 (e.symm (Fin.castAdd Ns k))) p.2.1 j := by
        ext p; simp only [ennpeDiscreteF_apply]; dsimp only [e]; rw [h, Fin.addCases_left]
      rw [heq]
      exact contDiff_const.mul (contDiff_ennpeCellDiv 1 hC hW j)
    | right j =>
      have heq : (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) ×
            EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
            ennpeDiscreteF Dc Da Ns p.1 p.2.1 p.2.2 i) =
          fun p ↦ Da * ennpeCellDiv Ns (-1) (fun k ↦ p.1 (e.symm (Fin.natAdd Ns k))) p.2.1 j := by
        ext p; simp only [ennpeDiscreteF_apply]; dsimp only [e]; rw [h, Fin.addCases_right]
      rw [heq]
      exact contDiff_const.mul (contDiff_ennpeCellDiv (-1) hA hW j)
  have heq : (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) ×
        EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        ennpeDiscreteF Dc Da Ns p.1 p.2.1 p.2.2) =
      fun p ↦ ∑ i : Fin (2 * Ns),
        (ennpeDiscreteF Dc Da Ns p.1 p.2.1 p.2.2 i) • EuclideanSpace.single i (1 : ℝ) := by
    ext p k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (hcoord i).smul contDiff_const

/-- `C^3` smoothness of `ennpeDiscreteG` in `(y, z, t)`. -/
theorem contDiff_ennpeDiscreteG (Ns : ℕ) :
    ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) ×
        EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
      ennpeDiscreteG Ns p.1 p.2.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) ×
        EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        ennpeDiscreteG Ns p.1 p.2.2) =
      fun p ↦ ennpeDiscreteGCLM Ns p.1 := by
    ext p l; rfl
  rw [heq]
  exact (ennpeDiscreteGCLM Ns).contDiff.comp contDiff_fst

/-- Open regularity domain of `(y, z, t)` on which every interior cell-edge conductivity
`D_c (C_l + C_{l+1}) / 2 + D_a (A_l + A_{l+1}) / 2` is nonzero. -/
def ennpeDiscreteDomain (Dc Da : ℝ) (Ns : ℕ) :
    Set (EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ) :=
  {p | ∀ l : Fin (Ns - 1),
    let e := finCongr (two_mul Ns)
    let C : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.castAdd Ns j))
    let A : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.natAdd Ns j))
    Dc * ((C ⟨l.1, by omega⟩ + C ⟨l.1 + 1, by omega⟩) / 2) +
      Da * ((A ⟨l.1, by omega⟩ + A ⟨l.1 + 1, by omega⟩) / 2) ≠ 0}

/-- Definitional formula for `ennpeDiscreteDomain`. -/
theorem ennpeDiscreteDomain_def (Dc Da : ℝ) (Ns : ℕ) :
    ennpeDiscreteDomain Dc Da Ns =
      {p | ∀ l : Fin (Ns - 1),
        let e := finCongr (two_mul Ns)
        let C : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.castAdd Ns j))
        let A : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.natAdd Ns j))
        Dc * ((C ⟨l.1, by omega⟩ + C ⟨l.1 + 1, by omega⟩) / 2) +
          Da * ((A ⟨l.1, by omega⟩ + A ⟨l.1 + 1, by omega⟩) / 2) ≠ 0} := rfl

@[simp, grind =] theorem mem_ennpeDiscreteDomain_iff (Dc Da : ℝ) (Ns : ℕ)
    (p : EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ) :
    p ∈ ennpeDiscreteDomain Dc Da Ns ↔
      ∀ l : Fin (Ns - 1),
        let e := finCongr (two_mul Ns)
        let C : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.castAdd Ns j))
        let A : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.natAdd Ns j))
        Dc * ((C ⟨l.1, by omega⟩ + C ⟨l.1 + 1, by omega⟩) / 2) +
          Da * ((A ⟨l.1, by omega⟩ + A ⟨l.1 + 1, by omega⟩) / 2) ≠ 0 := Iff.rfl

/-- `ennpeDiscreteDomain Dc Da Ns` is open. -/
theorem isOpen_ennpeDiscreteDomain (Dc Da : ℝ) (Ns : ℕ) :
    IsOpen (ennpeDiscreteDomain Dc Da Ns) := by
  let e := finCongr (two_mul Ns)
  let cond : Fin (Ns - 1) →
      (EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ) → ℝ :=
    fun l p ↦
      let C : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.castAdd Ns j))
      let A : Fin Ns → ℝ := fun j ↦ p.1 (e.symm (Fin.natAdd Ns j))
      Dc * ((C ⟨l.1, by omega⟩ + C ⟨l.1 + 1, by omega⟩) / 2) +
        Da * ((A ⟨l.1, by omega⟩ + A ⟨l.1 + 1, by omega⟩) / 2)
  have hcoord : ∀ k : Fin (2 * Ns), Continuous
      (fun p : EuclideanSpace ℝ (Fin (2 * Ns)) × EuclideanSpace ℝ (Fin (Ns - 1)) × ℝ ↦
        p.1 k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (2 * Ns)) k).continuous.comp continuous_fst
  have hcond : ∀ l : Fin (Ns - 1), Continuous (cond l) := fun l ↦
    (continuous_const.mul (((hcoord _).add (hcoord _)).div_const 2)).add
      (continuous_const.mul (((hcoord _).add (hcoord _)).div_const 2))
  have heq : ennpeDiscreteDomain Dc Da Ns =
      ⋂ l : Fin (Ns - 1), (cond l) ⁻¹' {x : ℝ | x ≠ 0} := by
    ext p
    simp only [mem_ennpeDiscreteDomain_iff, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [heq]
  exact isOpen_iInter_of_finite fun l ↦ isOpen_ne.preimage (hcond l)

/-- Open-domain `C^1` regularity of `index2ZDot` for the staggered-grid ENNPE DAE on
`ennpeDiscreteDomain Dc Da Ns`. -/
theorem contDiffOn_index2ZDot_ennpeDiscrete (Dc Da : ℝ) (Ns : ℕ) :
    ContDiffOn ℝ 1
      (fun p ↦ index2ZDot (ennpeDiscreteF Dc Da Ns) (ennpeDiscreteG Ns) p.1 p.2.1 p.2.2)
      (ennpeDiscreteDomain Dc Da Ns) :=
  contDiffOn_index2ZDot (isOpen_ennpeDiscreteDomain Dc Da Ns)
    (contDiff_ennpeDiscreteF Dc Da Ns).contDiffOn
    (contDiff_ennpeDiscreteG Ns).contDiffOn
    fun p hp ↦ isUnit_hessenberg_ennpeDiscrete Dc Da Ns p.1 p.2.1 p.2.2 hp

end DiscreteRegularity

/-! ### 6. Four-Way Inner-Product Integral Splitting (`paper_BIT.tex:1532`) -/

section FourWaySplit

/-- Extraction of the `m`-th contiguous block of size `K` (`m ∈ {0, 1, 2, 3}`) from a vector in
`ℝ^{4 K}`. -/
noncomputable def ennpeQuarterBlock (K : ℕ) (m : Fin 4)
    (u : EuclideanSpace ℝ (Fin (4 * K))) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k : Fin K ↦ u ⟨m.1 * K + k.1, by nlinarith [m.isLt, k.isLt]⟩)

/-- Definitional formula for `ennpeQuarterBlock`. -/
theorem ennpeQuarterBlock_def (K : ℕ) (m : Fin 4) (u : EuclideanSpace ℝ (Fin (4 * K))) :
    ennpeQuarterBlock K m u =
      WithLp.toLp 2 (fun k : Fin K ↦ u ⟨m.1 * K + k.1, by nlinarith [m.isLt, k.isLt]⟩) := rfl

@[simp, grind =] theorem ennpeQuarterBlock_apply (K : ℕ) (m : Fin 4)
    (u : EuclideanSpace ℝ (Fin (4 * K))) (k : Fin K) :
    ennpeQuarterBlock K m u k = u ⟨m.1 * K + k.1, by nlinarith [m.isLt, k.isLt]⟩ := rfl

private def finFourProdEquiv (K : ℕ) : Fin 4 × Fin K ≃ Fin (4 * K) where
  toFun p := ⟨p.1.1 * K + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun i :=
    (⟨i.1 / K, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
     ⟨i.1 % K, Nat.mod_lt i.1 (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩)
  left_inv p := by
    have hk : 0 < K := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 p.2)
    have hdiv := Nat.mul_add_div hk p.1.1 p.2.1
    have hmod := Nat.mul_add_mod K p.1.1 p.2.1
    rw [Nat.div_eq_of_lt p.2.isLt, add_zero] at hdiv
    rw [Nat.mod_eq_of_lt p.2.isLt] at hmod
    rw [mul_comm K p.1.1] at hdiv hmod
    ext <;> dsimp
    · exact hdiv
    · exact hmod
  right_inv i := by
    have hdm := Nat.div_add_mod i.1 K
    ext; dsimp; linarith

private theorem inner_four_way_split (K : ℕ) (u v : EuclideanSpace ℝ (Fin (4 * K))) :
    inner ℝ u v =
      inner ℝ (ennpeQuarterBlock K 0 u) (ennpeQuarterBlock K 0 v) +
      inner ℝ (ennpeQuarterBlock K 1 u) (ennpeQuarterBlock K 1 v) +
      inner ℝ (ennpeQuarterBlock K 2 u) (ennpeQuarterBlock K 2 v) +
      inner ℝ (ennpeQuarterBlock K 3 u) (ennpeQuarterBlock K 3 v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ennpeQuarterBlock_apply]
  rw [← Equiv.sum_comp (finFourProdEquiv K), Fintype.sum_prod_type, Fin.sum_univ_four]
  rfl

/-- Four-way splitting of the cumulative `L^2([0, T]; ℝ^{4 K})` inner product
`\langle \phi^{(y)}, r \rangle = I_1 + I_2 + I_3 + I_4` (`paper_BIT.tex:1532`) into four blocks of
size `K`. -/
theorem ennpe_integral_four_way_split (T : ℝ) (K : ℕ)
    (φ r : ℝ → EuclideanSpace ℝ (Fin (4 * K)))
    (hint : ∀ m : Fin 4, IntervalIntegrable
      (fun t ↦ inner ℝ (ennpeQuarterBlock K m (φ t)) (ennpeQuarterBlock K m (r t))) volume 0 T) :
    l2TimeInner 0 T φ r =
      l2TimeInner 0 T (fun t ↦ ennpeQuarterBlock K 0 (φ t))
        (fun t ↦ ennpeQuarterBlock K 0 (r t)) +
      l2TimeInner 0 T (fun t ↦ ennpeQuarterBlock K 1 (φ t))
        (fun t ↦ ennpeQuarterBlock K 1 (r t)) +
      l2TimeInner 0 T (fun t ↦ ennpeQuarterBlock K 2 (φ t))
        (fun t ↦ ennpeQuarterBlock K 2 (r t)) +
      l2TimeInner 0 T (fun t ↦ ennpeQuarterBlock K 3 (φ t))
        (fun t ↦ ennpeQuarterBlock K 3 (r t)) := by
  simp only [l2TimeInner_def, inner_four_way_split]
  have h01 := intervalIntegral.integral_add (hint 0) (hint 1)
  have h012 := intervalIntegral.integral_add ((hint 0).add (hint 1)) (hint 2)
  have h0123 := intervalIntegral.integral_add (((hint 0).add (hint 1)).add (hint 2)) (hint 3)
  linarith

end FourWaySplit

/-! ### 7. Section 6.3.1 Terminal QoI Weights and Error Splitting (`paper_BIT.tex:1522–1541`) -/

section QoIWeights

/-- Differential terminal QoI weight vector `\zeta^y = [\mathbf{1}^{N_s}, \mathbf{1}^{N_s}]^T`
on `ℝ^{2 N_s}` (`paper_BIT.tex:1522`). -/
noncomputable def ennpeZetaDiffAll (Ns : ℕ) : EuclideanSpace ℝ (Fin (2 * Ns)) :=
  WithLp.toLp 2 (fun _ : Fin (2 * Ns) ↦ (1 : ℝ))

/-- Definitional formula for `ennpeZetaDiffAll`. -/
theorem ennpeZetaDiffAll_def (Ns : ℕ) :
    ennpeZetaDiffAll Ns = WithLp.toLp 2 (fun _ : Fin (2 * Ns) ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem ennpeZetaDiffAll_apply (Ns : ℕ) (i : Fin (2 * Ns)) :
    ennpeZetaDiffAll Ns i = 1 := rfl

/-- Algebraic terminal QoI weight vector `\zeta^z = [\mathbf{1}^{N_s - 1}]^T` on
`ℝ^{N_s - 1}` (`paper_BIT.tex:1523`). -/
noncomputable def ennpeZetaAlgAll (Ns : ℕ) : EuclideanSpace ℝ (Fin (Ns - 1)) :=
  WithLp.toLp 2 (fun _ : Fin (Ns - 1) ↦ (1 : ℝ))

/-- Definitional formula for `ennpeZetaAlgAll`. -/
theorem ennpeZetaAlgAll_def (Ns : ℕ) :
    ennpeZetaAlgAll Ns = WithLp.toLp 2 (fun _ : Fin (Ns - 1) ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem ennpeZetaAlgAll_apply (Ns : ℕ) (l : Fin (Ns - 1)) :
    ennpeZetaAlgAll Ns l = 1 := rfl

/-- Negative-error-isolating terminal QoI weight vector
`\zeta_{-}^y = [\mathbf{1}^K, \mathbf{0}^K, \mathbf{1}^K, \mathbf{0}^K]^T` on `ℝ^{4 K}`
(`paper_BIT.tex:1538`). -/
noncomputable def ennpeZetaMinus (K : ℕ) : EuclideanSpace ℝ (Fin (4 * K)) :=
  WithLp.toLp 2 (fun i : Fin (4 * K) ↦ if (i.1 / K) % 2 = 0 then (1 : ℝ) else 0)

/-- Definitional formula for `ennpeZetaMinus`. -/
theorem ennpeZetaMinus_def (K : ℕ) :
    ennpeZetaMinus K =
      WithLp.toLp 2 (fun i : Fin (4 * K) ↦ if (i.1 / K) % 2 = 0 then (1 : ℝ) else 0) := rfl

@[simp, grind =] theorem ennpeZetaMinus_apply (K : ℕ) (i : Fin (4 * K)) :
    ennpeZetaMinus K i = if (i.1 / K) % 2 = 0 then (1 : ℝ) else 0 := rfl

/-- Positive-error-isolating terminal QoI weight vector
`\zeta_{+}^y = [\mathbf{0}^K, \mathbf{1}^K, \mathbf{0}^K, \mathbf{1}^K]^T` on `ℝ^{4 K}`
(`paper_BIT.tex:1541`). -/
noncomputable def ennpeZetaPlus (K : ℕ) : EuclideanSpace ℝ (Fin (4 * K)) :=
  WithLp.toLp 2 (fun i : Fin (4 * K) ↦ if (i.1 / K) % 2 = 0 then (0 : ℝ) else 1)

/-- Definitional formula for `ennpeZetaPlus`. -/
theorem ennpeZetaPlus_def (K : ℕ) :
    ennpeZetaPlus K =
      WithLp.toLp 2 (fun i : Fin (4 * K) ↦ if (i.1 / K) % 2 = 0 then (0 : ℝ) else 1) := rfl

@[simp, grind =] theorem ennpeZetaPlus_apply (K : ℕ) (i : Fin (4 * K)) :
    ennpeZetaPlus K i = if (i.1 / K) % 2 = 0 then (0 : ℝ) else 1 := rfl

/-- Quarter-block characterization of `ennpeZetaMinus`: blocks `0` and `2` are all ones, and
blocks `1` and `3` are zero. -/
theorem ennpeQuarterBlock_ennpeZetaMinus (K : ℕ) (m : Fin 4) :
    ennpeQuarterBlock K m (ennpeZetaMinus K) =
      match m with
      | 0 => WithLp.toLp 2 (fun _ : Fin K ↦ (1 : ℝ))
      | 1 => 0
      | 2 => WithLp.toLp 2 (fun _ : Fin K ↦ (1 : ℝ))
      | 3 => 0 := by
  ext k
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k)
  have hdiv : (m.1 * K + k.1) / K = m.1 := by
    rw [mul_comm m.1 K, Nat.mul_add_div hk, Nat.div_eq_of_lt k.isLt, add_zero]
  rw [ennpeQuarterBlock_apply, ennpeZetaMinus_apply, hdiv]
  fin_cases m <;> rfl

/-- Quarter-block characterization of `ennpeZetaPlus`: blocks `0` and `2` are zero, and blocks
`1` and `3` are all ones. -/
theorem ennpeQuarterBlock_ennpeZetaPlus (K : ℕ) (m : Fin 4) :
    ennpeQuarterBlock K m (ennpeZetaPlus K) =
      match m with
      | 0 => 0
      | 1 => WithLp.toLp 2 (fun _ : Fin K ↦ (1 : ℝ))
      | 2 => 0
      | 3 => WithLp.toLp 2 (fun _ : Fin K ↦ (1 : ℝ)) := by
  ext k
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k)
  have hdiv : (m.1 * K + k.1) / K = m.1 := by
    rw [mul_comm m.1 K, Nat.mul_add_div hk, Nat.div_eq_of_lt k.isLt, add_zero]
  rw [ennpeQuarterBlock_apply, ennpeZetaPlus_apply, hdiv]
  fin_cases m <;> rfl

/-- Partition of the uniform differential terminal weight into negative- and positive-error
isolating weights: `\zeta_{-}^y + \zeta_{+}^y = [\mathbf{1}^{2 K}, \mathbf{1}^{2 K}]^T`. -/
theorem ennpeZetaMinus_add_ennpeZetaPlus (K : ℕ) :
    ennpeZetaMinus K + ennpeZetaPlus K =
      WithLp.toLp 2 (fun i : Fin (4 * K) ↦
        ennpeZetaDiffAll (2 * K) ((finCongr (show 4 * K = 2 * (2 * K) by ring)) i)) := by
  ext i
  simp only [PiLp.add_apply, ennpeZetaMinus_apply, ennpeZetaPlus_apply, ennpeZetaDiffAll_apply]
  split_ifs <;> norm_num

/-- Coordinatewise form of `ennpeZetaMinus_add_ennpeZetaPlus` equating
`ennpeZetaMinus K + ennpeZetaPlus K` with `ennpeZetaDiffAll (2 * K)` via `finCongr`. -/
theorem ennpeZetaMinus_add_ennpeZetaPlus_apply (K : ℕ) (i : Fin (4 * K)) :
    (ennpeZetaMinus K + ennpeZetaPlus K) i =
      ennpeZetaDiffAll (2 * K) ((finCongr (show 4 * K = 2 * (2 * K) by ring)) i) := by
  rw [ennpeZetaMinus_add_ennpeZetaPlus]

/-- Exact splitting of the uniform-weight terminal QoI error into its negative- and
positive-error isolating parts (`paper_BIT.tex:1537–1541`). -/
theorem qoiTerminalError_ennpeZeta_split {m : ℕ} (T : ℝ) (K : ℕ)
    (y Y : ℝ → EuclideanSpace ℝ (Fin (4 * K))) (z Z : ℝ → EuclideanSpace ℝ (Fin m)) :
    qoiTerminalError T (WithLp.toLp 2 fun _ ↦ 1) 0 y Y z Z =
      qoiTerminalError T (ennpeZetaMinus K) 0 y Y z Z +
        qoiTerminalError T (ennpeZetaPlus K) 0 y Y z Z := by
  have hsum : ennpeZetaMinus K + ennpeZetaPlus K =
      (WithLp.toLp 2 (fun _ : Fin (4 * K) ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin (4 * K))) := by
    ext i
    simp only [PiLp.add_apply, ennpeZetaMinus_apply, ennpeZetaPlus_apply]
    split_ifs <;> norm_num
  rw [← hsum]
  exact qoiTerminalError_add_left T (ennpeZetaMinus K) (ennpeZetaPlus K) 0 y Y z Z

end QoIWeights

end Papers.arxiv_2507_03712

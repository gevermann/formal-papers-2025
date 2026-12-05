module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang and Matthias Ehrhardt,
"A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications", arXiv:2510.03420 (v1), https://arxiv.org/abs/2510.03420.
Original paper copyright (c) 2025 Manh Tuan Hoang and Matthias Ehrhardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_03420.DenominatorFamilies

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Method-of-Lines Positivity and Generalized NSFD Schemes for Parabolic PDEs

This module formalizes Section 5 of Manh Tuan Hoang and Matthias Ehrhardt, *A Generalized
Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical Systems with
Applications* (`arXiv:2510.03420v1`), developing positivity theory and second-order
positivity-preserving space-time discretizations for one-dimensional quasilinear
convection–diffusion–reaction equations:

1. **Continuous PDE and parabolic minimum principle**: classical solutions
   `Papers.arxiv_2510_03420.IsClassicalConvDiffReactSol` on `[a, b] × [0, T]`, nonnegativity via
   the exponential minimum-principle barrier (`convDiffReact_nonneg_of_classicalSol`,
   `convDiffReact_nonneg_of_nonneg_diffusion`, `convDiffReact_nonneg_of_contDiff_reaction`), and a
   strictly positive benchmark solution (`exists_positive_convDiffReactSol`).
2. **Method-of-lines (MOL) semi-discretization**: grid step `molGridStep`, interior nodes
   `molInteriorNode`, neighbor lookups `molLeftNeighbor` and `molRightNeighbor`, semi-discrete
   vector field `molRHS`, boundary evaluation `molRHS_apply_of_eq_zero`, boundary convection
   discrepancy `mol_printed_boundary_convection_discrepancy`, inward-pointing property
   `isBoundaryInward_molRHS`, and orthant invariance `mol_mem_nonnegOrthant`.
3. **Canonical reaction–diffusion–convection models**: FitzHugh–Nagumo (`fitzhughNagumoReaction`),
   KPP (`kppReaction`), Fisher–Kolmogorov (`fisherKolmogorovReaction`), Fisher (`fisherReaction`),
   and convective Burgers–Fisher (`convectiveFisherReaction`), proving vanishing at `0`,
   `ContDiff ℝ 1`, continuous PDE nonnegativity, and MOL boundary inwardness for all five models.
4. **MOL production–destruction decomposition and space-time generalized NSFD**: `molProdDest`
   (including the diagonal diffusion destruction term `+ 2 * D_+(u_i) / Δx^2`), agreement with
   `molRHS` on `ℝ × interior (ODE.nonnegOrthant (Fin (M - 1)))` (`molProdDest_rhs_eq`), the linear
   heat counterexample `mol_printed_G_missing_diffusion_diag`, unconditional positivity plus
   `O(h^3)` temporal local truncation error (`molGenNSFD_positivity_and_order_two`,
   `molGenNSFD_polyDenom_positivity_and_order_two`), and a positive convective Burgers–Fisher
   joint witness (`molGenNSFD_positive_witness`).

## Main declarations

- `Papers.arxiv_2510_03420.IsClassicalConvDiffReactSol`,
  `Papers.arxiv_2510_03420.convDiffReact_nonneg_of_classicalSol`,
  `Papers.arxiv_2510_03420.convDiffReact_nonneg_of_nonneg_diffusion`,
  `Papers.arxiv_2510_03420.convDiffReact_nonneg_of_contDiff_reaction`,
  `Papers.arxiv_2510_03420.exists_positive_convDiffReactSol`.
- `Papers.arxiv_2510_03420.molGridStep`, `Papers.arxiv_2510_03420.molInteriorNode`,
  `Papers.arxiv_2510_03420.molLeftNeighbor`, `Papers.arxiv_2510_03420.molRightNeighbor`,
  `Papers.arxiv_2510_03420.molRHS`, `Papers.arxiv_2510_03420.molRHS_apply_of_eq_zero`,
  `Papers.arxiv_2510_03420.mol_printed_boundary_convection_discrepancy`,
  `Papers.arxiv_2510_03420.isBoundaryInward_molRHS`,
  `Papers.arxiv_2510_03420.mol_mem_nonnegOrthant_of_init_mem`,
  `Papers.arxiv_2510_03420.mol_mem_nonnegOrthant`.
- `Papers.arxiv_2510_03420.fitzhughNagumoReaction`,
  `Papers.arxiv_2510_03420.fitzhughNagumo_pde_nonneg`,
  `Papers.arxiv_2510_03420.isBoundaryInward_fitzhughNagumo_mol`,
  `Papers.arxiv_2510_03420.kppReaction`, `Papers.arxiv_2510_03420.kpp_pde_nonneg`,
  `Papers.arxiv_2510_03420.isBoundaryInward_kpp_mol`,
  `Papers.arxiv_2510_03420.fisherKolmogorovReaction`,
  `Papers.arxiv_2510_03420.contDiff_one_fisherKolmogorovReaction`,
  `Papers.arxiv_2510_03420.fisherKolmogorov_pde_nonneg`,
  `Papers.arxiv_2510_03420.isBoundaryInward_fisherKolmogorov_mol`,
  `Papers.arxiv_2510_03420.fisherReaction`, `Papers.arxiv_2510_03420.fisher_pde_nonneg`,
  `Papers.arxiv_2510_03420.isBoundaryInward_fisher_mol`,
  `Papers.arxiv_2510_03420.convectiveFisherReaction`,
  `Papers.arxiv_2510_03420.convectiveFisher_pde_nonneg`,
  `Papers.arxiv_2510_03420.isBoundaryInward_convectiveFisher_mol`.
- `Papers.arxiv_2510_03420.molProdDest`, `Papers.arxiv_2510_03420.molProdDest_rhs_eq`,
  `Papers.arxiv_2510_03420.mol_printed_G_missing_diffusion_diag`,
  `Papers.arxiv_2510_03420.molGenNSFD_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.molGenNSFD_polyDenom_positivity_and_order_two`,
  `Papers.arxiv_2510_03420.molGenNSFD_positive_witness`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Section 5:
  - `\eqref{eq:PDE1}`–`\eqref{eq:PDE3}`, `\label{Theorem4}`: `IsClassicalConvDiffReactSol`,
    `convDiffReact_nonneg_of_classicalSol`, `convDiffReact_nonneg_of_nonneg_diffusion`,
    `convDiffReact_nonneg_of_contDiff_reaction`, `exists_positive_convDiffReactSol`.
  - `\eqref{eq:PDE4}`–`\eqref{eq:PDE5}` and lines 895–902: `molGridStep`, `molInteriorNode`,
    `molLeftNeighbor`, `molRightNeighbor`, `molRHS`, `molRHS_apply_of_eq_zero`,
    `isBoundaryInward_molRHS`, `mol_mem_nonnegOrthant`.
  - `\eqref{eq:PDE6}`–`\eqref{eq:PDE10}` (lines 911–941): `fitzhughNagumoReaction`, `kppReaction`,
    `fisherKolmogorovReaction`, `fisherReaction`, `convectiveFisherReaction`, and their PDE/MOL
    positivity theorems.
  - `\eqref{eq:PDE11}`–`\eqref{eq:PDE12}` and lines 965–979: `molProdDest`, `molProdDest_rhs_eq`,
    `molGenNSFD_positivity_and_order_two`, `molGenNSFD_polyDenom_positivity_and_order_two`.

## Formalization notes

- In `\label{Theorem4}` (`arXiv:2510.03420v1`, p. 13, lines 858–906), continuous PDE nonnegativity
  is argued via convergence of the method-of-lines discretization under $C(0), D(0), f(0) \ge 0$.
  Here continuous PDE nonnegativity is proved directly under standard Lean axioms under
  parabolicity $D(w) \ge 0$ ($w < 0$) and local Lipschitz regularity of $f$ on $(-\infty, 0]$,
  while MOL boundary-inwardness holds under $C(0), D(0), f(0) \ge 0$ (`isBoundaryInward_molRHS`);
  line 897 also omits $/ \Delta x$ on $C(0) u_{i-1}$ (`molRHS_apply_of_eq_zero`,
  `mol_printed_boundary_convection_discrepancy`).
- Following `\eqref{eq:PDE12}` (`arXiv:2510.03420v1`, p. 14, line 969), $G_i(u)$ omits the diagonal
  diffusion term $+ 2 D_+(u_i) / \Delta x^2$ paired with $+ D_-(u_i) \cdot 2 u_i / \Delta x^2$ in
  $F_i(u)$ (line 967); `mol_printed_G_missing_diffusion_diag` exhibits $0 \ne -8$ on the linear
  heat equation ($M = 2$), and `molProdDest` includes $+ 2 D_+(u_i) / \Delta x^2$.
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff NNReal Topology

namespace Papers.arxiv_2510_03420

/-! ## 1. Quasilinear Convection–Diffusion–Reaction PDE and Parabolic Minimum Principle -/

section ContinuousPDE

/-- `IsClassicalConvDiffReactSol C D f a b T aBC bBC u₀ u` states that `u : ℝ → ℝ → ℝ` is a
classical solution on `[a, b] × [0, T]` (`a < b`, `0 ≤ T`) of the one-dimensional quasilinear
convection–diffusion–reaction initial-boundary value problem
`∂_t u + C(u) ∂_x u = D(u) ∂_{xx} u + f(u)` with lateral boundary conditions
`u(a, t) = aBC(t)`, `u(b, t) = bBC(t)` for `t ∈ [0, T]` and initial condition `u(x, 0) = u₀(x)`
for `x ∈ [a, b]`. -/
def IsClassicalConvDiffReactSol (C D f : ℝ → ℝ) (a b T : ℝ) (aBC bBC u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  (a < b ∧ 0 ≤ T) ∧
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc 0 T) ∧
    ((∀ t ∈ Icc 0 T, u a t = aBC t ∧ u b t = bBC t) ∧ (∀ x ∈ Icc a b, u x 0 = u₀ x)) ∧
    ∀ x ∈ Ioo a b, ∀ t ∈ Ioc 0 T,
      (∀ᶠ ξ in 𝓝 x, HasDerivAt (fun z ↦ u z t) (deriv (fun z ↦ u z t) ξ) ξ) ∧
      HasDerivAt (deriv (fun z ↦ u z t)) (iteratedDeriv 2 (fun z ↦ u z t) x) x ∧
      HasDerivWithinAt (fun τ ↦ u x τ)
        (D (u x t) * iteratedDeriv 2 (fun z ↦ u z t) x -
          C (u x t) * deriv (fun z ↦ u z t) x + f (u x t))
        (Icc 0 T) t

/-- Defining equality for `Papers.arxiv_2510_03420.IsClassicalConvDiffReactSol`. -/
theorem isClassicalConvDiffReactSol_def (C D f : ℝ → ℝ) (a b T : ℝ) (aBC bBC u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsClassicalConvDiffReactSol C D f a b T aBC bBC u₀ u =
      ((a < b ∧ 0 ≤ T) ∧
        ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc 0 T) ∧
        ((∀ t ∈ Icc 0 T, u a t = aBC t ∧ u b t = bBC t) ∧ (∀ x ∈ Icc a b, u x 0 = u₀ x)) ∧
        ∀ x ∈ Ioo a b, ∀ t ∈ Ioc 0 T,
          (∀ᶠ ξ in 𝓝 x, HasDerivAt (fun z ↦ u z t) (deriv (fun z ↦ u z t) ξ) ξ) ∧
          HasDerivAt (deriv (fun z ↦ u z t)) (iteratedDeriv 2 (fun z ↦ u z t) x) x ∧
          HasDerivWithinAt (fun τ ↦ u x τ)
            (D (u x t) * iteratedDeriv 2 (fun z ↦ u z t) x -
              C (u x t) * deriv (fun z ↦ u z t) x + f (u x t))
            (Icc 0 T) t) := rfl

@[simp, grind =]
theorem isClassicalConvDiffReactSol_iff {C D f : ℝ → ℝ} {a b T : ℝ} {aBC bBC u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} :
    IsClassicalConvDiffReactSol C D f a b T aBC bBC u₀ u ↔
      (a < b ∧ 0 ≤ T) ∧
        ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc 0 T) ∧
        ((∀ t ∈ Icc 0 T, u a t = aBC t ∧ u b t = bBC t) ∧ (∀ x ∈ Icc a b, u x 0 = u₀ x)) ∧
        ∀ x ∈ Ioo a b, ∀ t ∈ Ioc 0 T,
          (∀ᶠ ξ in 𝓝 x, HasDerivAt (fun z ↦ u z t) (deriv (fun z ↦ u z t) ξ) ξ) ∧
          HasDerivAt (deriv (fun z ↦ u z t)) (iteratedDeriv 2 (fun z ↦ u z t) x) x ∧
          HasDerivWithinAt (fun τ ↦ u x τ)
            (D (u x t) * iteratedDeriv 2 (fun z ↦ u z t) x -
              C (u x t) * deriv (fun z ↦ u z t) x + f (u x t))
            (Icc 0 T) t := Iff.rfl

/-- **Parabolic nonnegativity principle for classical convection–diffusion–reaction solutions**:
if `u` is a classical solution on `[a, b] × [0, T]`, `D(w) ≥ 0` for `w < 0`, `f` is `L`-Lipschitz
on `(-∞, 0]` with `f(0) ≥ 0`, and the boundary and initial data `aBC`, `bBC`, `u₀` are nonnegative,
then `0 ≤ u x t` for all `(x, t) ∈ [a, b] × [0, T]`. -/
theorem convDiffReact_nonneg_of_classicalSol {C D f : ℝ → ℝ} {L : ℝ≥0} {a b T : ℝ}
    {aBC bBC u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSol : IsClassicalConvDiffReactSol C D f a b T aBC bBC u₀ u)
    (hD : ∀ w < 0, 0 ≤ D w) (hLip : LipschitzOnWith L f (Iic 0)) (hf0 : 0 ≤ f 0)
    (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t) (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t := by
  obtain ⟨-, hu_cont, ⟨hu_bc, hu_ic⟩, hu_pde⟩ := hSol
  intro x₁ hx₁ t₁ ht₁; by_contra hneg; push Not at hneg
  let μ : ℝ := (L : ℝ) + 1
  let V : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-μ * p.2) * Function.uncurry u p
  have hV_cont : ContinuousOn V (Icc a b ×ˢ Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul hu_cont
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀, ht₀⟩, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(x₁, t₁), hx₁, ht₁⟩ hV_cont
  have hV₀_neg : V (x₀, t₀) < 0 := (hmin ⟨hx₁, ht₁⟩ : V (x₀, t₀) ≤ V (x₁, t₁)).trans_lt
    (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)
  have hu₀_neg : u x₀ t₀ < 0 := by
    by_contra hge; push Not at hge
    linarith [show 0 ≤ V (x₀, t₀) from mul_nonneg (Real.exp_pos _).le hge]
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with rfl | hpos
    · linarith [hu_ic x₀ hx₀, hIC x₀ hx₀]
    · exact hpos
  have hx₀_gt : a < x₀ := by
    rcases eq_or_lt_of_le hx₀.1 with rfl | hgt
    · linarith [(hu_bc t₀ ht₀).1, (hBC t₀ ht₀).1]
    · exact hgt
  have hx₀_lt : x₀ < b := by
    rcases eq_or_lt_of_le hx₀.2 with rfl | hlt
    · linarith [(hu_bc t₀ ht₀).2, (hBC t₀ ht₀).2]
    · exact hlt
  obtain ⟨hu_x, hu_xx, hu_t⟩ := hu_pde x₀ ⟨hx₀_gt, hx₀_lt⟩ t₀ ⟨ht₀_pos, ht₀.2⟩
  have hloc_min_x : IsLocalMin (fun z ↦ u z t₀) x₀ := by
    filter_upwards [Icc_mem_nhds hx₀_gt hx₀_lt] with z hz
    exact le_of_mul_le_mul_left (hmin ⟨hz, ht₀⟩ : V (x₀, t₀) ≤ V (z, t₀)) (Real.exp_pos _)
  obtain ⟨hux_zero, huxx_nonneg⟩ :=
    ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin hloc_min_x hu_x hu_xx
  let ut₀ : ℝ := D (u x₀ t₀) * iteratedDeriv 2 (fun z ↦ u z t₀) x₀ -
    C (u x₀ t₀) * deriv (fun z ↦ u z t₀) x₀ + f (u x₀ t₀)
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-μ * τ) * u x₀ τ
  let g'₀ : ℝ := Real.exp (-μ * t₀) * (-μ * u x₀ t₀ + ut₀)
  have hexp_d : HasDerivWithinAt (fun τ ↦ Real.exp (-μ * τ))
      (Real.exp (-μ * t₀) * (-μ)) (Icc 0 T) t₀ := by
    simpa only [mul_one] using (((hasDerivAt_id' t₀).const_mul (-μ)).exp).hasDerivWithinAt
  have hg_Iio : HasDerivWithinAt g g'₀ (Iio t₀) t₀ :=
    (by convert hexp_d.mul hu_t using 1; dsimp only [g'₀]; ring :
      HasDerivWithinAt g g'₀ (Icc 0 T) t₀).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans ht₀.2⟩)
  have htend_slope : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 g'₀) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hg_Iio
    rwa [show Iio t₀ \ {t₀} = Iio t₀ by ext τ; simp [lt_iff_le_and_ne]] at hs
  have hslope_nonpos : ∀ᶠ τ in 𝓝[<] t₀, slope g t₀ τ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ
    rw [slope_def_field]
    have hg_le : V (x₀, t₀) ≤ V (x₀, τ) := hmin ⟨hx₀, hτ.1.le, hτ.2.le.trans ht₀.2⟩
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hg_le) (sub_nonpos.mpr hτ.2.le)
  have hg'₀_nonpos : g'₀ ≤ 0 := le_of_tendsto htend_slope hslope_nonpos
  have hut_upper : ut₀ ≤ μ * u x₀ t₀ := by
    have hneg_prod : -μ * u x₀ t₀ + ut₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      linarith [show 0 < g'₀ from mul_pos (Real.exp_pos _) hpos]
    linarith
  have hf_lip_est : |f (u x₀ t₀) - f 0| ≤ (L : ℝ) * |u x₀ t₀ - 0| := by
    simpa only [Real.dist_eq] using
      hLip.dist_le_mul (u x₀ t₀) (mem_Iic.mpr hu₀_neg.le) 0 (mem_Iic.mpr le_rfl)
  rw [sub_zero, abs_of_neg hu₀_neg] at hf_lip_est
  have hf_lower : (L : ℝ) * u x₀ t₀ ≤ f (u x₀ t₀) := by linarith [(abs_le.mp hf_lip_est).1]
  have hD_nonneg := mul_nonneg (hD (u x₀ t₀) hu₀_neg) huxx_nonneg
  have hut_lower : (L : ℝ) * u x₀ t₀ ≤ ut₀ := by
    dsimp only [ut₀]; rw [hux_zero, mul_zero, sub_zero]; linarith
  have hμ_def : μ * u x₀ t₀ = (L : ℝ) * u x₀ t₀ + u x₀ t₀ := by dsimp only [μ]; ring
  linarith

/-- Immediate specialization of `convDiffReact_nonneg_of_classicalSol` when `D` is globally
nonnegative on `ℝ`. -/
theorem convDiffReact_nonneg_of_nonneg_diffusion {C D f aBC bBC u₀ : ℝ → ℝ} {L : ℝ≥0} {a b T : ℝ}
    {u : ℝ → ℝ → ℝ} (hSol : IsClassicalConvDiffReactSol C D f a b T aBC bBC u₀ u)
    (hD : ∀ w, 0 ≤ D w) (hLip : LipschitzOnWith L f (Iic 0)) (hf0 : 0 ≤ f 0)
    (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t) (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t :=
  convDiffReact_nonneg_of_classicalSol hSol (fun w _ ↦ hD w) hLip hf0 hBC hIC

/-- **Parabolic nonnegativity under a `C^1` reaction term**: if `u` is a classical solution on
`[a, b] × [0, T]`, `D(w) ≥ 0` for all `w`, `ContDiff ℝ 1 f` with `0 ≤ f 0`, and the boundary and
initial data are nonnegative, then `0 ≤ u x t` on `[a, b] × [0, T]` without any global Lipschitz
assumption on `f`. -/
theorem convDiffReact_nonneg_of_contDiff_reaction {C D f aBC bBC u₀ : ℝ → ℝ} {a b T : ℝ}
    {u : ℝ → ℝ → ℝ} (hSol : IsClassicalConvDiffReactSol C D f a b T aBC bBC u₀ u)
    (hD : ∀ w, 0 ≤ D w) (hf : ContDiff ℝ 1 f) (hf0 : 0 ≤ f 0)
    (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t) (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hSol.2.1
  let m : ℝ := -max B 1
  have hm_neg : m < 0 := by dsimp only [m]; linarith [le_max_right B 1]
  have hm_le_u : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, m ≤ u x t := fun x hx t ht ↦ by
    have hnorm := hB (x, t) ⟨hx, ht⟩
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at hnorm
    dsimp only [m]; linarith [(abs_le.mp (hnorm.trans (le_max_left B 1))).1]
  let fClamp : ℝ → ℝ := fun w ↦ f (max w m)
  have hSol_clamp : IsClassicalConvDiffReactSol C D fClamp a b T aBC bBC u₀ u := by
    refine ⟨hSol.1, hSol.2.1, hSol.2.2.1, fun x hx t ht ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hSol.2.2.2 x hx t ht
    have hmax_eq : fClamp (u x t) = f (u x t) := by
      dsimp only [fClamp]
      rw [max_eq_left (hm_le_u x (Ioo_subset_Icc_self hx) t (Ioc_subset_Icc_self ht))]
    exact ⟨h1, h2, hmax_eq ▸ h3⟩
  obtain ⟨Kf, hKf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn (s := Icc m 0)
  let L : ℝ≥0 := Real.toNNReal Kf
  have hf_lip_Icc : ∀ w₁ ∈ Icc m 0, ∀ w₂ ∈ Icc m 0,
      |f w₁ - f w₂| ≤ (L : ℝ) * |w₁ - w₂| := fun w₁ hw₁ w₂ hw₂ ↦ by
    have hm := (convex_Icc m 0).norm_image_sub_le_of_norm_deriv_le (C := max Kf 0)
      (fun z _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
      (fun z hz ↦ (hKf z hz).trans (le_max_left Kf 0)) hw₂ hw₁
    simpa only [L, Real.coe_toNNReal', Real.norm_eq_abs] using hm
  have hLip_clamp : LipschitzOnWith L fClamp (Iic 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact (hf_lip_Icc _ ⟨le_max_right _ _, max_le (mem_Iic.mp hw₁) hm_neg.le⟩
      _ ⟨le_max_right _ _, max_le (mem_Iic.mp hw₂) hm_neg.le⟩).trans
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs w₁ w₂ m) L.coe_nonneg)
  have hfClamp0 : 0 ≤ fClamp 0 := by dsimp only [fClamp]; rw [max_eq_left hm_neg.le]; exact hf0
  exact convDiffReact_nonneg_of_nonneg_diffusion hSol_clamp hD hLip_clamp hfClamp0 hBC hIC

/-- **Non-vacuity benchmark for `IsClassicalConvDiffReactSol`**: the polynomial profile
`u(x, t) = x^2 + 2 t + 1` is a strictly positive classical solution (`1 ≤ u x t`) of the heat
equation `∂_t u = ∂_{xx} u` (`C = 0`, `D = 1`, `f = 0`) on `[0, 1] × [0, 1]` satisfying every
hypothesis of `convDiffReact_nonneg_of_contDiff_reaction`. -/
theorem exists_positive_convDiffReactSol :
    ∃ (aBC bBC u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      IsClassicalConvDiffReactSol (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) 0 1 1 aBC bBC u₀ u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < aBC t ∧ 0 < bBC t) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 < u₀ x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ u x t) := by
  refine ⟨fun t ↦ 2 * t + 1, fun t ↦ 2 * t + 2, fun x ↦ x ^ 2 + 1,
    fun x t ↦ x ^ 2 + 2 * t + 1, ?_, fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.1]⟩,
    fun _ _ ↦ by positivity, fun x _ _ ht ↦ by nlinarith [sq_nonneg x, ht.1]⟩
  refine ⟨⟨zero_lt_one, zero_le_one⟩, (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      p.1 ^ 2 + 2 * p.2 + 1).continuousOn, ⟨fun _ _ ↦ ⟨by ring, by ring⟩, fun _ _ ↦ by ring⟩,
    fun x _ t _ ↦ ?_⟩
  have hdx : ∀ ξ : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2 + 2 * t + 1) (2 * ξ) ξ := fun ξ ↦ by
    convert ((hasDerivAt_pow 2 ξ).add_const (2 * t)).add_const 1 using 1; ring
  have hderiv_eq : deriv (fun z : ℝ ↦ z ^ 2 + 2 * t + 1) = fun ξ ↦ 2 * ξ :=
    funext fun ξ ↦ (hdx ξ).deriv
  have hdxx : HasDerivAt (fun ξ : ℝ ↦ 2 * ξ) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hiter2 : iteratedDeriv 2 (fun z : ℝ ↦ z ^ 2 + 2 * t + 1) x = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
    exact hdxx.deriv
  refine ⟨Eventually.of_forall fun ξ ↦ by rw [hderiv_eq]; exact hdx ξ,
    by rw [hderiv_eq, hiter2]; exact hdxx, ?_⟩
  rw [hiter2]
  have hdt : HasDerivAt (fun τ : ℝ ↦ x ^ 2 + 2 * τ + 1) 2 t := by
    convert (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (x ^ 2)).add_const 1 using 1; ring
  convert hdt.hasDerivWithinAt using 1; ring

end ContinuousPDE

/-! ## 2. Method-of-Lines (MOL) Semi-Discrete ODE System -/

section MethodOfLines

/-- Uniform spatial grid step `Δx = (b - a) / M` of a regular `M`-subinterval partition of `[a, b]`.
-/
noncomputable def molGridStep (a b : ℝ) (M : ℕ) : ℝ := (b - a) / (M : ℝ)

/-- Defining equality for `Papers.arxiv_2510_03420.molGridStep`. -/
theorem molGridStep_def (a b : ℝ) (M : ℕ) : molGridStep a b M = (b - a) / (M : ℝ) := rfl

/-- Strict positivity `0 < molGridStep a b M` when `a < b` and `0 < M`. -/
theorem molGridStep_pos {a b : ℝ} {M : ℕ} (hab : a < b) (hM : 0 < M) : 0 < molGridStep a b M :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)

/-- Interior spatial grid node `x_{i+1} = a + (i + 1) * Δx` for `i : Fin (M - 1)`. -/
noncomputable def molInteriorNode (a b : ℝ) (M : ℕ) (i : Fin (M - 1)) : ℝ :=
  a + ((i : ℝ) + 1) * molGridStep a b M

/-- Defining equality for `Papers.arxiv_2510_03420.molInteriorNode`. -/
theorem molInteriorNode_def (a b : ℝ) (M : ℕ) (i : Fin (M - 1)) :
    molInteriorNode a b M i = a + ((i : ℝ) + 1) * molGridStep a b M := rfl

@[simp, grind =]
theorem molInteriorNode_apply (a b : ℝ) (M : ℕ) (i : Fin (M - 1)) :
    molInteriorNode a b M i = a + ((i : ℝ) + 1) * molGridStep a b M := rfl

/-- Every interior grid node `molInteriorNode a b M i` lies strictly inside `(a, b)` when
`a < b`. -/
theorem molInteriorNode_mem_Ioo {a b : ℝ} {M : ℕ} (hab : a < b) (i : Fin (M - 1)) :
    molInteriorNode a b M i ∈ Ioo a b := by
  have hM_pos : 0 < M := by have := i.isLt; omega
  have hdx : 0 < molGridStep a b M := molGridStep_pos hab hM_pos
  have hi_lt : (i : ℝ) + 1 < (M : ℝ) := by
    exact_mod_cast (by have := i.isLt; omega : (i : ℕ) + 1 < M)
  have hM_mul : (M : ℝ) * molGridStep a b M = b - a :=
    mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hM_pos.ne')
  rw [molInteriorNode_apply]
  exact ⟨lt_add_of_pos_right a (mul_pos (by positivity) hdx),
    by linarith [mul_lt_mul_of_pos_right hi_lt hdx]⟩

/-- Left spatial neighbor `u_{i-1}(t)` at interior node `i : Fin (M - 1)`: equals `aBC t` when
`i.1 = 0`, and `u ⟨i.1 - 1, _⟩` otherwise. -/
def molLeftNeighbor {M : ℕ} (aBC : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (i : Fin (M - 1)) : ℝ :=
  if (i : ℕ) = 0 then aBC t else u ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

/-- Defining equality for `Papers.arxiv_2510_03420.molLeftNeighbor`. -/
theorem molLeftNeighbor_def {M : ℕ} (aBC : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (i : Fin (M - 1)) : molLeftNeighbor aBC t u i =
      if (i : ℕ) = 0 then aBC t else u ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := rfl

@[simp, grind =]
theorem molLeftNeighbor_of_zero {M : ℕ} (aBC : ℝ → ℝ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) {i : Fin (M - 1)} (hi : (i : ℕ) = 0) :
    molLeftNeighbor aBC t u i = aBC t := by simp [molLeftNeighbor_def, hi]

@[simp, grind =]
theorem molLeftNeighbor_of_ne_zero {M : ℕ} (aBC : ℝ → ℝ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) {i : Fin (M - 1)} (hi : (i : ℕ) ≠ 0) :
    molLeftNeighbor aBC t u i = u ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ := by
  simp [molLeftNeighbor_def, hi]

/-- Right spatial neighbor `u_{i+1}(t)` at interior node `i : Fin (M - 1)`: equals `u ⟨i.1 + 1, _⟩`
when `i.1 + 1 < M - 1`, and `bBC t` otherwise. -/
def molRightNeighbor {M : ℕ} (bBC : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (i : Fin (M - 1)) : ℝ :=
  if h : (i : ℕ) + 1 < M - 1 then u ⟨(i : ℕ) + 1, h⟩ else bBC t

/-- Defining equality for `Papers.arxiv_2510_03420.molRightNeighbor`. -/
theorem molRightNeighbor_def {M : ℕ} (bBC : ℝ → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (i : Fin (M - 1)) : molRightNeighbor bBC t u i =
      if h : (i : ℕ) + 1 < M - 1 then u ⟨(i : ℕ) + 1, h⟩ else bBC t := rfl

@[simp, grind =]
theorem molRightNeighbor_of_lt {M : ℕ} (bBC : ℝ → ℝ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) {i : Fin (M - 1)} (hi : (i : ℕ) + 1 < M - 1) :
    molRightNeighbor bBC t u i = u ⟨(i : ℕ) + 1, hi⟩ := by simp [molRightNeighbor_def, hi]

@[simp, grind =]
theorem molRightNeighbor_of_not_lt {M : ℕ} (bBC : ℝ → ℝ) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) {i : Fin (M - 1)} (hi : ¬ (i : ℕ) + 1 < M - 1) :
    molRightNeighbor bBC t u i = bBC t := by simp [molRightNeighbor_def, hi]

/-- Nonnegativity of `molLeftNeighbor` on `ODE.nonnegOrthant (Fin (M - 1))` when `0 ≤ aBC t`. -/
theorem molLeftNeighbor_nonneg {M : ℕ} {aBC : ℝ → ℝ} {t : ℝ} {u : EuclideanSpace ℝ (Fin (M - 1))}
    (ha : 0 ≤ aBC t) (hu : u ∈ ODE.nonnegOrthant (Fin (M - 1))) (i : Fin (M - 1)) :
    0 ≤ molLeftNeighbor aBC t u i := by
  by_cases hi : (i : ℕ) = 0
  · rw [molLeftNeighbor_of_zero aBC t u hi]; exact ha
  · rw [molLeftNeighbor_of_ne_zero aBC t u hi]; exact ODE.mem_nonnegOrthant_iff.mp hu _

/-- Nonnegativity of `molRightNeighbor` on `ODE.nonnegOrthant (Fin (M - 1))` when `0 ≤ bBC t`. -/
theorem molRightNeighbor_nonneg {M : ℕ} {bBC : ℝ → ℝ} {t : ℝ} {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hb : 0 ≤ bBC t) (hu : u ∈ ODE.nonnegOrthant (Fin (M - 1))) (i : Fin (M - 1)) :
    0 ≤ molRightNeighbor bBC t u i := by
  by_cases hi : (i : ℕ) + 1 < M - 1
  · rw [molRightNeighbor_of_lt bBC t u hi]; exact ODE.mem_nonnegOrthant_iff.mp hu _
  · rw [molRightNeighbor_of_not_lt bBC t u hi]; exact hb

/-- **Method-of-lines (MOL) semi-discrete ODE vector field** on `EuclideanSpace ℝ (Fin (M - 1))`
for `∂_t u + C(u) ∂_x u = D(u) ∂_{xx} u + f(u)` on `[a, b]` with boundary conditions `aBC`, `bBC`:
`u_i'(t) = -C(u_i) * (u_i - u_{left}) / Δx + D(u_i) * (u_{right} - 2 * u_i + u_{left}) / Δx^2 +
f(u_i)`. -/
noncomputable def molRHS (C D f : ℝ → ℝ) (a b : ℝ) (M : ℕ) (aBC bBC : ℝ → ℝ)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) : EuclideanSpace ℝ (Fin (M - 1)) :=
  WithLp.toLp 2 fun i ↦ -C (u i) * (u i - molLeftNeighbor aBC t u i) / molGridStep a b M +
    D (u i) * (molRightNeighbor bBC t u i - 2 * u i + molLeftNeighbor aBC t u i) /
      (molGridStep a b M) ^ 2 + f (u i)

/-- Defining equality for `Papers.arxiv_2510_03420.molRHS`. -/
theorem molRHS_def (C D f : ℝ → ℝ) (a b : ℝ) (M : ℕ) (aBC bBC : ℝ → ℝ)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    molRHS C D f a b M aBC bBC t u = WithLp.toLp 2 fun i ↦
      -C (u i) * (u i - molLeftNeighbor aBC t u i) / molGridStep a b M +
        D (u i) * (molRightNeighbor bBC t u i - 2 * u i + molLeftNeighbor aBC t u i) /
          (molGridStep a b M) ^ 2 + f (u i) := rfl

@[simp, grind =]
theorem molRHS_apply (C D f : ℝ → ℝ) (a b : ℝ) (M : ℕ) (aBC bBC : ℝ → ℝ)
    (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) (i : Fin (M - 1)) :
    molRHS C D f a b M aBC bBC t u i =
      -C (u i) * (u i - molLeftNeighbor aBC t u i) / molGridStep a b M +
        D (u i) * (molRightNeighbor bBC t u i - 2 * u i + molLeftNeighbor aBC t u i) /
          (molGridStep a b M) ^ 2 + f (u i) := rfl

/-- Evaluation of the `i`-th component of `molRHS` on the orthant face `u i = 0`, retaining the
spatial step denominator `molGridStep a b M` on the convection term `C 0 * u_{left} / Δx`. -/
theorem molRHS_apply_of_eq_zero (C D f : ℝ → ℝ) (a b : ℝ) (M : ℕ) (aBC bBC : ℝ → ℝ)
    (t : ℝ) {u : EuclideanSpace ℝ (Fin (M - 1))} {i : Fin (M - 1)} (hui : u i = 0) :
    molRHS C D f a b M aBC bBC t u i =
      C 0 * molLeftNeighbor aBC t u i / molGridStep a b M +
        D 0 * (molRightNeighbor bBC t u i + molLeftNeighbor aBC t u i) /
          (molGridStep a b M) ^ 2 + f 0 := by rw [molRHS_apply, hui]; ring

/-- **Counterexample to omitting `/ Δx` in the printed boundary convection formula**: for
`C ≡ 1`, `D ≡ 0`, `f ≡ 0` on `[0, 1]` with `M = 2` (`Δx = 1/2`), boundary data `aBC ≡ 1`,
`bBC ≡ 1`, and boundary state `u = 0 ∈ ODE.nonnegOrthant (Fin 1)`, the printed line-897 formula
`C(0) * u_{left} + D(0) * (u_{right} + u_{left}) / Δx^2 + f(0)` evaluates to `1`, whereas
`molRHS C D f 0 1 2 aBC bBC 0 u 0 = 2`. -/
theorem mol_printed_boundary_convection_discrepancy :
    let C : ℝ → ℝ := fun _ ↦ 1
    let D : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 0
    let aBC : ℝ → ℝ := fun _ ↦ 1
    let bBC : ℝ → ℝ := fun _ ↦ 1
    let dx : ℝ := molGridStep 0 1 2
    let u : EuclideanSpace ℝ (Fin 1) := 0
    let rhs_printed : ℝ := C 0 * molLeftNeighbor (M := 2) aBC 0 u 0 +
      D 0 * (molRightNeighbor (M := 2) bBC 0 u 0 +
        molLeftNeighbor (M := 2) aBC 0 u 0) / dx ^ 2 + f 0
    u ∈ ODE.nonnegOrthant (Fin 1) ∧ u 0 = 0 ∧
      rhs_printed = 1 ∧ molRHS C D f 0 1 2 aBC bBC 0 u 0 = 2 ∧
      rhs_printed ≠ molRHS C D f 0 1 2 aBC bBC 0 u 0 := by
  intro C D f aBC bBC dx u rhs_printed
  have hu0 : u 0 = 0 := rfl
  have hmem : u ∈ ODE.nonnegOrthant (Fin 1) :=
    ODE.mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
  have hleft0 : molLeftNeighbor (M := 2) aBC 0 u 0 = 1 := by simp [aBC]
  have hdx_val : dx = 1 / 2 := by dsimp only [dx]; rw [molGridStep_def]; norm_num
  have hprinted : rhs_printed = 1 := by
    dsimp only [rhs_printed, C, D, f]; rw [hleft0]; norm_num
  have hmol : molRHS C D f 0 1 2 aBC bBC 0 u 0 = 2 := by
    rw [molRHS_apply_of_eq_zero C D f 0 1 2 aBC bBC 0 hu0]
    dsimp only [C, D, f]
    rw [hleft0, show molGridStep 0 1 2 = 1 / 2 from hdx_val]
    norm_num
  exact ⟨hmem, hu0, hprinted, hmol, by rw [hprinted, hmol]; norm_num⟩

/-- **Boundary-inwardness of the method-of-lines ODE system**: when `a < b`, `0 ≤ C 0`, `0 ≤ D 0`,
`0 ≤ f 0`, and `0 ≤ aBC t ∧ 0 ≤ bBC t` for all `t ≥ 0`, `molRHS C D f a b M aBC bBC` satisfies
`IsBoundaryInward`. -/
theorem isBoundaryInward_molRHS {C D f aBC bBC : ℝ → ℝ} {a b : ℝ} {M : ℕ}
    (hab : a < b) (hC0 : 0 ≤ C 0) (hD0 : 0 ≤ D 0) (hf0 : 0 ≤ f 0)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) :
    IsBoundaryInward (molRHS C D f a b M aBC bBC) := by
  rw [isBoundaryInward_iff]; intro t ht u hu i hui
  have hdx : 0 < molGridStep a b M := molGridStep_pos hab (by have := i.isLt; omega)
  have hleft := molLeftNeighbor_nonneg (hBC t ht).1 hu i
  have hright := molRightNeighbor_nonneg (hBC t ht).2 hu i
  rw [molRHS_apply_of_eq_zero C D f a b M aBC bBC t hui]; positivity

private theorem exists_bound_and_lipschitz_on_Icc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (R : ℝ) :
    ∃ B ≥ 0, ∃ K ≥ 0, (∀ w ∈ Icc (-R) R, |g w| ≤ B) ∧
      (∀ w₁ ∈ Icc (-R) R, ∀ w₂ ∈ Icc (-R) R, |g w₁ - g w₂| ≤ K * |w₁ - w₂|) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hg.continuous.continuousOn (s := Icc (-R) R)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn (s := Icc (-R) R)
  refine ⟨max B₀ 0, le_max_right _ _, max K₀ 0, le_max_right _ _, fun w hw ↦ ?_,
    fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hB₀ w hw).trans (le_max_left B₀ 0)
  · have hm := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (C := max K₀ 0)
      (fun z _ ↦ (hg.differentiable one_ne_zero).differentiableAt)
      (fun z hz ↦ (hK₀ z hz).trans (le_max_left K₀ 0)) hw₂ hw₁
    simpa only [Real.norm_eq_abs] using hm

private theorem abs_molLeftNeighbor_le {M : ℕ} {aBC : ℝ → ℝ} {t R : ℝ}
    {z : EuclideanSpace ℝ (Fin (M - 1))} (ha : |aBC t| ≤ R)
    (hz : z ∈ ODE.boxCube (Fin (M - 1)) (-R) R) (i : Fin (M - 1)) :
    |molLeftNeighbor aBC t z i| ≤ R := by
  by_cases hi : (i : ℕ) = 0
  · rw [molLeftNeighbor_of_zero aBC t z hi]; exact ha
  · rw [molLeftNeighbor_of_ne_zero aBC t z hi]; exact abs_le.mpr (ODE.mem_boxCube_iff.mp hz _)

private theorem abs_molRightNeighbor_le {M : ℕ} {bBC : ℝ → ℝ} {t R : ℝ}
    {z : EuclideanSpace ℝ (Fin (M - 1))} (hb : |bBC t| ≤ R)
    (hz : z ∈ ODE.boxCube (Fin (M - 1)) (-R) R) (i : Fin (M - 1)) :
    |molRightNeighbor bBC t z i| ≤ R := by
  by_cases hi : (i : ℕ) + 1 < M - 1
  · rw [molRightNeighbor_of_lt bBC t z hi]; exact abs_le.mpr (ODE.mem_boxCube_iff.mp hz _)
  · rw [molRightNeighbor_of_not_lt bBC t z hi]; exact hb

private theorem abs_molLeftNeighbor_sub_le {M : ℕ} (aBC : ℝ → ℝ) (t : ℝ)
    (y z : EuclideanSpace ℝ (Fin (M - 1))) (i : Fin (M - 1)) :
    |molLeftNeighbor aBC t y i - molLeftNeighbor aBC t z i| ≤ ‖y - z‖ := by
  by_cases hi : (i : ℕ) = 0
  · simp [molLeftNeighbor_of_zero, hi]
  · rw [molLeftNeighbor_of_ne_zero aBC t y hi, molLeftNeighbor_of_ne_zero aBC t z hi,
      ← PiLp.sub_apply, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (y - z) _

private theorem abs_molRightNeighbor_sub_le {M : ℕ} (bBC : ℝ → ℝ) (t : ℝ)
    (y z : EuclideanSpace ℝ (Fin (M - 1))) (i : Fin (M - 1)) :
    |molRightNeighbor bBC t y i - molRightNeighbor bBC t z i| ≤ ‖y - z‖ := by
  by_cases hi : (i : ℕ) + 1 < M - 1
  · rw [molRightNeighbor_of_lt bBC t y hi, molRightNeighbor_of_lt bBC t z hi,
      ← PiLp.sub_apply, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (y - z) _
  · simp [molRightNeighbor_of_not_lt, hi]

private theorem abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Ka Ba Kb Bb E : ℝ}
    (ha_diff : |a₁ - a₂| ≤ Ka * E) (hb_bd : |b₁| ≤ Bb)
    (ha_bd : |a₂| ≤ Ba) (hb_diff : |b₁ - b₂| ≤ Kb * E) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Bb * Ka + Kb * Ba) * E := by
  have hKaE : 0 ≤ Ka * E := (abs_nonneg _).trans ha_diff
  have hBa : 0 ≤ Ba := (abs_nonneg _).trans ha_bd
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  calc |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)|
    _ ≤ |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ (Ka * E) * Bb + Ba * (Kb * E) := by gcongr
    _ = (Bb * Ka + Kb * Ba) * E := by ring

private theorem norm_molRHS_clampCube_sub_le {C D f aBC bBC : ℝ → ℝ} {a b R t BC KC BD KD Kf : ℝ}
    {M : ℕ} (hab : a < b) (hM : 2 ≤ M) (hlu : -R ≤ R)
    (hKC_nn : 0 ≤ KC) (hKD_nn : 0 ≤ KD) (hKf_nn : 0 ≤ Kf)
    (hC_bd : ∀ w ∈ Icc (-R) R, |C w| ≤ BC)
    (hC_lip : ∀ w₁ ∈ Icc (-R) R, ∀ w₂ ∈ Icc (-R) R, |C w₁ - C w₂| ≤ KC * |w₁ - w₂|)
    (hD_bd : ∀ w ∈ Icc (-R) R, |D w| ≤ BD)
    (hD_lip : ∀ w₁ ∈ Icc (-R) R, ∀ w₂ ∈ Icc (-R) R, |D w₁ - D w₂| ≤ KD * |w₁ - w₂|)
    (hf_lip : ∀ w₁ ∈ Icc (-R) R, ∀ w₂ ∈ Icc (-R) R, |f w₁ - f w₂| ≤ Kf * |w₁ - w₂|)
    (ha_bd : |aBC t| ≤ R) (hb_bd : |bBC t| ≤ R) (y z : EuclideanSpace ℝ (Fin (M - 1))) :
    ‖molRHS C D f a b M aBC bBC t (ODE.clampCube hlu y) -
        molRHS C D f a b M aBC bBC t (ODE.clampCube hlu z)‖ ≤
      (((M - 1 : ℕ) : ℝ) * ((2 * R * KC + 2 * BC) / molGridStep a b M +
        (4 * R * KD + 4 * BD) / (molGridStep a b M) ^ 2 + Kf)) * ‖y - z‖ := by
  have hdx : 0 < molGridStep a b M := molGridStep_pos hab (by omega)
  set cy := ODE.clampCube hlu y; set cz := ODE.clampCube hlu z
  have hcy_box := ODE.clampCube_mem_boxCube hlu y; have hcz_box := ODE.clampCube_mem_boxCube hlu z
  have hclamp_le : ‖cy - cz‖ ≤ ‖y - z‖ := by
    simpa only [NNReal.coe_one, one_mul] using (ODE.lipschitzWith_one_clampCube hlu).norm_sub_le y z
  let L_coord : ℝ := (2 * R * KC + 2 * BC) / molGridStep a b M +
    (4 * R * KD + 4 * BD) / (molGridStep a b M) ^ 2 + Kf
  have hcoord_le : ∀ i : Fin (M - 1),
      |molRHS C D f a b M aBC bBC t cy i - molRHS C D f a b M aBC bBC t cz i| ≤
        L_coord * ‖y - z‖ := fun i ↦ by
    have hcy_mem := ODE.mem_boxCube_iff.mp hcy_box i
    have hcz_mem := ODE.mem_boxCube_iff.mp hcz_box i
    have hcy_abs := abs_le.mpr hcy_mem; have hcz_abs := abs_le.mpr hcz_mem
    have hdiff_i : |cy i - cz i| ≤ ‖y - z‖ :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (cy - cz) i).trans hclamp_le
    have hly_abs := abs_molLeftNeighbor_le ha_bd hcy_box i
    have hlz_abs := abs_molLeftNeighbor_le ha_bd hcz_box i
    have hry_abs := abs_molRightNeighbor_le hb_bd hcy_box i
    have hl_diff := (abs_molLeftNeighbor_sub_le aBC t cy cz i).trans hclamp_le
    have hr_diff := (abs_molRightNeighbor_sub_le bBC t cy cz i).trans hclamp_le
    have hconv_num : |C (cz i) * (cz i - molLeftNeighbor aBC t cz i) -
        C (cy i) * (cy i - molLeftNeighbor aBC t cy i)| ≤ (2 * R * KC + 2 * BC) * ‖y - z‖ := by
      refine abs_mul_sub_mul_le ((hC_lip _ hcz_mem _ hcy_mem).trans
        (mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) hKC_nn))
        ((abs_sub _ _).trans (by linarith)) (hC_bd _ hcy_mem) ?_
      rw [show (cz i - molLeftNeighbor aBC t cz i) - (cy i - molLeftNeighbor aBC t cy i) =
          (cz i - cy i) - (molLeftNeighbor aBC t cz i - molLeftNeighbor aBC t cy i) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_sub_comm (cz i) (cy i), abs_sub_comm (molLeftNeighbor aBC t cz i)]; linarith
    set sy := molRightNeighbor bBC t cy i - 2 * cy i + molLeftNeighbor aBC t cy i
    set sz := molRightNeighbor bBC t cz i - 2 * cz i + molLeftNeighbor aBC t cz i
    have hsy_bd : |sy| ≤ 4 * R := by
      have ha1 := abs_add_le (molRightNeighbor bBC t cy i - 2 * cy i) (molLeftNeighbor aBC t cy i)
      have ha2 := abs_sub (molRightNeighbor bBC t cy i) (2 * cy i)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha2; linarith
    have hsy_diff : |sy - sz| ≤ 4 * ‖y - z‖ := by
      rw [show sy - sz = (molRightNeighbor bBC t cy i - molRightNeighbor bBC t cz i) -
          2 * (cy i - cz i) + (molLeftNeighbor aBC t cy i - molLeftNeighbor aBC t cz i) by
        dsimp only [sy, sz]; ring]
      have ha1 := abs_add_le
        ((molRightNeighbor bBC t cy i - molRightNeighbor bBC t cz i) - 2 * (cy i - cz i))
        (molLeftNeighbor aBC t cy i - molLeftNeighbor aBC t cz i)
      have ha2 := abs_sub
        (molRightNeighbor bBC t cy i - molRightNeighbor bBC t cz i) (2 * (cy i - cz i))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha2; linarith
    have hdiff_num : |D (cy i) * sy - D (cz i) * sz| ≤ (4 * R * KD + 4 * BD) * ‖y - z‖ :=
      abs_mul_sub_mul_le ((hD_lip _ hcy_mem _ hcz_mem).trans
        (mul_le_mul_of_nonneg_left hdiff_i hKD_nn)) hsy_bd (hD_bd _ hcz_mem) hsy_diff
    have hreact_diff :=
      (hf_lip _ hcy_mem _ hcz_mem).trans (mul_le_mul_of_nonneg_left hdiff_i hKf_nn)
    rw [molRHS_apply, molRHS_apply]
    set cDiff := C (cz i) * (cz i - molLeftNeighbor aBC t cz i) -
      C (cy i) * (cy i - molLeftNeighbor aBC t cy i)
    set dDiff := D (cy i) * sy - D (cz i) * sz
    rw [show (-C (cy i) * (cy i - molLeftNeighbor aBC t cy i) / molGridStep a b M +
          D (cy i) * sy / (molGridStep a b M) ^ 2 + f (cy i)) -
        (-C (cz i) * (cz i - molLeftNeighbor aBC t cz i) / molGridStep a b M +
          D (cz i) * sz / (molGridStep a b M) ^ 2 + f (cz i)) =
        cDiff / molGridStep a b M + dDiff / (molGridStep a b M) ^ 2 + (f (cy i) - f (cz i)) by
      dsimp only [cDiff, dDiff]; ring]
    have htri1 := abs_add_le
      (cDiff / molGridStep a b M + dDiff / (molGridStep a b M) ^ 2) (f (cy i) - f (cz i))
    have htri2 := abs_add_le (cDiff / molGridStep a b M) (dDiff / (molGridStep a b M) ^ 2)
    rw [abs_div, abs_of_pos hdx, abs_div, abs_of_pos (pow_pos hdx 2)] at htri2
    have hc_div : |cDiff| / molGridStep a b M ≤
        ((2 * R * KC + 2 * BC) / molGridStep a b M) * ‖y - z‖ := by
      rw [div_mul_eq_mul_div₀]; exact div_le_div_of_nonneg_right hconv_num hdx.le
    have hd_div : |dDiff| / (molGridStep a b M) ^ 2 ≤
        ((4 * R * KD + 4 * BD) / (molGridStep a b M) ^ 2) * ‖y - z‖ := by
      rw [div_mul_eq_mul_div₀]; exact div_le_div_of_nonneg_right hdiff_num (pow_pos hdx 2).le
    dsimp only [L_coord]; linarith
  set w := molRHS C D f a b M aBC bBC t cy - molRHS C D f a b M aBC bBC t cz
  have hw : w = ∑ i : Fin (M - 1), w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  calc ‖w‖
    _ = ‖∑ i : Fin (M - 1), w i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← hw]
    _ ≤ ∑ i : Fin (M - 1), ‖w i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin (M - 1), |w i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin (M - 1), L_coord * ‖y - z‖ := Finset.sum_le_sum fun i _ ↦ hcoord_le i
    _ = (((M - 1 : ℕ) : ℝ) * L_coord) * ‖y - z‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Forward invariance of `ODE.nonnegOrthant (Fin (M - 1))` for the MOL semi-discrete system**:
for `C^1` coefficients `C`, `D`, `f` satisfying `0 ≤ C 0`, `0 ≤ D 0`, `0 ≤ f 0` and continuous
nonnegative boundary functions `aBC`, `bBC` on `[0, T]`, every continuous trajectory `u` solving
`u'(t) = molRHS C D f a b M aBC bBC t (u t)` on `(0, T)` from `u 0 ∈ ODE.nonnegOrthant
(Fin (M - 1))` stays in `ODE.nonnegOrthant (Fin (M - 1))` throughout `[0, T]`. -/
theorem mol_mem_nonnegOrthant_of_init_mem {C D f aBC bBC : ℝ → ℝ} {a b T : ℝ} {M : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin (M - 1))}
    (hab : a < b) (hC : ContDiff ℝ 1 C) (hD : ContDiff ℝ 1 D) (hf : ContDiff ℝ 1 f)
    (hC0 : 0 ≤ C 0) (hD0 : 0 ≤ D 0) (hf0 : 0 ≤ f 0)
    (haBC_cont : ContinuousOn aBC (Icc 0 T)) (hbBC_cont : ContinuousOn bBC (Icc 0 T))
    (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (molRHS C D f a b M aBC bBC t (u t)) t)
    (hu₀ : u 0 ∈ ODE.nonnegOrthant (Fin (M - 1))) :
    ∀ t ∈ Icc 0 T, u t ∈ ODE.nonnegOrthant (Fin (M - 1)) := by
  rcases lt_or_ge M 2 with hM_lt | hM
  · intro t _; rw [ODE.mem_nonnegOrthant_iff]; exact fun i ↦ False.elim (by have := i.isLt; omega)
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨Ra, hRa⟩ := isCompact_Icc.exists_bound_of_continuousOn haBC_cont
  obtain ⟨Rb, hRb⟩ := isCompact_Icc.exists_bound_of_continuousOn hbBC_cont
  let R : ℝ := max (max Ru (max Ra Rb)) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlu : -R ≤ R := by linarith
  obtain ⟨BC, _, KC, hKC_nn, hC_bd, hC_lip⟩ := exists_bound_and_lipschitz_on_Icc hC R
  obtain ⟨BD, _, KD, hKD_nn, hD_bd, hD_lip⟩ := exists_bound_and_lipschitz_on_Icc hD R
  obtain ⟨_, _, Kf, hKf_nn, -, hf_lip⟩ := exists_bound_and_lipschitz_on_Icc hf R
  let aBC' : ℝ → ℝ := fun t ↦ max (aBC t) 0; let bBC' : ℝ → ℝ := fun t ↦ max (bBC t) 0
  have hInward_base : IsBoundaryInward (molRHS C D f a b M aBC' bBC') :=
    isBoundaryInward_molRHS hab hC0 hD0 hf0 fun _ _ ↦ ⟨le_max_right _ _, le_max_right _ _⟩
  let v : ℝ → EuclideanSpace ℝ (Fin (M - 1)) → EuclideanSpace ℝ (Fin (M - 1)) :=
    fun t z ↦ molRHS C D f a b M aBC' bBC' t (ODE.clampCube hlu z)
  have hu_box : ∀ t ∈ Icc 0 T, u t ∈ ODE.boxCube (Fin (M - 1)) (-R) R := fun t ht ↦
    ODE.mem_boxCube_iff.mpr fun i ↦ abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u t) i)
      |>.trans ((hRu t ht).trans ((le_max_left _ _).trans (le_max_left _ _))))
  have hv_eq_on : ∀ t ∈ Ioo 0 T, v t (u t) = molRHS C D f a b M aBC bBC t (u t) := fun t ht ↦ by
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    dsimp only [v]; rw [ODE.clampCube_eq_self hlu (hu_box t ht_Icc)]
    ext i; simp only [molRHS_apply]
    have h1 : molLeftNeighbor aBC' t (u t) i = molLeftNeighbor aBC t (u t) i := by
      by_cases hi : (i : ℕ) = 0 <;> simp [aBC', hi, max_eq_left (hBC t ht_Icc).1]
    have h2 : molRightNeighbor bBC' t (u t) i = molRightNeighbor bBC t (u t) i := by
      by_cases hi : (i : ℕ) + 1 < M - 1 <;> simp [bBC', hi, max_eq_left (hBC t ht_Icc).2]
    rw [h1, h2]
  have hv_inward : ∀ t ∈ Ioo 0 T, ∀ z ∈ ODE.nonnegOrthant (Fin (M - 1)),
      ∀ i, z i = 0 → 0 ≤ v t z i := fun t ht z hz i hzi ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR_pos.le⟩
    have hz_nn : ODE.clampCube hlu z ∈ ODE.nonnegOrthant (Fin (M - 1)) :=
      ODE.mem_nonnegOrthant_iff.mpr fun j ↦ by
        rw [ODE.clampCube_apply]
        have hm := Set.monotone_projIcc hlu (ODE.mem_nonnegOrthant_iff.mp hz j)
        rwa [Set.projIcc_of_mem hlu h0_mem] at hm
    have hzi0 : ODE.clampCube hlu z i = 0 := by
      rw [ODE.clampCube_apply, hzi]; exact congrArg Subtype.val (Set.projIcc_of_mem hlu h0_mem)
    exact isBoundaryInward_iff.mp hInward_base t ht.1.le _ hz_nn i hzi0
  have hv_lip : ∀ t ∈ Ioo 0 T, ∀ y z, ‖v t y - v t z‖ ≤
      (((M - 1 : ℕ) : ℝ) * ((2 * R * KC + 2 * BC) / molGridStep a b M +
        (4 * R * KD + 4 * BD) / (molGridStep a b M) ^ 2 + Kf)) * ‖y - z‖ := fun t ht y z ↦ by
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have ha_bd : |aBC' t| ≤ R := by
      dsimp only [aBC']; rw [max_eq_left (hBC t ht_Icc).1]
      exact (Real.norm_eq_abs _ ▸ hRa t ht_Icc).trans
        ((le_max_left Ra Rb).trans ((le_max_right Ru _).trans (le_max_left _ _)))
    have hb_bd : |bBC' t| ≤ R := by
      dsimp only [bBC']; rw [max_eq_left (hBC t ht_Icc).2]
      exact (Real.norm_eq_abs _ ▸ hRb t ht_Icc).trans
        ((le_max_right Ra Rb).trans ((le_max_right Ru _).trans (le_max_left _ _)))
    exact norm_molRHS_clampCube_sub_le hab hM hlu hKC_nn hKD_nn hKf_nn
      hC_bd hC_lip hD_bd hD_lip hf_lip ha_bd hb_bd y z
  exact ODE.mem_nonnegOrthant_of_inward hu_cont
    (fun t ht ↦ (hv_eq_on t ht).symm ▸ hu_deriv t ht) hu₀ hv_lip hv_inward

/-- **Forward invariance of `ODE.nonnegOrthant (Fin (M - 1))` from initial grid values**:
if `0 ≤ u₀ x` for all `x ∈ [a, b]` and `u 0 i = u₀ (molInteriorNode a b M i)` for every interior
grid node `i : Fin (M - 1)`, then the MOL solution `u` stays in `ODE.nonnegOrthant (Fin (M - 1))`
for all `t ∈ [0, T]`. -/
theorem mol_mem_nonnegOrthant {C D f aBC bBC u₀ : ℝ → ℝ} {a b T : ℝ} {M : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin (M - 1))}
    (hab : a < b) (hC : ContDiff ℝ 1 C) (hD : ContDiff ℝ 1 D) (hf : ContDiff ℝ 1 f)
    (hC0 : 0 ≤ C 0) (hD0 : 0 ≤ D 0) (hf0 : 0 ≤ f 0)
    (haBC_cont : ContinuousOn aBC (Icc 0 T)) (hbBC_cont : ContinuousOn bBC (Icc 0 T))
    (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t) (hu₀ : ∀ x ∈ Icc a b, 0 ≤ u₀ x)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (molRHS C D f a b M aBC bBC t (u t)) t)
    (hu_init : ∀ i : Fin (M - 1), u 0 i = u₀ (molInteriorNode a b M i)) :
    ∀ t ∈ Icc 0 T, u t ∈ ODE.nonnegOrthant (Fin (M - 1)) :=
  mol_mem_nonnegOrthant_of_init_mem hab hC hD hf hC0 hD0 hf0 haBC_cont hbBC_cont hBC hu_cont
    hu_deriv (ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
      rw [hu_init i]; exact hu₀ _ (Ioo_subset_Icc_self (molInteriorNode_mem_Ioo hab i)))

end MethodOfLines

/-! ## 3. Canonical Nonlinear Reaction–Diffusion–Convection PDE Models -/

section CanonicalModels

/-- FitzHugh–Nagumo cubic reaction function `f(u) = u * (1 - u) * (α - u)`. -/
def fitzhughNagumoReaction (α u : ℝ) : ℝ := u * (1 - u) * (α - u)

/-- Defining equality for `Papers.arxiv_2510_03420.fitzhughNagumoReaction`. -/
theorem fitzhughNagumoReaction_def (α u : ℝ) :
    fitzhughNagumoReaction α u = u * (1 - u) * (α - u) := rfl

@[simp, grind =]
theorem fitzhughNagumoReaction_apply (α u : ℝ) :
    fitzhughNagumoReaction α u = u * (1 - u) * (α - u) := rfl

/-- `fitzhughNagumoReaction α` vanishes at `u = 0`. -/
theorem fitzhughNagumoReaction_zero (α : ℝ) : fitzhughNagumoReaction α 0 = 0 := by simp

/-- `fitzhughNagumoReaction α` is `ContDiff ℝ k` for every `k : ℕ∞ω`. -/
@[fun_prop]
theorem contDiff_fitzhughNagumoReaction {k : ℕ∞ω} (α : ℝ) :
    ContDiff ℝ k (fitzhughNagumoReaction α) := by unfold fitzhughNagumoReaction; fun_prop

/-- Continuous PDE positivity for the FitzHugh–Nagumo equation `∂_t u = D(u) ∂_{xx} u +
u(1 - u)(α - u)` on `[a, b] × [0, T]`. -/
theorem fitzhughNagumo_pde_nonneg {D : ℝ → ℝ} {α a b T : ℝ} {aBC bBC u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSol : IsClassicalConvDiffReactSol (fun _ ↦ 0) D (fitzhughNagumoReaction α) a b T aBC bBC u₀ u)
    (hD : ∀ w, 0 ≤ D w) (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t :=
  convDiffReact_nonneg_of_contDiff_reaction hSol hD (contDiff_fitzhughNagumoReaction α)
    (fitzhughNagumoReaction_zero α).ge hBC hIC

/-- Boundary-inwardness of the method-of-lines ODE system for the FitzHugh–Nagumo PDE. -/
theorem isBoundaryInward_fitzhughNagumo_mol {D : ℝ → ℝ} {α a b : ℝ} {M : ℕ} {aBC bBC : ℝ → ℝ}
    (hab : a < b) (hD0 : 0 ≤ D 0) (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) :
    IsBoundaryInward (molRHS (fun _ ↦ 0) D (fitzhughNagumoReaction α) a b M aBC bBC) :=
  isBoundaryInward_molRHS hab le_rfl hD0 (fitzhughNagumoReaction_zero α).ge hBC

/-- Kolmogorov–Petrovskii–Piskunov (KPP) reaction function `f(u) = α * u + β * u ^ m`. -/
def kppReaction (α β : ℝ) (m : ℕ) (u : ℝ) : ℝ := α * u + β * u ^ m

/-- Defining equality for `Papers.arxiv_2510_03420.kppReaction`. -/
theorem kppReaction_def (α β : ℝ) (m : ℕ) (u : ℝ) : kppReaction α β m u = α * u + β * u ^ m := rfl

@[simp, grind =]
theorem kppReaction_apply (α β : ℝ) (m : ℕ) (u : ℝ) : kppReaction α β m u = α * u + β * u ^ m := rfl

/-- When `1 ≤ m`, `kppReaction α β m` vanishes at `u = 0`. -/
theorem kppReaction_zero (α β : ℝ) {m : ℕ} (hm : 1 ≤ m) : kppReaction α β m 0 = 0 := by
  rw [kppReaction_apply, zero_pow (by omega : m ≠ 0)]; ring

/-- `kppReaction α β m` is `ContDiff ℝ k` for every `k : ℕ∞ω`. -/
@[fun_prop]
theorem contDiff_kppReaction {k : ℕ∞ω} (α β : ℝ) (m : ℕ) :
    ContDiff ℝ k (kppReaction α β m) := by unfold kppReaction; fun_prop

/-- Continuous PDE positivity for the KPP equation
`∂_t u + C(u) ∂_x u = D(u) ∂_{xx} u + α u + β u^m` (`1 ≤ m`) on `[a, b] × [0, T]`. -/
theorem kpp_pde_nonneg {C D : ℝ → ℝ} {α β : ℝ} {m : ℕ} {a b T : ℝ} {aBC bBC u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hm : 1 ≤ m)
    (hSol : IsClassicalConvDiffReactSol C D (kppReaction α β m) a b T aBC bBC u₀ u)
    (hD : ∀ w, 0 ≤ D w) (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t :=
  convDiffReact_nonneg_of_contDiff_reaction hSol hD (contDiff_kppReaction α β m)
    (kppReaction_zero α β hm).ge hBC hIC

/-- Boundary-inwardness of the method-of-lines ODE system for the KPP equation (`1 ≤ m`). -/
theorem isBoundaryInward_kpp_mol {C D : ℝ → ℝ} {α β : ℝ} {m : ℕ} {a b : ℝ} {M : ℕ}
    {aBC bBC : ℝ → ℝ} (hm : 1 ≤ m) (hab : a < b) (hC0 : 0 ≤ C 0) (hD0 : 0 ≤ D 0)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) :
    IsBoundaryInward (molRHS C D (kppReaction α β m) a b M aBC bBC) :=
  isBoundaryInward_molRHS hab hC0 hD0 (kppReaction_zero α β hm).ge hBC

/-- Generalized Fisher–Kolmogorov reaction function `f(u) = u * (1 - (max u 0) ^ τ)`. -/
noncomputable def fisherKolmogorovReaction (τ u : ℝ) : ℝ := u * (1 - max u 0 ^ τ)

/-- Defining equality for `Papers.arxiv_2510_03420.fisherKolmogorovReaction`. -/
theorem fisherKolmogorovReaction_def (τ u : ℝ) :
    fisherKolmogorovReaction τ u = u * (1 - max u 0 ^ τ) := rfl

@[simp, grind =]
theorem fisherKolmogorovReaction_apply (τ u : ℝ) :
    fisherKolmogorovReaction τ u = u * (1 - max u 0 ^ τ) := rfl

/-- On `[0, ∞)`, `fisherKolmogorovReaction τ u` coincides with `u * (1 - u ^ τ)`. -/
theorem fisherKolmogorovReaction_of_nonneg (τ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    fisherKolmogorovReaction τ u = u * (1 - u ^ τ) := by
  rw [fisherKolmogorovReaction_apply, max_eq_left hu]

/-- `fisherKolmogorovReaction τ` vanishes at `u = 0`. -/
theorem fisherKolmogorovReaction_zero (τ : ℝ) : fisherKolmogorovReaction τ 0 = 0 := by simp

private theorem hasDerivAt_max_zero_rpow {τ : ℝ} (hτ : 1 < τ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ τ) (τ * max u 0 ^ (τ - 1)) u := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hτ1_pos : 0 < τ - 1 := sub_pos.mpr hτ
  have hne : ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun z : ℝ ↦ max z 0 ^ τ) (τ * max x 0 ^ (τ - 1)) x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hev : (fun z : ℝ ↦ max z 0 ^ τ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hneg] with z hz
        rw [max_eq_right hz.le, Real.zero_rpow hτ_pos.ne']
      rw [max_eq_right hneg.le, Real.zero_rpow hτ1_pos.ne', mul_zero]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : (fun z : ℝ ↦ max z 0 ^ τ) =ᶠ[𝓝 x] fun z ↦ z ^ τ := by
        filter_upwards [Ioi_mem_nhds hpos] with z hz; rw [max_eq_left hz.le]
      rw [max_eq_left hpos.le]
      exact (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq hev
  rcases ne_or_eq u 0 with hu_ne | rfl
  · exact hne u hu_ne
  · have hcont_f : Continuous (fun z : ℝ ↦ max z 0 ^ τ) :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hτ_pos.le
    have hcont_f' : Continuous (fun z : ℝ ↦ τ * max z 0 ^ (τ - 1)) :=
      continuous_const.mul
        ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hτ1_pos.le)
    exact hasDerivAt_of_hasDerivAt_of_ne hne hcont_f.continuousAt hcont_f'.continuousAt

/-- Whenever `1 < τ`, `fisherKolmogorovReaction τ` belongs to `ContDiff ℝ 1`. -/
theorem contDiff_one_fisherKolmogorovReaction {τ : ℝ} (hτ : 1 < τ) :
    ContDiff ℝ 1 (fisherKolmogorovReaction τ) := by
  have hg_cd : ContDiff ℝ 1 (fun u : ℝ ↦ max u 0 ^ τ) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_max_zero_rpow hτ u).differentiableAt, ?_⟩
    rw [show deriv (fun u : ℝ ↦ max u 0 ^ τ) = fun u ↦ τ * max u 0 ^ (τ - 1) from
      funext fun u ↦ (hasDerivAt_max_zero_rpow hτ u).deriv]
    exact continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hτ.le))
  unfold fisherKolmogorovReaction
  exact contDiff_id.mul (contDiff_const.sub hg_cd)

/-- Continuous PDE positivity for the generalized Fisher–Kolmogorov equation
`∂_t u = D(u) ∂_{xx} u + u(1 - max(u, 0)^τ)` (`1 < τ`) on `[a, b] × [0, T]`. -/
theorem fisherKolmogorov_pde_nonneg {D : ℝ → ℝ} {τ a b T : ℝ} {aBC bBC u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hτ : 1 < τ)
    (hSol : IsClassicalConvDiffReactSol (fun _ ↦ 0) D (fisherKolmogorovReaction τ) a b T
      aBC bBC u₀ u)
    (hD : ∀ w, 0 ≤ D w) (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t :=
  convDiffReact_nonneg_of_contDiff_reaction hSol hD (contDiff_one_fisherKolmogorovReaction hτ)
    (fisherKolmogorovReaction_zero τ).ge hBC hIC

/-- Boundary-inwardness of the method-of-lines ODE system for the Fisher–Kolmogorov PDE. -/
theorem isBoundaryInward_fisherKolmogorov_mol {D : ℝ → ℝ} {τ a b : ℝ} {M : ℕ} {aBC bBC : ℝ → ℝ}
    (hab : a < b) (hD0 : 0 ≤ D 0) (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) :
    IsBoundaryInward (molRHS (fun _ ↦ 0) D (fisherKolmogorovReaction τ) a b M aBC bBC) :=
  isBoundaryInward_molRHS hab le_rfl hD0 (fisherKolmogorovReaction_zero τ).ge hBC

/-- Classical Fisher quadratic reaction function `f(u) = r₁ * u - r₂ * u ^ 2`. -/
def fisherReaction (r₁ r₂ u : ℝ) : ℝ := r₁ * u - r₂ * u ^ 2

/-- Defining equality for `Papers.arxiv_2510_03420.fisherReaction`. -/
theorem fisherReaction_def (r₁ r₂ u : ℝ) : fisherReaction r₁ r₂ u = r₁ * u - r₂ * u ^ 2 := rfl

@[simp, grind =]
theorem fisherReaction_apply (r₁ r₂ u : ℝ) : fisherReaction r₁ r₂ u = r₁ * u - r₂ * u ^ 2 := rfl

/-- `fisherReaction r₁ r₂` vanishes at `u = 0`. -/
theorem fisherReaction_zero (r₁ r₂ : ℝ) : fisherReaction r₁ r₂ 0 = 0 := by simp

/-- `fisherReaction r₁ r₂` is `ContDiff ℝ k` for every `k : ℕ∞ω`. -/
@[fun_prop]
theorem contDiff_fisherReaction {k : ℕ∞ω} (r₁ r₂ : ℝ) :
    ContDiff ℝ k (fisherReaction r₁ r₂) := by unfold fisherReaction; fun_prop

/-- Continuous PDE positivity for the Fisher equation
`∂_t u + C(u) ∂_x u = D(u) ∂_{xx} u + r₁ u - r₂ u^2` on `[a, b] × [0, T]`. -/
theorem fisher_pde_nonneg {C D : ℝ → ℝ} {r₁ r₂ a b T : ℝ} {aBC bBC u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSol : IsClassicalConvDiffReactSol C D (fisherReaction r₁ r₂) a b T aBC bBC u₀ u)
    (hD : ∀ w, 0 ≤ D w) (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t :=
  convDiffReact_nonneg_of_contDiff_reaction hSol hD (contDiff_fisherReaction r₁ r₂)
    (fisherReaction_zero r₁ r₂).ge hBC hIC

/-- Boundary-inwardness of the method-of-lines ODE system for the Fisher PDE. -/
theorem isBoundaryInward_fisher_mol {C D : ℝ → ℝ} {r₁ r₂ a b : ℝ} {M : ℕ} {aBC bBC : ℝ → ℝ}
    (hab : a < b) (hC0 : 0 ≤ C 0) (hD0 : 0 ≤ D 0) (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) :
    IsBoundaryInward (molRHS C D (fisherReaction r₁ r₂) a b M aBC bBC) :=
  isBoundaryInward_molRHS hab hC0 hD0 (fisherReaction_zero r₁ r₂).ge hBC

/-- Logistic reaction function `f(u) = u * (1 - u)` for the convective Burgers–Fisher PDE
`∂_t u + u ∂_x u = D ∂_{xx} u + u(1 - u)`. -/
def convectiveFisherReaction (u : ℝ) : ℝ := u * (1 - u)

/-- Defining equality for `Papers.arxiv_2510_03420.convectiveFisherReaction`. -/
theorem convectiveFisherReaction_def (u : ℝ) : convectiveFisherReaction u = u * (1 - u) := rfl

@[simp, grind =]
theorem convectiveFisherReaction_apply (u : ℝ) : convectiveFisherReaction u = u * (1 - u) := rfl

/-- `convectiveFisherReaction` coincides with `fisherReaction 1 1`. -/
theorem convectiveFisherReaction_eq_fisherReaction :
    convectiveFisherReaction = fisherReaction 1 1 := by ext u; simp; ring

/-- `convectiveFisherReaction` vanishes at `u = 0`. -/
theorem convectiveFisherReaction_zero : convectiveFisherReaction 0 = 0 := by simp

/-- `convectiveFisherReaction` is `ContDiff ℝ k` for every `k : ℕ∞ω`. -/
@[fun_prop]
theorem contDiff_convectiveFisherReaction {k : ℕ∞ω} :
    ContDiff ℝ k convectiveFisherReaction := by unfold convectiveFisherReaction; fun_prop

/-- Continuous PDE positivity for the convective Burgers–Fisher equation
`∂_t u + u ∂_x u = D(u) ∂_{xx} u + u(1 - u)` on `[a, b] × [0, T]`. -/
theorem convectiveFisher_pde_nonneg {D : ℝ → ℝ} {a b T : ℝ} {aBC bBC u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSol : IsClassicalConvDiffReactSol (fun w ↦ w) D convectiveFisherReaction a b T aBC bBC u₀ u)
    (hD : ∀ w, 0 ≤ D w) (hBC : ∀ t ∈ Icc 0 T, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    (hIC : ∀ x ∈ Icc a b, 0 ≤ u₀ x) : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T, 0 ≤ u x t :=
  convDiffReact_nonneg_of_contDiff_reaction hSol hD contDiff_convectiveFisherReaction
    convectiveFisherReaction_zero.ge hBC hIC

/-- Boundary-inwardness of the method-of-lines ODE system for the convective Burgers–Fisher PDE
(`C(u) = u`, `f(u) = u * (1 - u)`). -/
theorem isBoundaryInward_convectiveFisher_mol {D : ℝ → ℝ} {a b : ℝ} {M : ℕ} {aBC bBC : ℝ → ℝ}
    (hab : a < b) (hD0 : 0 ≤ D 0) (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) :
    IsBoundaryInward (molRHS (fun w ↦ w) D convectiveFisherReaction a b M aBC bBC) :=
  isBoundaryInward_molRHS hab le_rfl hD0 convectiveFisherReaction_zero.ge hBC

end CanonicalModels

/-! ## 4. MOL Production–Destruction Decomposition and Space-Time Generalized NSFD -/

section MOLProdDestAndNSFD

/-- **Method-of-lines production–destruction system** on `M - 1` interior spatial nodes, built from
nonnegative decompositions `(C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C` and
`(D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D` together with a scalar reaction splitting
`f_pos(w) - w * g_react(w) = f(w)` (`w > 0`), including `+ 2 * D_pos(u_i) / Δx^2` in `g_i(t, u)`. -/
noncomputable def molProdDest {C D f C_pos C_neg D_pos D_neg f_pos g_react : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} {aBC bBC : ℝ → ℝ} (hab : a < b)
    (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) : ProductionDestructionSystem (M - 1) where
  f i t u :=
    let dx := molGridStep a b M
    C_neg (u i) * (u i / dx) + C_pos (u i) * (molLeftNeighbor aBC t u i / dx) +
      D_pos (u i) * ((molRightNeighbor bBC t u i + molLeftNeighbor aBC t u i) / dx ^ 2) +
      D_neg (u i) * (2 * u i / dx ^ 2) + f_pos (u i)
  g i t u :=
    let dx := molGridStep a b M
    C_pos (u i) / dx + (C_neg (u i) / u i) * (molLeftNeighbor aBC t u i / dx) +
      D_neg (u i) * ((molRightNeighbor bBC t u i + molLeftNeighbor aBC t u i) / (u i * dx ^ 2)) +
      2 * D_pos (u i) / dx ^ 2 + g_react (u i)
  f_nonneg i t ht u hu := by
    have hdx : 0 < molGridStep a b M := molGridStep_pos hab (by have := i.isLt; omega)
    have hui : 0 < u i := mem_interior_nonnegOrthant_iff.mp hu i
    have hu_nn := interior_nonnegOrthant_subset_nonnegOrthant (M - 1) hu
    have hleft := molLeftNeighbor_nonneg (hBC t ht).1 hu_nn i
    have hright := molRightNeighbor_nonneg (hBC t ht).2 hu_nn i
    have hCp := (mem_nonnegDecomposition_iff.mp hC).1 (u i) hui
    have hCn := (mem_nonnegDecomposition_iff.mp hC).2.1 (u i) hui
    have hDp := (mem_nonnegDecomposition_iff.mp hD).1 (u i) hui
    have hDn := (mem_nonnegDecomposition_iff.mp hD).2.1 (u i) hui
    have hfp := (hf (u i) hui).1; positivity
  g_nonneg i t ht u hu := by
    have hdx : 0 < molGridStep a b M := molGridStep_pos hab (by have := i.isLt; omega)
    have hui : 0 < u i := mem_interior_nonnegOrthant_iff.mp hu i
    have hu_nn := interior_nonnegOrthant_subset_nonnegOrthant (M - 1) hu
    have hleft := molLeftNeighbor_nonneg (hBC t ht).1 hu_nn i
    have hright := molRightNeighbor_nonneg (hBC t ht).2 hu_nn i
    have hCp := (mem_nonnegDecomposition_iff.mp hC).1 (u i) hui
    have hCn := (mem_nonnegDecomposition_iff.mp hC).2.1 (u i) hui
    have hDp := (mem_nonnegDecomposition_iff.mp hD).1 (u i) hui
    have hDn := (mem_nonnegDecomposition_iff.mp hD).2.1 (u i) hui
    have hgr := (hf (u i) hui).2.1; positivity

/-- Defining equality for `Papers.arxiv_2510_03420.molProdDest`. -/
theorem molProdDest_def {C D f C_pos C_neg D_pos D_neg f_pos g_react : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} {aBC bBC : ℝ → ℝ} (hab : a < b)
    (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) :
    molProdDest hab hC hD hf hBC =
      { f := fun i t u ↦
          let dx := molGridStep a b M
          C_neg (u i) * (u i / dx) + C_pos (u i) * (molLeftNeighbor aBC t u i / dx) +
            D_pos (u i) *
              ((molRightNeighbor bBC t u i + molLeftNeighbor aBC t u i) / dx ^ 2) +
            D_neg (u i) * (2 * u i / dx ^ 2) + f_pos (u i)
        g := fun i t u ↦
          let dx := molGridStep a b M
          C_pos (u i) / dx + (C_neg (u i) / u i) * (molLeftNeighbor aBC t u i / dx) +
            D_neg (u i) *
              ((molRightNeighbor bBC t u i + molLeftNeighbor aBC t u i) / (u i * dx ^ 2)) +
            2 * D_pos (u i) / dx ^ 2 + g_react (u i)
        f_nonneg := (molProdDest hab hC hD hf hBC).f_nonneg
        g_nonneg := (molProdDest hab hC hD hf hBC).g_nonneg } := rfl

@[simp, grind =]
theorem molProdDest_f {C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} (hab : a < b) (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    (i : Fin (M - 1)) (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    (molProdDest hab hC hD hf hBC).f i t u =
      C_neg (u i) * (u i / molGridStep a b M) +
        C_pos (u i) * (molLeftNeighbor aBC t u i / molGridStep a b M) +
        D_pos (u i) *
          ((molRightNeighbor bBC t u i + molLeftNeighbor aBC t u i) / (molGridStep a b M) ^ 2) +
        D_neg (u i) * (2 * u i / (molGridStep a b M) ^ 2) + f_pos (u i) := rfl

@[simp, grind =]
theorem molProdDest_g {C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} (hab : a < b) (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    (i : Fin (M - 1)) (t : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    (molProdDest hab hC hD hf hBC).g i t u =
      C_pos (u i) / molGridStep a b M +
        (C_neg (u i) / u i) * (molLeftNeighbor aBC t u i / molGridStep a b M) +
        D_neg (u i) * ((molRightNeighbor bBC t u i + molLeftNeighbor aBC t u i) /
          (u i * (molGridStep a b M) ^ 2)) +
        2 * D_pos (u i) / (molGridStep a b M) ^ 2 + g_react (u i) := rfl

/-- **Exact consistency of `molProdDest` with `molRHS`**: on `ℝ × interior (ODE.nonnegOrthant
(Fin (M - 1)))`, `(molProdDest hab hC hD hf hBC).rhs t u` equals `molRHS C D f a b M aBC bBC t u`.
-/
theorem molProdDest_rhs_eq {C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} (hab : a < b) (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) (t : ℝ)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ interior (ODE.nonnegOrthant (Fin (M - 1)))) :
    (molProdDest hab hC hD hf hBC).rhs t u = molRHS C D f a b M aBC bBC t u := by
  ext i
  have hdx_ne : molGridStep a b M ≠ 0 := (molGridStep_pos hab (by have := i.isLt; omega)).ne'
  have hui : 0 < u i := mem_interior_nonnegOrthant_iff.mp hu i
  have hui_ne : u i ≠ 0 := hui.ne'
  have hC_eq := (mem_nonnegDecomposition_iff.mp hC).2.2 (u i) hui
  have hD_eq := (mem_nonnegDecomposition_iff.mp hD).2.2 (u i) hui
  have hf_eq := (hf (u i) hui).2.2
  rw [ProductionDestructionSystem.rhs_apply, molProdDest_f, molProdDest_g, molRHS_apply,
    ← hC_eq, ← hD_eq, ← hf_eq]
  field_simp [hdx_ne, hui_ne]; ring

/-- **Counterexample to omitting the diagonal diffusion term `+ 2 * D_pos(u_i) / Δx^2`**:
for the linear heat equation `∂_t u = ∂_{xx} u` (`C = 0`, `D = 1`, `f = 0`) on `[0, 1]` with `M = 2`
(`Δx = 1/2`), homogeneous Dirichlet boundary conditions `aBC = bBC = 0`, nonnegative decompositions
`(C_+, C_-) = (0, 0)`, `(D_+, D_-) = (1, 0)`, `f_pos = g_react = 0`, and positive interior state
`u = ![1] ∈ interior (ODE.nonnegOrthant (Fin 1))`, the destruction expression `G₀_printed` omitting
`2 * D_pos(u 0) / dx^2` yields `F₀ - u 0 * G₀_printed = 0`, whereas
`molRHS C D f 0 1 2 aBC bBC 0 u 0 = -8`. -/
theorem mol_printed_G_missing_diffusion_diag :
    let C : ℝ → ℝ := fun _ ↦ 0; let D : ℝ → ℝ := fun _ ↦ 1; let f : ℝ → ℝ := fun _ ↦ 0
    let C_pos : ℝ → ℝ := fun _ ↦ 0; let C_neg : ℝ → ℝ := fun _ ↦ 0
    let D_pos : ℝ → ℝ := fun _ ↦ 1; let D_neg : ℝ → ℝ := fun _ ↦ 0
    let f_pos : ℝ → ℝ := fun _ ↦ 0; let g_react : ℝ → ℝ := fun _ ↦ 0
    let aBC : ℝ → ℝ := fun _ ↦ 0; let bBC : ℝ → ℝ := fun _ ↦ 0
    let dx : ℝ := molGridStep 0 1 2
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let F₀ : ℝ := C_neg (u 0) * (u 0 / dx) +
      C_pos (u 0) * (molLeftNeighbor (M := 2) aBC 0 u 0 / dx) +
      D_pos (u 0) * ((molRightNeighbor (M := 2) bBC 0 u 0 +
        molLeftNeighbor (M := 2) aBC 0 u 0) / dx ^ 2) +
      D_neg (u 0) * (2 * u 0 / dx ^ 2) + f_pos (u 0)
    let G₀_printed : ℝ := C_pos (u 0) / dx +
      (C_neg (u 0) / u 0) * (molLeftNeighbor (M := 2) aBC 0 u 0 / dx) +
      D_neg (u 0) * ((molRightNeighbor (M := 2) bBC 0 u 0 +
        molLeftNeighbor (M := 2) aBC 0 u 0) / (u 0 * dx ^ 2)) + g_react (u 0)
    (C_pos, C_neg) ∈ NonnegDecomposition univ C ∧
      (D_pos, D_neg) ∈ NonnegDecomposition univ D ∧
      (∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w) ∧
      u ∈ interior (ODE.nonnegOrthant (Fin 1)) ∧ F₀ - u 0 * G₀_printed = 0 ∧
      molRHS C D f 0 1 2 aBC bBC 0 u 0 = -8 ∧
      F₀ - u 0 * G₀_printed ≠ molRHS C D f 0 1 2 aBC bBC 0 u 0 := by
  intro C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC dx u F₀ G₀_printed
  have hu0 : u 0 = 1 := rfl
  have hleft0 : molLeftNeighbor (M := 2) aBC 0 u 0 = 0 := by simp [aBC]
  have hright0 : molRightNeighbor (M := 2) bBC 0 u 0 = 0 := by simp [bBC]
  have hdx_val : dx = 1 / 2 := by dsimp only [dx]; rw [molGridStep_def]; norm_num
  have hF_sub : F₀ - u 0 * G₀_printed = 0 := by
    dsimp only [F₀, G₀_printed, C_pos, C_neg, D_pos, D_neg, f_pos, g_react]
    rw [hu0, hleft0, hright0, hdx_val]; norm_num
  have hmol_val : molRHS C D f 0 1 2 aBC bBC 0 u 0 = -8 := by
    rw [molRHS_apply]
    change -C (u 0) * (u 0 - molLeftNeighbor (M := 2) aBC 0 u 0) / dx +
      D (u 0) * (molRightNeighbor (M := 2) bBC 0 u 0 - 2 * u 0 +
        molLeftNeighbor (M := 2) aBC 0 u 0) / dx ^ 2 + f (u 0) = -8
    dsimp only [C, D, f]; rw [hu0, hleft0, hright0, hdx_val]; norm_num
  refine ⟨mem_nonnegDecomposition_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ by dsimp [C_pos, C_neg, C]; ring⟩,
    mem_nonnegDecomposition_iff.mpr ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl,
      fun _ _ ↦ by dsimp [D_pos, D_neg, D]; ring⟩,
    fun _ _ ↦ ⟨le_rfl, le_rfl, by dsimp [f_pos, g_react, f]; ring⟩, ?_, hF_sub, hmol_val,
    by rw [hF_sub, hmol_val]; norm_num⟩
  rw [mem_interior_nonnegOrthant_iff]; intro i; fin_cases i; exact zero_lt_one

private theorem trajectoryJet_congr_on_interior {n : ℕ}
    {F₁ F₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (heq : ∀ s : ℝ, ∀ z ∈ interior (ODE.nonnegOrthant (Fin n)), F₁ s z = F₂ s z)
    (i : Fin n) (t : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    trajectoryJet F₁ i t y = trajectoryJet F₂ i t y := by
  rw [trajectoryJet_apply, trajectoryJet_apply]
  rw [show (fun s ↦ F₁ s y i) = (fun s ↦ F₂ s y i) from
    funext fun s ↦ congrArg (fun v ↦ v i) (heq s y hy)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hray_cont : Continuous (fun r : ℝ ↦ y + r • EuclideanSpace.single j (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hray0 : y + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) ∈
      interior (ODE.nonnegOrthant (Fin n)) := by simpa only [zero_smul, add_zero] using hy
  have hev_mem : ∀ᶠ r in 𝓝 (0 : ℝ),
      y + r • EuclideanSpace.single j (1 : ℝ) ∈ interior (ODE.nonnegOrthant (Fin n)) :=
    hray_cont.continuousAt.eventually ((isOpen_interior_nonnegOrthant n).mem_nhds hray0)
  have hev_fn : (fun r : ℝ ↦ F₁ t (y + r • EuclideanSpace.single j (1 : ℝ)) i) =ᶠ[𝓝 0]
      (fun r : ℝ ↦ F₂ t (y + r • EuclideanSpace.single j (1 : ℝ)) i) :=
    hev_mem.mono fun r hr ↦ congrArg (fun v ↦ v i) (heq t _ hr)
  rw [coordPartial_def, coordPartial_def, hev_fn.deriv_eq, heq t y hy]

private theorem molProdDest_nonnegDecomp_transfer
    {C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} (hab : a < b) (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t) {κ : Fin (M - 1) → ℝ}
    {A B : Fin (M - 1) → ℝ → EuclideanSpace ℝ (Fin (M - 1)) → ℝ} {i : Fin (M - 1)}
    (hAB : (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain (M - 1))
        (fun p ↦ trajectoryJet (molRHS C D f a b M aBC bBC) i p.1 p.2 / (2 * κ i))) :
    (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain (M - 1))
        (fun p ↦ trajectoryJet (molProdDest hab hC hD hf hBC).rhs i p.1 p.2 / (2 * κ i)) := by
  obtain ⟨hA_nn, hB_nn, hdiff⟩ := mem_nonnegDecomposition_iff.mp hAB
  refine mem_nonnegDecomposition_iff.mpr ⟨hA_nn, hB_nn, fun p hp ↦ ?_⟩
  rw [trajectoryJet_congr_on_interior (fun s _ hz ↦ molProdDest_rhs_eq hab hC hD hf hBC s hz)
    i p.1 (mem_posTimeStateDomain_iff.mp hp).2]
  exact hdiff p hp

private theorem norm_molGenNSFDStep_local_error_isBigO
    {C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} (hab : a < b) (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    {ϕ : Fin (M - 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin (M - 1)) → ℝ}
    {φ : Fin (M - 1) → ℝ → ℝ} {κ : Fin (M - 1) → ℝ}
    {A B : Fin (M - 1) → ℝ → EuclideanSpace ℝ (Fin (M - 1)) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin (M - 1))} {t : ℝ}
    (ht : 0 ≤ t) (hyt : y t ∈ interior (ODE.nonnegOrthant (Fin (M - 1))))
    (hϕ : ∀ i, IsDenominatorFun (ϕ i))
    (hϕ2 : ∀ i, iteratedDeriv 2 (fun h ↦ ϕ i h t (y t)) 0 =
      2 * (molProdDest hab hC hD hf hBC).g i t (y t))
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain (M - 1))
        (fun p ↦ trajectoryJet (molRHS C D f a b M aBC bBC) i p.1 p.2 / (2 * κ i)))
    (hϕ_cd : ∀ i, ContDiffAt ℝ 3 (fun h ↦ ϕ i h t (y t)) 0)
    (hφ_cd : ∀ i, ContDiffAt ℝ 2 (φ i) 0) (hy_cd : ∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (molRHS C D f a b M aBC bBC s (y s)) s)
    (hF_diff : ∀ i, DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦
      molRHS C D f a b M aBC bBC p.1 p.2 i) (t, y t)) :
    (fun h ↦ ‖genNSFDStep (molProdDest hab hC hD hf hBC) ϕ φ A B h t (y t) - y (t + h)‖)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  let S : ProductionDestructionSystem (M - 1) := molProdDest hab hC hD hf hBC
  have hrhs_eq : ∀ s : ℝ, ∀ z ∈ interior (ODE.nonnegOrthant (Fin (M - 1))),
      S.rhs s z = molRHS C D f a b M aBC bBC s z :=
    fun s _ hz ↦ molProdDest_rhs_eq hab hC hD hf hBC s hz
  have hy_mem_ev : ∀ᶠ s in 𝓝 t, y s ∈ interior (ODE.nonnegOrthant (Fin (M - 1))) :=
    hy_sol.self_of_nhds.continuousAt.eventually
      ((isOpen_interior_nonnegOrthant (M - 1)).mem_nhds hyt)
  have hy_sol_S : ∀ᶠ s in 𝓝 t, HasDerivAt y (S.rhs s (y s)) s :=
    (hy_sol.and hy_mem_ev).mono fun s ⟨hs_d, hs_mem⟩ ↦ (hrhs_eq s (y s) hs_mem).symm ▸ hs_d
  have hU_open : IsOpen ((univ : Set ℝ) ×ˢ interior (ODE.nonnegOrthant (Fin (M - 1)))) :=
    isOpen_univ.prod (isOpen_interior_nonnegOrthant (M - 1))
  have hF_diff_S : ∀ i, DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ S.rhs p.1 p.2 i) (t, y t) := fun i ↦ by
    refine (hF_diff i).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds ⟨trivial, hyt⟩] with p hp
    exact congrArg (fun v ↦ v i) (hrhs_eq p.1 p.2 hp.2)
  exact norm_genNSFDStep_local_error_isBigO ht hyt hϕ hϕ2 hφ
    (fun i ↦ molProdDest_nonnegDecomp_transfer hab hC hD hf hBC (hAB i))
    hϕ_cd hφ_cd hy_cd hy_sol_S hF_diff_S

/-- **Space-time MOL generalized NSFD positivity and consistency (exponential denominators)**:
applying the generalized second-order NSFD method with exponential denominators `expDenom` to
`molProdDest` yields an unconditionally positivity-preserving fully discrete space-time scheme whose
temporal local truncation error along every `C^3` positive trajectory of `molRHS` is `O(h^3)` as
`h → 0⁺`. -/
theorem molGenNSFD_positivity_and_order_two
    {C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} (hab : a < b) (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    {φ : Fin (M - 1) → ℝ → ℝ} {κ : Fin (M - 1) → ℝ}
    {A B : Fin (M - 1) → ℝ → EuclideanSpace ℝ (Fin (M - 1)) → ℝ}
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain (M - 1))
        (fun p ↦ trajectoryJet (molRHS C D f a b M aBC bBC) i p.1 p.2 / (2 * κ i))) :
    let S := molProdDest hab hC hD hf hBC
    let ϕ : Fin (M - 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin (M - 1)) → ℝ := fun i ↦ expDenom (S.g i)
    IsPositivityPreserving (genNSFDStep S ϕ φ A B) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin (M - 1))) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin (M - 1))) →
        (∀ i, ContDiffAt ℝ 2 (φ i) 0) → (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (molRHS C D f a b M aBC bBC s (y s)) s) →
        (∀ i, DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦
          molRHS C D f a b M aBC bBC p.1 p.2 i) (t, y t)) →
        (fun h ↦ ‖genNSFDStep S ϕ φ A B h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  ⟨isPositivityPreserving_of_theorem2
      (fun i ↦ isDenominatorFun_expDenom ((molProdDest hab hC hD hf hBC).g i)) hφ
      (fun i ↦ molProdDest_nonnegDecomp_transfer hab hC hD hf hBC (hAB i)),
    fun y t ht hyt hφ_cd hy_cd hy_sol hF_diff ↦
      norm_molGenNSFDStep_local_error_isBigO hab hC hD hf hBC ht hyt
        (fun _ ↦ isDenominatorFun_expDenom _) (fun _ ↦ iteratedDeriv_two_expDenom_zero _ t (y t))
        hφ hAB (fun _ ↦ (contDiff_expDenom _ t (y t)).contDiffAt) hφ_cd hy_cd hy_sol hF_diff⟩

/-- **Space-time MOL generalized NSFD positivity and consistency (polynomial denominators)**:
applying the generalized second-order NSFD method with quadratic polynomial denominators `polyDenom`
to `molProdDest` likewise yields unconditional positivity preservation and `O(h^3)` temporal local
truncation error along every `C^3` positive trajectory of `molRHS`. -/
theorem molGenNSFD_polyDenom_positivity_and_order_two
    {C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC : ℝ → ℝ}
    {a b : ℝ} {M : ℕ} (hab : a < b) (hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C)
    (hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D)
    (hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w)
    (hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t)
    {φ : Fin (M - 1) → ℝ → ℝ} {κ : Fin (M - 1) → ℝ}
    {A B : Fin (M - 1) → ℝ → EuclideanSpace ℝ (Fin (M - 1)) → ℝ}
    (hφ : ∀ i, IsWeightFun (φ i) (κ i))
    (hAB : ∀ i, (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ A i p.1 p.2,
      fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦ B i p.1 p.2) ∈
      NonnegDecomposition (posTimeStateDomain (M - 1))
        (fun p ↦ trajectoryJet (molRHS C D f a b M aBC bBC) i p.1 p.2 / (2 * κ i))) :
    let S := molProdDest hab hC hD hf hBC
    let ϕ : Fin (M - 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin (M - 1)) → ℝ := fun i ↦ polyDenom (S.g i)
    IsPositivityPreserving (genNSFDStep S ϕ φ A B) ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin (M - 1))) (t : ℝ),
        0 ≤ t → y t ∈ interior (ODE.nonnegOrthant (Fin (M - 1))) →
        (∀ i, ContDiffAt ℝ 2 (φ i) 0) → (∀ i, ContDiffAt ℝ 3 (fun s ↦ y s i) t) →
        (∀ᶠ s in 𝓝 t, HasDerivAt y (molRHS C D f a b M aBC bBC s (y s)) s) →
        (∀ i, DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (M - 1)) ↦
          molRHS C D f a b M aBC bBC p.1 p.2 i) (t, y t)) →
        (fun h ↦ ‖genNSFDStep S ϕ φ A B h t (y t) - y (t + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3)) :=
  ⟨isPositivityPreserving_of_theorem2
      (fun i ↦ isDenominatorFun_polyDenom ((molProdDest hab hC hD hf hBC).g_nonneg i)) hφ
      (fun i ↦ molProdDest_nonnegDecomp_transfer hab hC hD hf hBC (hAB i)),
    fun y t ht hyt hφ_cd hy_cd hy_sol hF_diff ↦
      norm_molGenNSFDStep_local_error_isBigO hab hC hD hf hBC ht hyt
        (fun i ↦ isDenominatorFun_polyDenom ((molProdDest hab hC hD hf hBC).g_nonneg i))
        (fun _ ↦ iteratedDeriv_two_polyDenom_zero _ t (y t)) hφ hAB
        (fun _ ↦ (contDiff_polyDenom _ t (y t)).contDiffAt) hφ_cd hy_cd hy_sol hF_diff⟩

/-- **Non-degenerate joint witness for `mol_mem_nonnegOrthant` and
`molGenNSFD_positivity_and_order_two`**: on the convective Burgers–Fisher equation (`C(w) = w`,
`D(w) = 1`, `f = convectiveFisherReaction`) over `[0, 1]` with `M = 3` (`2` interior nodes) and
boundary data `aBC = bBC = 1`, the stationary positive trajectory `u(t) = (1, 1)` stays in
`ODE.nonnegOrthant (Fin 2)` via `mol_mem_nonnegOrthant`, and the decomposition `(id, 0)` /
`(1, 0)` on `(0, ∞)`, `f_pos = g_react = id`, `φ = idWeight`, and `(A, B) = quadNonnegDecomp _`
yields unconditional positivity preservation and `O(h^3)` local truncation error via
`molGenNSFD_positivity_and_order_two`. -/
theorem molGenNSFD_positive_witness :
    let C : ℝ → ℝ := id
    let D : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := convectiveFisherReaction
    let C_pos : ℝ → ℝ := id
    let C_neg : ℝ → ℝ := fun _ ↦ 0
    let D_pos : ℝ → ℝ := fun _ ↦ 1
    let D_neg : ℝ → ℝ := fun _ ↦ 0
    let f_pos : ℝ → ℝ := id
    let g_react : ℝ → ℝ := id
    let aBC : ℝ → ℝ := fun _ ↦ 1
    let bBC : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → EuclideanSpace ℝ (Fin (3 - 1)) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    have hC : (C_pos, C_neg) ∈ NonnegDecomposition (Ioi 0) C :=
      mem_nonnegDecomposition_iff.mpr ⟨fun _ hw ↦ hw.le, fun _ _ ↦ le_rfl, fun _ _ ↦ sub_zero _⟩
    have hD : (D_pos, D_neg) ∈ NonnegDecomposition (Ioi 0) D :=
      mem_nonnegDecomposition_iff.mpr
        ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ _ ↦ sub_zero _⟩
    have hf : ∀ w > 0, 0 ≤ f_pos w ∧ 0 ≤ g_react w ∧ f_pos w - w * g_react w = f w :=
      fun w hw ↦ ⟨hw.le, hw.le, by
        dsimp only [f_pos, g_react, f, id]; rw [convectiveFisherReaction_apply]; ring⟩
    have hBC : ∀ t ≥ 0, 0 ≤ aBC t ∧ 0 ≤ bBC t := fun _ _ ↦ ⟨zero_le_one, zero_le_one⟩
    let S := molProdDest (M := 3) zero_lt_one hC hD hf hBC
    let ϕ : Fin (3 - 1) → ℝ → ℝ → EuclideanSpace ℝ (Fin (3 - 1)) → ℝ := fun i ↦ expDenom (S.g i)
    let φ : Fin (3 - 1) → ℝ → ℝ := fun _ ↦ idWeight
    let κ : Fin (3 - 1) → ℝ := fun _ ↦ 1
    let jet : Fin (3 - 1) → ℝ × EuclideanSpace ℝ (Fin (3 - 1)) → ℝ :=
      fun i p ↦ trajectoryJet (molRHS C D f 0 1 3 aBC bBC) i p.1 p.2 / (2 * κ i)
    let A : Fin (3 - 1) → ℝ → EuclideanSpace ℝ (Fin (3 - 1)) → ℝ :=
      fun i t y ↦ (quadNonnegDecomp (jet i)).1 (t, y)
    let B : Fin (3 - 1) → ℝ → EuclideanSpace ℝ (Fin (3 - 1)) → ℝ :=
      fun i t y ↦ (quadNonnegDecomp (jet i)).2 (t, y)
    (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ ODE.nonnegOrthant (Fin (3 - 1))) ∧
      IsPositivityPreserving (genNSFDStep S ϕ φ A B) ∧
      (fun h ↦ ‖genNSFDStep S ϕ φ A B h 0 (u 0) - u (0 + h)‖) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  intro C D f C_pos C_neg D_pos D_neg f_pos g_react aBC bBC u hC hD hf hBC S ϕ φ κ jet A B
  let u₀ : ℝ → ℝ := fun _ ↦ 1
  have hrhs_zero : ∀ t : ℝ, molRHS C D f 0 1 3 aBC bBC t (u t) = 0 := fun t ↦ by
    ext i
    have hu_i : u t i = 1 := rfl
    have hl : molLeftNeighbor (M := 3) aBC t (u t) i = 1 := by
      fin_cases i
      · simp [aBC]
      · simp; rfl
    have hr : molRightNeighbor (M := 3) bBC t (u t) i = 1 := by
      fin_cases i
      · simp; rfl
      · simp [bBC]
    rw [molRHS_apply, hu_i, hl, hr, PiLp.zero_apply]
    dsimp only [C, D, f]; rw [id_eq, convectiveFisherReaction_apply]; ring
  have hu_sol : ∀ t : ℝ, HasDerivAt u (molRHS C D f 0 1 3 aBC bBC t (u t)) t := fun t ↦ by
    rw [hrhs_zero t]; exact hasDerivAt_const t _
  have hmem := mol_mem_nonnegOrthant (C := C) (D := D) (f := f) (aBC := aBC) (bBC := bBC)
    (u₀ := u₀) (a := 0) (b := 1) (T := 1) (M := 3) (u := u)
    zero_lt_one contDiff_id contDiff_const contDiff_convectiveFisherReaction
    le_rfl zero_le_one convectiveFisherReaction_zero.ge
    continuousOn_const continuousOn_const (fun _ _ ↦ ⟨zero_le_one, zero_le_one⟩)
    (fun _ _ ↦ zero_le_one) continuousOn_const (fun t _ ↦ hu_sol t) (fun _ ↦ rfl)
  have hnsfd := molGenNSFD_positivity_and_order_two (C := C) (D := D) (f := f)
    (C_pos := C_pos) (C_neg := C_neg) (D_pos := D_pos) (D_neg := D_neg)
    (f_pos := f_pos) (g_react := g_react) (aBC := aBC) (bBC := bBC)
    (a := 0) (b := 1) (M := 3) zero_lt_one hC hD hf hBC
    (φ := φ) (κ := κ) (A := A) (B := B)
    (fun _ ↦ isWeightFun_idWeight)
    (fun i ↦ quadNonnegDecomp_mem_nonnegDecomposition (posTimeStateDomain (3 - 1)) _)
  have hu0_int : u 0 ∈ interior (ODE.nonnegOrthant (Fin (3 - 1))) :=
    mem_interior_nonnegOrthant_iff.mpr fun _ ↦ zero_lt_one
  have hF_diff : ∀ i : Fin (3 - 1), DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin (3 - 1)) ↦
        molRHS C D f 0 1 3 aBC bBC p.1 p.2 i) ((0 : ℝ), u 0) := by
    let p₀ : ℝ × EuclideanSpace ℝ (Fin (3 - 1)) := ((0 : ℝ), u 0)
    have hproj : ∀ j : Fin (3 - 1),
        DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin (3 - 1)) ↦ p.2 j) p₀ := fun j ↦
      (ContinuousLinearMap.differentiableAt
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (3 - 1)) j).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (3 - 1))))) :
        DifferentiableAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin (3 - 1)) ↦ p.2 j) p₀)
    intro i
    have hleft_diff : DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin (3 - 1)) ↦
          molLeftNeighbor (M := 3) aBC p.1 p.2 i) p₀ := by
      fin_cases i
      · simp only [molLeftNeighbor_def]; exact differentiableAt_const _
      · simp only [molLeftNeighbor_def]; exact hproj ⟨0, by omega⟩
    have hright_diff : DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin (3 - 1)) ↦
          molRightNeighbor (M := 3) bBC p.1 p.2 i) p₀ := by
      fin_cases i
      · simp only [molRightNeighbor_def]; exact hproj ⟨1, by omega⟩
      · simp only [molRightNeighbor_def]; exact differentiableAt_const _
    simp only [molRHS_apply, C, D, f, id_eq, convectiveFisherReaction_apply, div_eq_mul_inv]
    have hc1 := ((hproj i).neg.mul ((hproj i).sub hleft_diff)).mul_const (molGridStep 0 1 3)⁻¹
    have hd1 :=
      (((hright_diff.sub ((hproj i).const_mul 2)).add hleft_diff).const_mul 1).mul_const
        (molGridStep 0 1 3 ^ 2)⁻¹
    have hf1 := (hproj i).mul ((differentiableAt_const (1 : ℝ)).sub (hproj i))
    exact (hc1.add hd1).add hf1
  exact ⟨hmem, hnsfd.1, hnsfd.2 u 0 le_rfl hu0_int (fun _ ↦ contDiff_idWeight.contDiffAt)
    (fun _ ↦ contDiff_const.contDiffAt) (Eventually.of_forall hu_sol) hF_diff⟩

end MOLProdDestAndNSFD

end Papers.arxiv_2510_03420

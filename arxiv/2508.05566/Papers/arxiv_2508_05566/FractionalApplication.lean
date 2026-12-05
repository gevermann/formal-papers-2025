module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gopinath Janardhanan, Gunaseelan Mani,
Nancy Delaila John Kennedy, and Yaé Ulrich Gaba, "On Fixed Point Theorems in Bipolar Metric
Spaces Involving Polynomial-Type Contractions", arXiv:2508.05566 (v1),
https://arxiv.org/abs/2508.05566. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.DirichletGreen
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2508_05566.AlmostPolynomialContraction
public import Papers.arxiv_2508_05566.PolynomialContraction

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic

/-!
# Application to Caputo Fractional Dirichlet Boundary-Value Problems

This module formalizes Section 5 ("Application to Fractional Calculus") of Janardhanan, Mani,
John Kennedy, and Gaba (`arXiv:2508.05566v1`) on canonical continuous-function and fractional
calculus carriers:

1. **Function-space bipolar carriers on $C([0, 1], \mathbb{R})$**: uniform-metric supremum bridges
   (`dist_continuousMap_Icc_eq_sSup`, `dist_continuousMap_Icc_eq_supNormIcc`) and the complete
   bipolar metric space `(nonnegContinuousCone, nonposContinuousCone, dist)` with central
   intersection `{0}`.
2. **Section 5 discrepancy counterexamples**: genuine-carrier counterexamples for sub-first-order
   ($0 < \beta < 1$) overdetermination under two-point Dirichlet boundary conditions, the literal
   swapped/unnormalized Green's kernel at $q = 2$, sign-changing of the Caputo Dirichlet Green's
   kernel for $1 < q < 2$, and non-uniqueness of fixed points when absolute values are omitted in
   the kernel integral bound.
3. **Repaired Caputo Green's kernel and Hammerstein contractions**: joint continuity and sharp
   $L^\infty$-$L^1$ bound $\int_0^1 |G_q(\rho, \eta)|\,\mathrm{d}\eta \le 1 / \Gamma(q + 1) \le 1$
   for $q > 1$, the continuous-kernel Hammerstein operator `hammersteinIccMap` on
   $C([0, 1], \mathbb{R})$, its polynomial and almost-polynomial contraction fixed-point theorems,
   and its covariant/contravariant sign-cone companions on
   `(nonnegContinuousCone, nonposContinuousCone)`.
4. **Caputo Dirichlet BVP equivalence and existence-uniqueness**: exact equivalence between the
   order-$q$ ($1 < q < 2$) two-point Caputo Dirichlet boundary-value problem (requiring explicit
   differentiability of $I_{0^+}^{2 - q}(g' - g'(0))$ on $(0, 1)$ so the Caputo derivative never
   relies on totalized `deriv = 0`) and the Green's integral equation, unconditional existence and
   uniqueness for Lipschitz nonlinearities with $\sigma \in (0, 1)$, and a concrete non-zero
   nonlinear instantiation at $q = 3 / 2$.

## Main declarations

- `Papers.arxiv_2508_05566.nonnegContinuousCone`,
  `Papers.arxiv_2508_05566.nonposContinuousCone`,
  `Papers.arxiv_2508_05566.isBipolarMetric_nonneg_nonpos_cone`,
  `Papers.arxiv_2508_05566.isComplete_nonneg_nonpos_cone`: nonnegative and nonpositive
  continuous-function poles in $C([0, 1], \mathbb{R})$ forming a complete bipolar metric space
  under `dist`.
- `Papers.arxiv_2508_05566.literalCaputoGreen`, `Papers.arxiv_2508_05566.caputoDirichletGreen`,
  `Papers.arxiv_2508_05566.continuousOn_caputoDirichletGreen`,
  `Papers.arxiv_2508_05566.integral_abs_caputoDirichletGreen_le_inv_gamma`,
  `Papers.arxiv_2508_05566.integral_abs_caputoDirichletGreen_le_one`: literal and repaired Caputo
  Dirichlet Green's kernels, joint continuity on $[0, 1]^2$, and $L^\infty$-$L^1$ norm bounds.
- `Papers.arxiv_2508_05566.errata_thm5_1_subfirst_order_overdetermined_counterexample`,
  `Papers.arxiv_2508_05566.errata_thm5_1_literal_green_boundary_counterexample`,
  `Papers.arxiv_2508_05566.caputoDirichletGreen_neg_at_zero`,
  `Papers.arxiv_2508_05566.errata_thm5_1_signed_kernel_nonunique_counterexample`: genuine-carrier
  counterexamples documenting the statement discrepancies in Section 5 of `arXiv:2508.05566v1`.
- `Papers.arxiv_2508_05566.hammersteinIccMap`,
  `Papers.arxiv_2508_05566.isCovariantBanachContraction_hammersteinIccMap`,
  `Papers.arxiv_2508_05566.isCovariantPolyContraction_hammersteinIccMap`,
  `Papers.arxiv_2508_05566.isCentralWeaklyPicard_hammersteinIccMap`,
  `Papers.arxiv_2508_05566.existsUnique_fixedPt_hammersteinIccMap`,
  `Papers.arxiv_2508_05566.isCovariantBanachContraction_hammersteinIccMap_signCones`,
  `Papers.arxiv_2508_05566.isContravariantBanachContraction_hammersteinIccMap_signCones`:
  continuous-kernel Hammerstein operator, global contraction fixed-point theorem, and sign-cone
  companions.
- `Papers.arxiv_2508_05566.caputoDerivOrderTwo`, `Papers.arxiv_2508_05566.caputoDerivC1`,
  `Papers.arxiv_2508_05566.IsCaputoC1DifferentiableOnIoo`,
  `Papers.arxiv_2508_05566.caputoDerivC1_eq_caputoDerivOrderTwo`,
  `Papers.arxiv_2508_05566.caputoDirichletBVP_iff_integral_eq`,
  `Papers.arxiv_2508_05566.existsUnique_solution_caputoDirichletBVP`,
  `Papers.arxiv_2508_05566.existsUnique_solution_caputoDirichletBVP_three_halves_sin`: order-$q$
  Caputo derivatives, differentiability guard, BVP–integral equivalence, unconditional
  existence-uniqueness, and concrete nonlinear witness.

## Source correspondence

- `bipolar-poly.tex` (`arXiv:2508.05566v1`), Section 5
  (lines 750–800):
  - Function-space uniform metric and sign cones (lines 751, 756):
    `dist_continuousMap_Icc_eq_sSup`, `dist_continuousMap_Icc_eq_supNormIcc`,
    `nonnegContinuousCone`, `nonposContinuousCone`, `isBipolarMetric_nonneg_nonpos_cone`,
    `isComplete_nonneg_nonpos_cone`.
  - Caputo fractional derivative and Dirichlet Green's kernel (lines 752–768):
    `caputoDerivOrderTwo`, `caputoDerivC1`, `IsCaputoC1DifferentiableOnIoo`,
    `literalCaputoGreen`, `caputoDirichletGreen`, `caputoDirichletBVP_iff_integral_eq`.
  - Section 5 main theorem (lines 769–799):
    `isCovariantBanachContraction_hammersteinIccMap`,
    `isCovariantPolyContraction_hammersteinIccMap`,
    `isCentralWeaklyPicard_hammersteinIccMap`, `existsUnique_fixedPt_hammersteinIccMap`,
    `existsUnique_solution_caputoDirichletBVP`,
    `existsUnique_solution_caputoDirichletBVP_three_halves_sin`,
    `errata_thm5_1_subfirst_order_overdetermined_counterexample`,
    `errata_thm5_1_literal_green_boundary_counterexample`,
    `errata_thm5_1_signed_kernel_nonunique_counterexample`.

## Formalization Notes

In Section 5 of `arXiv:2508.05566v1`, three statement-level adjustments are needed:
1. **Fractional order $1 < q < 2$ vs. $\beta < 1$ (lines 759–761, 775–776)**: a sub-first-order
   ($0 < \beta < 1$) Caputo differential equation with two homogeneous Dirichlet boundary
   conditions $g(0) = g(1) = 0$ is overdetermined
   (`errata_thm5_1_subfirst_order_overdetermined_counterexample`). The Green's kernel
   uses $(1 - \eta)^{q - 1}$ and $(\rho - \eta)^{q - 1}$ of order $1 < q < 2$, where two-point
   Dirichlet boundary conditions are well-posed.
2. **Branch ordering and $1 / \Gamma(q)$ normalization in $\breve{A}$ (lines 763–767)**: in the
   displayed piecewise definition of $\breve{A}(\rho, \eta)$, the causal term
   $-(\rho - \eta)^{q - 1}$ appears on $0 \le \rho \le \eta \le 1$ without $1 / \Gamma(q)$ rather
   than on $0 \le \eta \le \rho \le 1$ divided by $\Gamma(q)$, violating $g(1) = 0$ at $q = 2$
   (`errata_thm5_1_literal_green_boundary_counterexample`).
3. **Absolute value on the kernel in Condition (2) (lines 772, 790)**: for $1 < q < 2$, the
   Caputo Dirichlet Green's kernel takes negative values (`caputoDirichletGreen_neg_at_zero`), and
   omitting $|\cdot|$ inside
   $\sup_{\rho \in [0, 1]} \int_0^1 |\breve{A}(\rho, \eta)|\,\mathrm{d}\eta \le 1$ permits signed
   kernels with distinct fixed points (`errata_thm5_1_signed_kernel_nonunique_counterexample`).
   With $|\cdot|$ restored, the repaired Caputo Dirichlet Green's kernel automatically satisfies
   $\int_0^1 |G_q(\rho, \eta)|\,\mathrm{d}\eta \le 1 / \Gamma(q + 1) \le 1$ for every $q > 1$.
-/

@[expose] public section

open PaperLib.BipolarMetric Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2508_05566

/-! ### Function-Space Bipolar Carriers on $C([0, 1], \mathbb{R})$ -/

/-- On $C([0, 1], \mathbb{R})$, `dist e f` equals $\sup_{\rho \in [0, 1]} |e(\rho) - f(\rho)|$. -/
theorem dist_continuousMap_Icc_eq_sSup (e f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    dist e f = sSup ((fun ρ : Set.Icc (0 : ℝ) 1 ↦ |e ρ - f ρ|) '' Set.univ) := by
  have hne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hbdd : BddAbove ((fun ρ : Set.Icc (0 : ℝ) 1 ↦ |e ρ - f ρ|) '' Set.univ) :=
    (isCompact_univ.image (e.continuous.sub f.continuous).abs).bddAbove
  refine le_antisymm (ContinuousMap.dist_le_iff_of_nonempty.mpr fun ρ ↦ ?_)
    (csSup_le (Set.univ_nonempty.image _) ?_)
  · rw [Real.dist_eq]; exact le_csSup hbdd ⟨ρ, mem_univ ρ, rfl⟩
  · rintro _ ⟨ρ, _, rfl⟩; dsimp only; rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist ρ

/-- Bridge between `dist` on $C([0, 1], \mathbb{R})$ and `ODE.supNormIcc 0 1` on ambient functions
agreeing with `e` and `f` on $[0, 1]$. -/
theorem dist_continuousMap_Icc_eq_supNormIcc (e f : C(Set.Icc (0 : ℝ) 1, ℝ))
    {u v : ℝ → ℝ} (hu : ∀ ρ : Set.Icc (0 : ℝ) 1, u ρ.1 = e ρ)
    (hv : ∀ ρ : Set.Icc (0 : ℝ) 1, v ρ.1 = f ρ) :
    dist e f = ODE.supNormIcc 0 1 (fun t ↦ u t - v t) := by
  rw [dist_continuousMap_Icc_eq_sSup, ODE.supNormIcc_def]; congr 1; ext y; constructor
  · rintro ⟨ρ, _, rfl⟩; refine ⟨ρ.1, ρ.2, ?_⟩; dsimp only; rw [hu ρ, hv ρ]
  · rintro ⟨t, ht, rfl⟩; refine ⟨⟨t, ht⟩, mem_univ _, ?_⟩; dsimp only; rw [hu ⟨t, ht⟩, hv ⟨t, ht⟩]

/-- The cone of pointwise nonnegative continuous functions on $[0, 1]$. -/
def nonnegContinuousCone : Set C(Set.Icc (0 : ℝ) 1, ℝ) := {e | ∀ ρ, 0 ≤ e ρ}

lemma nonnegContinuousCone_def :
    nonnegContinuousCone = {e : C(Set.Icc (0 : ℝ) 1, ℝ) | ∀ ρ, 0 ≤ e ρ} := rfl

@[simp, grind =] lemma mem_nonnegContinuousCone_iff {e : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    e ∈ nonnegContinuousCone ↔ ∀ ρ, 0 ≤ e ρ := Iff.rfl

/-- The cone of pointwise nonpositive continuous functions on $[0, 1]$. -/
def nonposContinuousCone : Set C(Set.Icc (0 : ℝ) 1, ℝ) := {f | ∀ ρ, f ρ ≤ 0}

lemma nonposContinuousCone_def :
    nonposContinuousCone = {f : C(Set.Icc (0 : ℝ) 1, ℝ) | ∀ ρ, f ρ ≤ 0} := rfl

@[simp, grind =] lemma mem_nonposContinuousCone_iff {f : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    f ∈ nonposContinuousCone ↔ ∀ ρ, f ρ ≤ 0 := Iff.rfl

/-- `nonnegContinuousCone` is closed in $C([0, 1], \mathbb{R})$. -/
theorem isClosed_nonnegContinuousCone : IsClosed nonnegContinuousCone := by
  rw [show nonnegContinuousCone =
      ⋂ ρ : Set.Icc (0 : ℝ) 1, {e : C(Set.Icc (0 : ℝ) 1, ℝ) | 0 ≤ e ρ} by ext e; simp]
  exact isClosed_iInter fun ρ ↦ isClosed_le continuous_const (continuous_eval_const ρ)

/-- `nonposContinuousCone` is closed in $C([0, 1], \mathbb{R})$. -/
theorem isClosed_nonposContinuousCone : IsClosed nonposContinuousCone := by
  rw [show nonposContinuousCone =
      ⋂ ρ : Set.Icc (0 : ℝ) 1, {f : C(Set.Icc (0 : ℝ) 1, ℝ) | f ρ ≤ 0} by ext f; simp]
  exact isClosed_iInter fun ρ ↦ isClosed_le (continuous_eval_const ρ) continuous_const

@[simp] theorem nonnegContinuousCone_inter_nonposContinuousCone :
    nonnegContinuousCone ∩ nonposContinuousCone = ({0} : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  ext g; simp only [mem_inter_iff, mem_nonnegContinuousCone_iff, mem_nonposContinuousCone_iff,
    mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ by ext ρ; exact le_antisymm (h2 ρ) (h1 ρ), fun h ↦ by subst h; simp⟩

/-- `(nonnegContinuousCone, nonposContinuousCone, dist)` is a bipolar metric space. -/
theorem isBipolarMetric_nonneg_nonpos_cone :
    IsBipolarMetric nonnegContinuousCone nonposContinuousCone
      (dist : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ) :=
  isBipolarMetric_dist ⟨0, fun _ ↦ le_rfl⟩ ⟨0, fun _ ↦ le_rfl⟩

/-- `(nonnegContinuousCone, nonposContinuousCone, dist)` is a complete bipolar metric space. -/
theorem isComplete_nonneg_nonpos_cone :
    IsComplete nonnegContinuousCone nonposContinuousCone
      (dist : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ) :=
  IsComplete.of_isClosed_metricSpace isClosed_nonnegContinuousCone isClosed_nonposContinuousCone

/-! ### Literal and Repaired Caputo Green's Kernels and Section 5 Counterexamples -/

/-- Piecewise kernel $\breve{A}(\rho, \eta)$ placing $-(\rho - \eta)^{q - 1}$ on $\rho \le \eta$
without $1 / \Gamma(q)$ normalization. -/
noncomputable def literalCaputoGreen (q ρ η : ℝ) : ℝ :=
  if ρ ≤ η then ρ * (1 - η) ^ (q - 1) - (ρ - η) ^ (q - 1)
  else ρ * (1 - η) ^ (q - 1) / Real.Gamma q

lemma literalCaputoGreen_def (q ρ η : ℝ) :
    literalCaputoGreen q ρ η =
      if ρ ≤ η then ρ * (1 - η) ^ (q - 1) - (ρ - η) ^ (q - 1)
      else ρ * (1 - η) ^ (q - 1) / Real.Gamma q := rfl

/-- Caputo two-point Dirichlet Green's kernel of fractional order $q$ on $[0, 1]^2$:
$G_q(\rho, \eta) = (\rho (1 - \eta)^{q - 1} - (\rho - \eta)^{q - 1}) / \Gamma(q)$ for
$\eta \le \rho$, and $\rho (1 - \eta)^{q - 1} / \Gamma(q)$ for $\rho < \eta$. -/
noncomputable def caputoDirichletGreen (q ρ η : ℝ) : ℝ :=
  if η ≤ ρ then (ρ * (1 - η) ^ (q - 1) - (ρ - η) ^ (q - 1)) / Real.Gamma q
  else ρ * (1 - η) ^ (q - 1) / Real.Gamma q

lemma caputoDirichletGreen_def (q ρ η : ℝ) :
    caputoDirichletGreen q ρ η =
      if η ≤ ρ then (ρ * (1 - η) ^ (q - 1) - (ρ - η) ^ (q - 1)) / Real.Gamma q
      else ρ * (1 - η) ^ (q - 1) / Real.Gamma q := rfl

/-- Lower-triangular branch ($\eta \le \rho$) of `caputoDirichletGreen`. -/
theorem caputoDirichletGreen_of_le (q : ℝ) {ρ η : ℝ} (h : η ≤ ρ) :
    caputoDirichletGreen q ρ η =
      (ρ * (1 - η) ^ (q - 1) - (ρ - η) ^ (q - 1)) / Real.Gamma q := by
  simp [caputoDirichletGreen_def, h]

/-- Strict upper-triangular branch ($\rho < \eta$) of `caputoDirichletGreen`. -/
theorem caputoDirichletGreen_of_lt (q : ℝ) {ρ η : ℝ} (h : ρ < η) :
    caputoDirichletGreen q ρ η = ρ * (1 - η) ^ (q - 1) / Real.Gamma q := by
  simp [caputoDirichletGreen_def, not_le.mpr h]

/-- Closed upper-triangular branch ($\rho \le \eta$) of `caputoDirichletGreen` for
$q > 1$. -/
theorem caputoDirichletGreen_of_ge {q ρ η : ℝ} (hq : 1 < q) (h : ρ ≤ η) :
    caputoDirichletGreen q ρ η = ρ * (1 - η) ^ (q - 1) / Real.Gamma q := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [caputoDirichletGreen_of_le q le_rfl, sub_self, Real.zero_rpow (by linarith), sub_zero]
  · exact caputoDirichletGreen_of_lt q hlt

@[simp, grind =] theorem caputoDirichletGreen_zero_left {q η : ℝ} (hq : 1 < q) (hη : 0 ≤ η) :
    caputoDirichletGreen q 0 η = 0 := by
  rw [caputoDirichletGreen_of_ge hq hη, zero_mul, zero_div]

@[simp, grind =] theorem caputoDirichletGreen_one_left (q : ℝ) {η : ℝ} (hη : η ≤ 1) :
    caputoDirichletGreen q 1 η = 0 := by
  rw [caputoDirichletGreen_of_le q hη, one_mul, sub_self, zero_div]

private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

/-- At classical second order $q = 2$, `caputoDirichletGreen 2` coincides identically with
`ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) 0 1`. -/
theorem caputoDirichletGreen_two_eq_profileGreenKernel (ρ η : ℝ) :
    caputoDirichletGreen 2 ρ η =
      ODE.profileGreenKernel (ODE.fractionalPowerProfile 2) 0 1 ρ η := by
  by_cases h : η ≤ ρ
  · rw [caputoDirichletGreen_of_le 2 h, ODE.profileGreenKernel_of_le _ 0 1 h]
    simp only [ODE.fractionalPowerProfile_two, sub_zero, div_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, gamma_two_eq_one]
  · rw [caputoDirichletGreen_of_lt 2 (lt_of_not_ge h),
      ODE.profileGreenKernel_of_lt _ 0 1 (lt_of_not_ge h)]
    simp only [ODE.fractionalPowerProfile_two, sub_zero, div_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, gamma_two_eq_one]

/-- For every sub-first-order $0 < \beta < 1$, the constant continuous nonlinearity
$\omega(\rho, x) = 1$ satisfies $|\omega(\rho, x) - \omega(\rho, y)| \le \sigma |x - y|$ for every
$\sigma \in (0, 1)$, yet no $C^1$ function $g$ on $[0, 1]$ satisfies $g(0) = g(1) = 0$ and
$({}^C D_{0^+}^\beta g)(\rho) + 1 = 0$ on $(0, 1)$. -/
theorem errata_thm5_1_subfirst_order_overdetermined_counterexample {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let ω : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
    Continuous (Function.uncurry ω) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ,
        |ω ρ x - ω ρ y| ≤ σ * |x - y|) ∧
      ¬ ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 0 ∧
          ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, caputoDeriv β 0 g ρ + ω ρ (g ρ) = 0 := by
  dsimp only; refine ⟨continuous_const, fun σ hσ _ _ x y ↦ ?_, ?_⟩
  · rw [sub_self, abs_zero]; exact mul_nonneg hσ.1.le (abs_nonneg _)
  · rintro ⟨g, hg_diff, hg0, hg1, hode⟩
    have hlhs : riemannLiouvilleIntegral β 0 (caputoDeriv β 0 g) 1 = 0 := by
      rw [riemannLiouvilleIntegral_caputoDeriv hβ0 hβ1 hg_diff ⟨zero_le_one, le_rfl⟩,
        hg1, hg0, sub_self]
    rw [show riemannLiouvilleIntegral β 0 (caputoDeriv β 0 g) 1 =
          riemannLiouvilleIntegral β 0 (fun _ ↦ (-1 : ℝ)) 1 from
        riemannLiouvilleIntegral_congr fun ρ hρ ↦ by linarith [hode ρ hρ],
      riemannLiouvilleIntegral_const hβ0 zero_le_one (-1 : ℝ),
      sub_zero, Real.one_rpow, smul_eq_mul] at hlhs
    exact mul_ne_zero (one_div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne') (by norm_num) hlhs

/-- At $q = 2$ with constant source $1$, `literalCaputoGreen` evaluates at $\rho = 1$ to
$\int_0^1 \breve{A}(1, \eta)\,\mathrm{d}\eta = \frac{1}{2} \ne 0$, violating $g(1) = 0$. -/
theorem errata_thm5_1_literal_green_boundary_counterexample :
    (∫ η in (0 : ℝ)..1, literalCaputoGreen 2 1 η) = 1 / 2 ∧
      (∫ η in (0 : ℝ)..1, literalCaputoGreen 2 1 η) ≠ 0 := by
  have heval : (∫ η in (0 : ℝ)..1, literalCaputoGreen 2 1 η) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      show (∫ η in Ioo (0 : ℝ) 1, literalCaputoGreen 2 1 η) = ∫ η in Ioo (0 : ℝ) 1, (1 - η) from
        setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ by
          rw [literalCaputoGreen_def, ite_eq_right (not_le.mpr hη.2),
            show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, gamma_two_eq_one, one_mul, div_one],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  exact ⟨heval, heval ▸ by norm_num⟩

/-- Sign change of the Caputo Dirichlet Green's kernel for $1 < q < 2$: for every
$\rho \in (0, 1)$, $G_q(\rho, 0) = (\rho - \rho^{q - 1}) / \Gamma(q) < 0$. -/
theorem caputoDirichletGreen_neg_at_zero {q ρ : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) : caputoDirichletGreen q ρ 0 < 0 := by
  rw [caputoDirichletGreen_of_le q hρ.1.le, sub_zero, sub_zero, Real.one_rpow, mul_one]
  have hlt : ρ < ρ ^ (q - 1) := by
    conv_lhs => rw [← Real.rpow_one ρ]
    exact Real.rpow_lt_rpow_of_exponent_gt hρ.1 hρ.2 (by linarith)
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (Real.Gamma_pos_of_pos (by linarith))

private lemma abs_clamp_sub_le (x y : ℝ) :
    |max (-1 : ℝ) (min 1 x) - max (-1 : ℝ) (min 1 y)| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have hmax : ∀ a b : ℝ, |max (-1) a - max (-1) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total (-1) a with ha | ha <;> rcases le_total (-1) b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax (min 1 x) (min 1 y)).trans (hmin x y)

/-- Without absolute values around the kernel in the integral bound, the continuous negative kernel
$K(\rho, \eta) = -2$ and continuous $\frac{1}{2}$-Lipschitz nonlinearity
$\omega(\eta, x) = -\frac{1}{2}\max(-1, \min(1, x))$ satisfy $\int_0^1 K(\rho, \eta)\,\mathrm{d}\eta
= -2 \le 1$, yet both constant maps $0$ and $1$ in $C([0, 1], \mathbb{R})$ are distinct fixed
points of the Hammerstein integral operator. -/
theorem errata_thm5_1_signed_kernel_nonunique_counterexample :
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ (-2 : ℝ)
    let ω : ℝ → ℝ → ℝ := fun _ x ↦ -(1 / 2 : ℝ) * max (-1) (min 1 x)
    ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Continuous (Function.uncurry ω) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω ρ x - ω ρ y| ≤ (1 / 2 : ℝ) * |x - y|) ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, K ρ η) ≤ 1) ∧
      (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ≠ 1 ∧
      (∀ ρ : Set.Icc (0 : ℝ) 1,
        (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ρ =
          ∫ η in (0 : ℝ)..1, K ρ.1 η * ω η ((0 : C(Set.Icc (0 : ℝ) 1, ℝ))
            ⟨max 0 (min 1 η), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)) ∧
      (∀ ρ : Set.Icc (0 : ℝ) 1,
        (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) ρ =
          ∫ η in (0 : ℝ)..1, K ρ.1 η * ω η ((1 : C(Set.Icc (0 : ℝ) 1, ℝ))
            ⟨max 0 (min 1 η), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)) := by
  dsimp only
  refine ⟨continuousOn_const, ?_, ?_, fun _ _ ↦ by norm_num, zero_ne_one,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · exact continuous_const.mul (continuous_const.max (continuous_const.min continuous_snd))
  · intro _ _ x y
    rw [show -(1 / 2 : ℝ) * max (-1) (min 1 x) - -(1 / 2 : ℝ) * max (-1) (min 1 y) =
        -(1 / 2 : ℝ) * (max (-1) (min 1 x) - max (-1) (min 1 y)) by ring,
      abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (abs_clamp_sub_le x y) (by norm_num)

/-! ### Continuity, $L^\infty$-$L^1$ Bounds, and Hammerstein Contractions -/

/-- Joint continuity of `caputoDirichletGreen q` on $[0, 1] \times [0, 1]$ for all
$q > 1$. -/
theorem continuousOn_caputoDirichletGreen {q : ℝ} (hq : 1 < q) :
    ContinuousOn (Function.uncurry (caputoDirichletGreen q))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    (p.1 * (1 - p.2) ^ (q - 1) - (max (p.1 - p.2) 0) ^ (q - 1)) / Real.Gamma q
  have hq0 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (((continuous_fst.mul ((continuous_const.sub continuous_snd).rpow_const fun _ ↦ Or.inr hq0)).sub
      (((continuous_fst.sub continuous_snd).max continuous_const).rpow_const
        fun _ ↦ Or.inr hq0)).div_const _).continuousOn
  refine hg.congr fun p _ ↦ ?_
  dsimp only [Function.uncurry, g]
  by_cases hle : p.2 ≤ p.1
  · rw [caputoDirichletGreen_of_le q hle, max_eq_left (sub_nonneg.mpr hle)]
  · rw [caputoDirichletGreen_of_lt q (lt_of_not_ge hle),
      max_eq_right (sub_nonpos.mpr (lt_of_not_ge hle).le), Real.zero_rpow (by linarith), sub_zero]

/-- Pointwise envelope bound for `caputoDirichletGreen`: for $q > 1$ and
$\rho, \eta \in [0, 1]$, $|G_q(\rho, \eta)| \le \frac{(1 - \eta)^{q - 1}}{\Gamma(q)}$. -/
theorem abs_caputoDirichletGreen_le {q ρ η : ℝ} (hq : 1 < q)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    |caputoDirichletGreen q ρ η| ≤ (1 - η) ^ (q - 1) / Real.Gamma q := by
  have hG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos (by linarith)
  have hpow_nn : 0 ≤ (1 - η) ^ (q - 1) := Real.rpow_nonneg (sub_nonneg.mpr hη.2) _
  have hprod_le : ρ * (1 - η) ^ (q - 1) ≤ (1 - η) ^ (q - 1) := mul_le_of_le_one_left hpow_nn hρ.2
  have hprod_nn : 0 ≤ ρ * (1 - η) ^ (q - 1) := mul_nonneg hρ.1 hpow_nn
  by_cases hle : η ≤ ρ
  · rw [caputoDirichletGreen_of_le q hle, abs_div, abs_of_pos hG]
    refine div_le_div_of_nonneg_right ?_ hG.le
    have hcausal_nn : 0 ≤ (ρ - η) ^ (q - 1) := Real.rpow_nonneg (sub_nonneg.mpr hle) _
    have hcausal_le : (ρ - η) ^ (q - 1) ≤ (1 - η) ^ (q - 1) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hle) (sub_le_sub_right hρ.2 η) (sub_nonneg.mpr hq.le)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [caputoDirichletGreen_of_lt q (lt_of_not_ge hle), abs_div,
      abs_of_nonneg (mul_nonneg hρ.1 hpow_nn), abs_of_pos hG]
    exact div_le_div_of_nonneg_right hprod_le hG.le

/-- Sharp $L^\infty$-$L^1$ bound for the Caputo Dirichlet Green's kernel: for all $q > 1$ and
$\rho \in [0, 1]$, $\int_0^1 |G_q(\rho, \eta)|\,\mathrm{d}\eta \le \frac{1}{\Gamma(q + 1)}$. -/
theorem integral_abs_caputoDirichletGreen_le_inv_gamma {q ρ : ℝ} (hq : 1 < q)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (∫ η in (0 : ℝ)..1, |caputoDirichletGreen q ρ η|) ≤ 1 / Real.Gamma (q + 1) := by
  have hint_slice : IntervalIntegrable (fun η ↦ |caputoDirichletGreen q ρ η|) volume 0 1 :=
    (((continuousOn_caputoDirichletGreen hq).comp
      (continuousOn_const.prodMk continuousOn_id) fun η hη ↦
        ⟨hρ, hη⟩).abs).intervalIntegrable_of_Icc zero_le_one
  have hint_dom : IntervalIntegrable (fun η : ℝ ↦ (1 - η) ^ (q - 1) / Real.Gamma q) volume 0 1 :=
    ((((continuous_const.sub continuous_id).rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr hq.le)).div_const _).continuousOn).intervalIntegrable_of_Icc
      zero_le_one
  have hr1 := riemannLiouvilleIntegral_const (E := ℝ) (by linarith : 0 < q)
    (zero_le_one : (0 : ℝ) ≤ 1) (1 : ℝ)
  rw [sub_zero, Real.one_rpow, smul_eq_mul, mul_one] at hr1
  refine (intervalIntegral.integral_mono_on zero_le_one hint_slice hint_dom
    fun η hη ↦ abs_caputoDirichletGreen_le hq hρ hη).trans_eq ?_
  rw [← hr1, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul, mul_one]

private lemma one_le_gamma_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.Gamma x := by
  have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rwa [gamma_two_eq_one] at hmono

/-- For all $q > 1$ and $\rho \in [0, 1]$, $\int_0^1 |G_q(\rho, \eta)|\,\mathrm{d}\eta \le 1$. -/
theorem integral_abs_caputoDirichletGreen_le_one {q ρ : ℝ} (hq : 1 < q)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (∫ η in (0 : ℝ)..1, |caputoDirichletGreen q ρ η|) ≤ 1 := by
  have hG1 : 1 ≤ Real.Gamma (q + 1) := one_le_gamma_of_two_le (by linarith)
  exact (integral_abs_caputoDirichletGreen_le_inv_gamma hq hρ).trans
    (div_le_one_of_le₀ hG1 (by linarith))

/-- Clamping map from $\mathbb{R}$ onto `Set.Icc (0 : ℝ) 1` sending
$\eta \mapsto \max(0, \min(1, \eta))$. -/
def clampUnitIcc (η : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 η), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clampUnitIcc_def (η : ℝ) :
    clampUnitIcc η = ⟨max 0 (min 1 η), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ :=
  rfl

@[simp, grind =] lemma coe_clampUnitIcc (η : ℝ) : (clampUnitIcc η : ℝ) = max 0 (min 1 η) := rfl

@[simp] lemma clampUnitIcc_of_mem {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    clampUnitIcc η = ⟨η, hη⟩ := by
  ext; simp [clampUnitIcc_def, min_eq_right hη.2, max_eq_right hη.1]

/-- `clampUnitIcc` is continuous on $\mathbb{R}$. -/
theorem continuous_clampUnitIcc : Continuous clampUnitIcc :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma continuous_integral_Icc_of_continuousOn {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    Continuous (fun ρ : Set.Icc (0 : ℝ) 1 ↦ ∫ η in (0 : ℝ)..1, H ρ.1 η) := by
  let Ψ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun p ↦ H p.1.1 p.2.1
  have hΨ_unif : UniformContinuous Ψ := CompactSpace.uniformContinuous_of_continuous
    (hH.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun p ↦ ⟨p.1.2, p.2.2⟩)
  rw [Metric.continuous_iff]; intro ρ₀ ε hε
  rcases Metric.uniformContinuous_iff.mp hΨ_unif (ε / 2) (half_pos hε) with ⟨δ, hδ, hΨ_δ⟩
  refine ⟨δ, hδ, fun ρ hdist ↦ ?_⟩
  have hslice_ρ : ContinuousOn (fun η ↦ H ρ.1 η) (Set.Icc 0 1) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun η hη ↦ ⟨ρ.2, hη⟩
  have hslice_ρ₀ : ContinuousOn (fun η ↦ H ρ₀.1 η) (Set.Icc 0 1) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun η hη ↦ ⟨ρ₀.2, hη⟩
  have hint_ρ : IntervalIntegrable (fun η ↦ H ρ.1 η) volume 0 1 :=
    hslice_ρ.intervalIntegrable_of_Icc zero_le_one
  have hint_ρ₀ : IntervalIntegrable (fun η ↦ H ρ₀.1 η) volume 0 1 :=
    hslice_ρ₀.intervalIntegrable_of_Icc zero_le_one
  have hint_diff : IntervalIntegrable (fun η ↦ |H ρ.1 η - H ρ₀.1 η|) volume 0 1 :=
    (hslice_ρ.sub hslice_ρ₀).abs.intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_ρ hint_ρ₀]
  calc |∫ η in (0 : ℝ)..1, (H ρ.1 η - H ρ₀.1 η)|
      ≤ ∫ η in (0 : ℝ)..1, |H ρ.1 η - H ρ₀.1 η| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_diff
          (intervalIntegrable_const (μ := volume) (c := ε / 2)) fun η hη ↦ ?_
        have hd : dist (ρ, (⟨η, hη⟩ : Set.Icc (0 : ℝ) 1)) (ρ₀, ⟨η, hη⟩) < δ := by
          simpa [Prod.dist_eq] using hdist
        exact (Real.dist_eq _ _ ▸ hΨ_δ hd).le
    _ = ε / 2 := by rw [intervalIntegral.integral_const]; norm_num
    _ < ε := half_lt_self hε

/-- Continuity of the Hammerstein integral expression in $\rho \in [0, 1]$. -/
theorem continuous_hammersteinIcc_integral {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    {ω : ℝ → ℝ → ℝ} (hω : Continuous (Function.uncurry ω))
    (e : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Continuous (fun ρ : Set.Icc (0 : ℝ) 1 ↦
      ∫ η in (0 : ℝ)..1, K ρ.1 η * ω η (e (clampUnitIcc η))) := by
  have h2 : Continuous (fun p : ℝ × ℝ ↦ ω p.2 (e (clampUnitIcc p.2))) :=
    hω.comp (continuous_snd.prodMk
      (e.continuous.comp (continuous_clampUnitIcc.comp continuous_snd)))
  exact continuous_integral_Icc_of_continuousOn (H := fun r η ↦
    K r η * ω η (e (clampUnitIcc η))) (hK.mul h2.continuousOn)

/-- Continuous-kernel Hammerstein integral operator on $C([0, 1], \mathbb{R})$:
$(F(e))(\rho) = \int_0^1 K(\rho, \eta)\,\omega(\eta, e(\eta))\,\mathrm{d}\eta$. -/
noncomputable def hammersteinIccMap (K : ℝ → ℝ → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (ω : ℝ → ℝ → ℝ) (hω : Continuous (Function.uncurry ω))
    (e : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun ρ := ∫ η in (0 : ℝ)..1, K ρ.1 η * ω η (e (clampUnitIcc η))
  continuous_toFun := continuous_hammersteinIcc_integral hK hω e

lemma hammersteinIccMap_def (K : ℝ → ℝ → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (ω : ℝ → ℝ → ℝ) (hω : Continuous (Function.uncurry ω))
    (e : C(Set.Icc (0 : ℝ) 1, ℝ)) (ρ : Set.Icc (0 : ℝ) 1) :
    hammersteinIccMap K hK ω hω e ρ =
      ∫ η in (0 : ℝ)..1, K ρ.1 η * ω η (e (clampUnitIcc η)) := rfl

@[simp, grind =] theorem hammersteinIccMap_apply (K : ℝ → ℝ → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (ω : ℝ → ℝ → ℝ) (hω : Continuous (Function.uncurry ω))
    (e : C(Set.Icc (0 : ℝ) 1, ℝ)) (ρ : Set.Icc (0 : ℝ) 1) :
    hammersteinIccMap K hK ω hω e ρ =
      ∫ η in (0 : ℝ)..1, K ρ.1 η * ω η (e (clampUnitIcc η)) := rfl

/-- When $u : \mathbb{R} \to \mathbb{R}$ represents $e \in C([0, 1], \mathbb{R})$ on $[0, 1]$,
`hammersteinIccMap K hK ω hω e ρ` equals
$\int_0^1 K(\rho, \eta)\,\omega(\eta, u(\eta))\,\mathrm{d}\eta$. -/
theorem hammersteinIccMap_apply_eq_integral (K : ℝ → ℝ → ℝ)
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (ω : ℝ → ℝ → ℝ) (hω : Continuous (Function.uncurry ω))
    (e : C(Set.Icc (0 : ℝ) 1, ℝ)) {u : ℝ → ℝ}
    (hu : ∀ η : Set.Icc (0 : ℝ) 1, u η.1 = e η) (ρ : Set.Icc (0 : ℝ) 1) :
    hammersteinIccMap K hK ω hω e ρ = ∫ η in (0 : ℝ)..1, K ρ.1 η * ω η (u η) := by
  rw [hammersteinIccMap_apply]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [uIcc_of_le zero_le_one] at hη; rw [clampUnitIcc_of_mem hη, ← hu ⟨η, hη⟩]

private lemma intervalIntegrable_kernel_mul_omega {K ω : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (e : C(Set.Icc (0 : ℝ) 1, ℝ))
    (ρ : Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun η ↦ K ρ.1 η * ω η (e (clampUnitIcc η))) volume 0 1 :=
  ((hK.comp (continuousOn_const.prodMk continuousOn_id) fun _ hη ↦ ⟨ρ.2, hη⟩).mul
    (hω.comp (continuous_id.prodMk
      (e.continuous.comp continuous_clampUnitIcc))).continuousOn).intervalIntegrable_of_Icc
    zero_le_one

/-- Core uniform Lipschitz estimate for `hammersteinIccMap` when $\omega$ is
$\sigma$-Lipschitz in its state variable and $\int_0^1 |K(\rho, \eta)|\,\mathrm{d}\eta \le 1$. -/
theorem dist_hammersteinIccMap_le {K ω : ℝ → ℝ → ℝ} {σ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (hσ0 : 0 ≤ σ)
    (hlip : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω η x - ω η y| ≤ σ * |x - y|)
    (hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |K ρ η|) ≤ 1)
    (e f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    dist (hammersteinIccMap K hK ω hω e) (hammersteinIccMap K hK ω hω f) ≤ σ * dist e f := by
  have hne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  rw [ContinuousMap.dist_le_iff_of_nonempty]; intro ρ
  rw [Real.dist_eq, hammersteinIccMap_apply, hammersteinIccMap_apply]
  have hint_e := intervalIntegrable_kernel_mul_omega hK hω e ρ
  have hint_f := intervalIntegrable_kernel_mul_omega hK hω f ρ
  have hint_K_abs : IntervalIntegrable (fun η ↦ |K ρ.1 η|) volume 0 1 :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id)
      fun η hη ↦ ⟨ρ.2, hη⟩).abs.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hint_e hint_f]
  calc |∫ η in (0 : ℝ)..1,
          (K ρ.1 η * ω η (e (clampUnitIcc η)) - K ρ.1 η * ω η (f (clampUnitIcc η)))|
      ≤ ∫ η in (0 : ℝ)..1,
          |K ρ.1 η * ω η (e (clampUnitIcc η)) - K ρ.1 η * ω η (f (clampUnitIcc η))| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ η in (0 : ℝ)..1, (σ * dist e f) * |K ρ.1 η| := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint_e.sub hint_f).abs
          (hint_K_abs.const_mul _) fun η hη ↦ ?_
        rw [← mul_sub, abs_mul]
        have hpt : |e (clampUnitIcc η) - f (clampUnitIcc η)| ≤ dist e f := by
          rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist (clampUnitIcc η)
        have hω_le : |ω η (e (clampUnitIcc η)) - ω η (f (clampUnitIcc η))| ≤ σ * dist e f :=
          (hlip η hη _ _).trans (mul_le_mul_of_nonneg_left hpt hσ0)
        exact (mul_le_mul_of_nonneg_left hω_le (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ = (σ * dist e f) * ∫ η in (0 : ℝ)..1, |K ρ.1 η| := intervalIntegral.integral_const_mul _ _
    _ ≤ (σ * dist e f) * 1 :=
        mul_le_mul_of_nonneg_left (hK1 ρ.1 ρ.2) (mul_nonneg hσ0 dist_nonneg)
    _ = σ * dist e f := mul_one _

/-- When $\omega$ is $\sigma$-Lipschitz ($\sigma \in (0, 1)$) and
$\sup_{\rho \in [0, 1]} \int_0^1 |K(\rho, \eta)|\,\mathrm{d}\eta \le 1$, `hammersteinIccMap` is a
covariant Banach contraction of factor $\sigma$ on `(univ, univ, dist)` in $C([0, 1], \mathbb{R})$.
-/
theorem isCovariantBanachContraction_hammersteinIccMap {K ω : ℝ → ℝ → ℝ} {σ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlip : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω η x - ω η y| ≤ σ * |x - y|)
    (hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |K ρ η|) ≤ 1) :
    IsCovariantBanachContraction Set.univ Set.univ dist σ (hammersteinIccMap K hK ω hω) :=
  ⟨hσ0.le, hσ1, ⟨mapsTo_univ _ _, mapsTo_univ _ _⟩,
    fun e _ f _ ↦ dist_hammersteinIccMap_le hK hω hσ0.le hlip hK1 e f⟩

/-- Under the Lipschitz and $L^\infty$-$L^1$ kernel bounds, `hammersteinIccMap` is a degree-$1$
covariant polynomial contraction on `(univ, univ, dist)` in $C([0, 1], \mathbb{R})$. -/
theorem isCovariantPolyContraction_hammersteinIccMap {K ω : ℝ → ℝ → ℝ} {σ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlip : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω η x - ω η y| ≤ σ * |x - y|)
    (hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |K ρ η|) ≤ 1) :
    IsCovariantPolyContraction (Set.univ : Set C(Set.Icc (0 : ℝ) 1, ℝ)) Set.univ dist σ 1
      (fun υ _ _ ↦ if υ = 0 then 0 else 1) (hammersteinIccMap K hK ω hω) :=
  isCovariantPolyContraction_of_isCovariantBanachContraction
    (isCovariantBanachContraction_hammersteinIccMap hK hω hσ0 hσ1 hlip hK1) hσ0

/-- Under the Lipschitz and $L^\infty$-$L^1$ kernel bounds, `hammersteinIccMap` is a covariant
almost polynomial contraction of degree $1$ and therefore a central weakly Picard operator on
$C([0, 1], \mathbb{R})$. -/
theorem isCentralWeaklyPicard_hammersteinIccMap {K ω : ℝ → ℝ → ℝ} {σ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlip : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω η x - ω η y| ≤ σ * |x - y|)
    (hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |K ρ η|) ≤ 1) :
    IsCentralWeaklyPicard (Set.univ : Set C(Set.Icc (0 : ℝ) 1, ℝ)) Set.univ dist
      (hammersteinIccMap K hK ω hω) := by
  have hban := isCovariantBanachContraction_hammersteinIccMap hK hω hσ0 hσ1 hlip hK1
  have hϑ : IsBipolarMetric (Set.univ : Set C(Set.Icc (0 : ℝ) 1, ℝ)) Set.univ dist :=
    isBipolarMetric_univ_dist
  have hapc : IsCovariantAlmostPolyContraction
      (Set.univ : Set C(Set.Icc (0 : ℝ) 1, ℝ)) Set.univ dist σ 1 (fun _ ↦ 1)
      (fun υ _ _ ↦ if υ = 0 then 0 else 1) (hammersteinIccMap K hK ω hω) := by
    refine isCovariantAlmostPolyContraction_of_const hσ0 hσ1 le_rfl
      ⟨mapsTo_univ _ _, mapsTo_univ _ _⟩ (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos) ?_
    intro e _ f _; simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, one_mul]
    have hle := dist_hammersteinIccMap_le hK hω hσ0.le hlip hK1 e f
    have hnn : 0 ≤ dist (hammersteinIccMap K hK ω hω e) f := dist_nonneg
    nlinarith
  exact isCentralWeaklyPicard_of_isCovariantAlmostPolyContraction hϑ
    (isComplete_univ_dist_iff.mpr inferInstance) ⟨0, mem_univ 0, mem_univ 0⟩ hapc
    (hban.isCovariantContinuous hϑ).isPicardContinuous
    (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) one_pos (fun _ _ _ _ ↦ by simp)

/-- For any continuous kernel $K$ on $[0, 1]^2$ with
$\sup_{\rho \in [0, 1]} \int_0^1 |K(\rho, \eta)|\,\mathrm{d}\eta \le 1$ and continuous nonlinearity
$\omega$ that is $\sigma$-Lipschitz in its state argument ($\sigma \in (0, 1)$),
`hammersteinIccMap K hK ω hω` has a unique fixed point $g^* \in C([0, 1], \mathbb{R})$, and every
Picard orbit converges uniformly to $g^*$. -/
theorem existsUnique_fixedPt_hammersteinIccMap {K ω : ℝ → ℝ → ℝ} {σ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlip : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω η x - ω η y| ≤ σ * |x - y|)
    (hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |K ρ η|) ≤ 1) :
    ∃! g : C(Set.Icc (0 : ℝ) 1, ℝ),
      Function.IsFixedPt (hammersteinIccMap K hK ω hω) g ∧
        ∀ g₀ : C(Set.Icc (0 : ℝ) 1, ℝ),
          Tendsto (fun n ↦ (hammersteinIccMap K hK ω hω)^[n] g₀) atTop (nhds g) := by
  have hϑ : IsBipolarMetric (Set.univ : Set C(Set.Icc (0 : ℝ) 1, ℝ)) Set.univ dist :=
    isBipolarMetric_univ_dist
  have hban := isCovariantBanachContraction_hammersteinIccMap hK hω hσ0 hσ1 hlip hK1
  have hpc := isCovariantPolyContraction_hammersteinIccMap hK hω hσ0 hσ1 hlip hK1
  rcases hpc.exists_fixedPt hϑ (isComplete_univ_dist_iff.mpr inferInstance)
    (hban.isCovariantContinuous hϑ) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) one_pos
    (fun _ _ _ _ ↦ by simp) with ⟨g, _, hg_fix, hg_uniq, hg_conv⟩
  refine ⟨g, ⟨hg_fix, fun g₀ ↦ ?_⟩, fun w ⟨hw_fix, _⟩ ↦ hg_uniq w (Or.inl (mem_univ w)) hw_fix⟩
  exact leftConvergesTo_dist_iff.mp (hg_conv (mem_univ g₀) (mem_univ g₀)).leftConvergesTo

/-- Covariant sign-cone companion on `(nonnegContinuousCone, nonposContinuousCone, dist)`: when
$K \ge 0$ on $[0, 1]^2$ and $\omega$ preserves nonnegativity and nonpositivity on $[0, 1]$,
`hammersteinIccMap K hK ω hω` is a covariant Banach contraction on the sign-cone bipolar space. -/
theorem isCovariantBanachContraction_hammersteinIccMap_signCones {K ω : ℝ → ℝ → ℝ} {σ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hK_nn : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K ρ η)
    (hω_nn : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → 0 ≤ ω η x)
    (hω_np : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, x ≤ 0 → ω η x ≤ 0)
    (hlip : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω η x - ω η y| ≤ σ * |x - y|)
    (hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |K ρ η|) ≤ 1) :
    IsCovariantBanachContraction nonnegContinuousCone nonposContinuousCone dist σ
      (hammersteinIccMap K hK ω hω) := by
  refine ⟨hσ0.le, hσ1, ⟨fun e he ρ ↦ ?_, fun f hf ρ ↦ ?_⟩,
    fun e _ f _ ↦ dist_hammersteinIccMap_le hK hω hσ0.le hlip hK1 e f⟩
  · rw [hammersteinIccMap_apply]
    exact intervalIntegral.integral_nonneg zero_le_one fun η hη ↦
      mul_nonneg (hK_nn ρ.1 ρ.2 η hη) (hω_nn η hη _ (he (clampUnitIcc η)))
  · rw [hammersteinIccMap_apply]
    simpa using intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_kernel_mul_omega hK hω f ρ)
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      fun η hη ↦ mul_nonpos_of_nonneg_of_nonpos (hK_nn ρ.1 ρ.2 η hη)
        (hω_np η hη _ (hf (clampUnitIcc η)))

/-- Contravariant sign-cone companion on `(nonnegContinuousCone, nonposContinuousCone, dist)`: when
$K \ge 0$ on $[0, 1]^2$ and $\omega$ reverses signs on $[0, 1]$, `hammersteinIccMap K hK ω hω` is a
contravariant Banach contraction on `(nonnegContinuousCone, nonposContinuousCone, dist)`. -/
theorem isContravariantBanachContraction_hammersteinIccMap_signCones {K ω : ℝ → ℝ → ℝ} {σ : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hω : Continuous (Function.uncurry ω)) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hK_nn : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K ρ η)
    (hω_pn : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ x → ω η x ≤ 0)
    (hω_np : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, x ≤ 0 → 0 ≤ ω η x)
    (hlip : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω η x - ω η y| ≤ σ * |x - y|)
    (hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |K ρ η|) ≤ 1) :
    IsContravariantBanachContraction nonnegContinuousCone nonposContinuousCone dist σ
      (hammersteinIccMap K hK ω hω) := by
  refine ⟨hσ0.le, hσ1, ⟨fun e he ρ ↦ ?_, fun f hf ρ ↦ ?_⟩, fun e _ f _ ↦ ?_⟩
  · rw [hammersteinIccMap_apply]
    simpa using intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_kernel_mul_omega hK hω e ρ)
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      fun η hη ↦ mul_nonpos_of_nonneg_of_nonpos (hK_nn ρ.1 ρ.2 η hη)
        (hω_pn η hη _ (he (clampUnitIcc η)))
  · rw [hammersteinIccMap_apply]
    exact intervalIntegral.integral_nonneg zero_le_one fun η hη ↦
      mul_nonneg (hK_nn ρ.1 ρ.2 η hη) (hω_np η hη _ (hf (clampUnitIcc η)))
  · rw [dist_comm]; exact dist_hammersteinIccMap_le hK hω hσ0.le hlip hK1 e f

/-! ### Exact Caputo Fractional Dirichlet BVP Equivalence and Existence-Uniqueness (`1 < q < 2`) -/

/-- Classical order-$q$ ($1 < q < 2$) left-sided Caputo fractional derivative anchored at $a$:
$({}^C D_{a^+}^q g)(\rho) = ({}^C D_{a^+}^{q - 1} g')(\rho)$. -/
noncomputable def caputoDerivOrderTwo (q a : ℝ) (g : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  MeasureTheory.caputoDeriv (q - 1) a (deriv g) ρ

lemma caputoDerivOrderTwo_def (q a : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    caputoDerivOrderTwo q a g ρ = MeasureTheory.caputoDeriv (q - 1) a (deriv g) ρ := rfl

/-- Regularized $C^1([0, 1])$ order-$q$ ($1 < q < 2$) Caputo fractional derivative anchored at $0$:
$({}^C D_{0^+}^q g)(\rho) = D_{0^+}^{q - 1}(t \mapsto g'(t) - g'(0))(\rho)$ using
`derivWithin g (Set.Icc 0 1)`. -/
noncomputable def caputoDerivC1 (q : ℝ) (g : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  MeasureTheory.riemannLiouvilleDeriv (q - 1) 0
    (fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0) ρ

lemma caputoDerivC1_def (q : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    caputoDerivC1 q g ρ =
      MeasureTheory.riemannLiouvilleDeriv (q - 1) 0
        (fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0) ρ := rfl

/-- Domain differentiability guard for `caputoDerivC1`: asserts that the underlying
Riemann–Liouville fractional integral $I_{0^+}^{2 - q}(g' - g'(0))$ is genuinely differentiable on
$(0, 1)$, preventing `caputoDerivC1` from evaluating to $0$ via totalization of `deriv`. -/
def IsCaputoC1DifferentiableOnIoo (q : ℝ) (g : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ
    (riemannLiouvilleIntegral (1 - (q - 1)) 0
      (fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0))
    (Set.Ioo 0 1)

lemma isCaputoC1DifferentiableOnIoo_def (q : ℝ) (g : ℝ → ℝ) :
    IsCaputoC1DifferentiableOnIoo q g =
      DifferentiableOn ℝ
        (riemannLiouvilleIntegral (1 - (q - 1)) 0
          (fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0))
        (Set.Ioo 0 1) := rfl

@[simp, grind =] lemma isCaputoC1DifferentiableOnIoo_iff {q : ℝ} {g : ℝ → ℝ} :
    IsCaputoC1DifferentiableOnIoo q g ↔
      DifferentiableOn ℝ
        (riemannLiouvilleIntegral (1 - (q - 1)) 0
          (fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0))
        (Set.Ioo 0 1) := Iff.rfl

/-- Consistency of `caputoDerivC1` and `caputoDerivOrderTwo`: for $q < 2$, every function
$g : \mathbb{R} \to \mathbb{R}$ that is $C^2$ on $[0, 1]$ satisfies
`caputoDerivC1 q g ρ = caputoDerivOrderTwo q 0 g ρ` on $(0, 1)$. -/
theorem caputoDerivC1_eq_caputoDerivOrderTwo {q ρ : ℝ} {g : ℝ → ℝ}
    (hq2 : q < 2) (hg : ContDiffOn ℝ 2 g (Set.Icc 0 1)) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    caputoDerivC1 q g ρ = caputoDerivOrderTwo q 0 g ρ := by
  let φ : ℝ → ℝ := fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0
  have hφ_c1 : ContDiffOn ℝ 1 φ (Set.Icc 0 1) :=
    (hg.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).sub contDiffOn_const
  rw [caputoDerivC1_def]
  change riemannLiouvilleDeriv (q - 1) 0 φ ρ = caputoDerivOrderTwo q 0 g ρ
  rw [riemannLiouvilleDeriv_eq_caputoDeriv_add (by linarith : q - 1 < 1) hφ_c1 hρ,
    show φ 0 = 0 from sub_self _, smul_zero, add_zero, caputoDeriv_def, caputoDerivOrderTwo_def,
    caputoDeriv_def]
  refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
  have hev : φ =ᶠ[𝓝 t] fun s ↦ deriv g s - derivWithin g (Set.Icc 0 1) 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 (ht.2.trans hρ.2)] with s hs
    dsimp only [φ]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  rw [hev.deriv_eq, deriv_sub_const]

/-- Every $C^2$ function on $[0, 1]$ satisfies `IsCaputoC1DifferentiableOnIoo q g` for $q < 2$. -/
theorem isCaputoC1DifferentiableOnIoo_of_contDiffOn_two {q : ℝ} {g : ℝ → ℝ}
    (hq2 : q < 2) (hg : ContDiffOn ℝ 2 g (Set.Icc 0 1)) :
    IsCaputoC1DifferentiableOnIoo q g := by
  let φ : ℝ → ℝ := fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0
  have hφ_c1 : ContDiffOn ℝ 1 φ (Set.Icc 0 1) :=
    (hg.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).sub contDiffOn_const
  let ψ : ℝ → ℝ := derivWithin φ (Set.Icc 0 1)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    hφ_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let hRL : ℝ → ℝ := riemannLiouvilleIntegral (1 - (q - 1)) 0 ψ
  have hΨ_cont : Continuous (fun t ↦ hRL (clampUnitIcc t).1) :=
    (continuousOn_riemannLiouvilleIntegral (by linarith) zero_le_one hψ_cont).comp_continuous
      (continuous_subtype_val.comp continuous_clampUnitIcc) fun t ↦ (clampUnitIcc t).2
  intro x hx
  have hev : riemannLiouvilleIntegral (1 - (q - 1)) 0 φ =ᶠ[𝓝 x]
      fun y ↦ ∫ t in (0 : ℝ)..y, hRL (clampUnitIcc t).1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hφ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ s in Ioo 0 t, ψ s = φ t := fun t ht ↦ by
      rw [show (∫ s in Ioo 0 t, ψ s) = ∫ s in Ioo 0 t, deriv φ s from
          setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
            derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc
          (hφ_c1.mono (Icc_subset_Icc_right ht.2)) ht.1, show φ 0 = 0 from sub_self _, sub_zero]
    rw [show riemannLiouvilleIntegral (1 - (q - 1)) 0 φ y =
          riemannLiouvilleIntegral (1 - (q - 1)) 0 (riemannLiouvilleIntegral 1 0 ψ) y from
        riemannLiouvilleIntegral_congr fun t ht ↦ by
          rw [riemannLiouvilleIntegral_one, hφ_int t ⟨ht.1.le, ht.2.le.trans hy.2.le⟩],
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) one_pos hψ_cont
        (Ioo_subset_Icc_self hy), add_comm (1 - (q - 1)) 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by linarith) hψ_cont
        (Ioo_subset_Icc_self hy),
      riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [clampUnitIcc_of_mem ⟨ht.1.le, ht.2.le.trans hy.2.le⟩]
  exact ((intervalIntegral.integral_hasDerivAt_right (hΨ_cont.intervalIntegrable 0 x)
    hΨ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hΨ_cont.continuousAt).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

/-- Decomposition of the Caputo Green's integral into Riemann–Liouville fractional integrals of
order $q$: for $q > 1$, $h$ continuous on $[0, 1]$, and $\rho \in [0, 1]$,
$\int_0^1 G_q(\rho, \eta) h(\eta)\,\mathrm{d}\eta =
  \rho\,(I_{0^+}^q h)(1) - (I_{0^+}^q h)(\rho)$. -/
theorem integral_caputoDirichletGreen_mul_eq {q ρ : ℝ} {h : ℝ → ℝ}
    (hq : 1 < q) (hh : ContinuousOn h (Set.Icc 0 1)) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (∫ η in (0 : ℝ)..1, caputoDirichletGreen q ρ η * h η) =
      ρ * riemannLiouvilleIntegral q 0 h 1 - riemannLiouvilleIntegral q 0 h ρ := by
  have hq0 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  have hG_t : ContinuousOn (fun η ↦ caputoDirichletGreen q ρ η) (Set.Icc 0 1) :=
    (continuousOn_caputoDirichletGreen hq).comp
      (continuousOn_const.prodMk continuousOn_id) fun η hη ↦ ⟨hρ, hη⟩
  have h1η_cont : ContinuousOn (fun η : ℝ ↦ (1 - η) ^ (q - 1) / Real.Gamma q) (Set.Icc 0 1) :=
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq0).div_const _).continuousOn
  have hρη_cont : ContinuousOn (fun η : ℝ ↦ (ρ - η) ^ (q - 1) / Real.Gamma q) (Set.Icc 0 ρ) :=
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq0).div_const _).continuousOn
  have hG_int_0ρ : IntervalIntegrable (fun η ↦ caputoDirichletGreen q ρ η * h η) volume 0 ρ :=
    ((hG_t.mono (Icc_subset_Icc_right hρ.2)).mul
      (hh.mono (Icc_subset_Icc_right hρ.2))).intervalIntegrable_of_Icc hρ.1
  have hG_int_ρ1 : IntervalIntegrable (fun η ↦ caputoDirichletGreen q ρ η * h η) volume ρ 1 :=
    ((hG_t.mono (Icc_subset_Icc_left hρ.1)).mul
      (hh.mono (Icc_subset_Icc_left hρ.1))).intervalIntegrable_of_Icc hρ.2
  have h1_int_0ρ :
      IntervalIntegrable (fun η ↦ ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) volume 0 ρ :=
    ((h1η_cont.mono (Icc_subset_Icc_right hρ.2)).mul
      (hh.mono (Icc_subset_Icc_right hρ.2))).intervalIntegrable_of_Icc hρ.1
  have h1_int_ρ1 :
      IntervalIntegrable (fun η ↦ ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) volume ρ 1 :=
    ((h1η_cont.mono (Icc_subset_Icc_left hρ.1)).mul
      (hh.mono (Icc_subset_Icc_left hρ.1))).intervalIntegrable_of_Icc hρ.2
  have hρ_int_0ρ :
      IntervalIntegrable (fun η ↦ ((ρ - η) ^ (q - 1) / Real.Gamma q) * h η) volume 0 ρ :=
    (hρη_cont.mul (hh.mono (Icc_subset_Icc_right hρ.2))).intervalIntegrable_of_Icc hρ.1
  have hpart1 : (∫ η in (0 : ℝ)..ρ, caputoDirichletGreen q ρ η * h η) =
      ρ * (∫ η in (0 : ℝ)..ρ, ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) -
        ∫ η in (0 : ℝ)..ρ, ((ρ - η) ^ (q - 1) / Real.Gamma q) * h η := by
    have hcongr : (∫ η in (0 : ℝ)..ρ, caputoDirichletGreen q ρ η * h η) =
        ∫ η in (0 : ℝ)..ρ, (ρ * (((1 - η) ^ (q - 1) / Real.Gamma q) * h η) -
          ((ρ - η) ^ (q - 1) / Real.Gamma q) * h η) := by
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hρ.1] at hη; rw [caputoDirichletGreen_of_le q hη.2]; ring
    rw [hcongr, intervalIntegral.integral_sub (h1_int_0ρ.const_mul _) hρ_int_0ρ,
      intervalIntegral.integral_const_mul]
  have hpart2 : (∫ η in ρ..1, caputoDirichletGreen q ρ η * h η) =
      ρ * ∫ η in ρ..1, ((1 - η) ^ (q - 1) / Real.Gamma q) * h η := by
    have hcongr : (∫ η in ρ..1, caputoDirichletGreen q ρ η * h η) =
        ∫ η in ρ..1, ρ * (((1 - η) ^ (q - 1) / Real.Gamma q) * h η) := by
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hρ.2] at hη; rw [caputoDirichletGreen_of_ge hq hη.1]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hrl1 : (∫ η in (0 : ℝ)..1, ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) =
      riemannLiouvilleIntegral q 0 h 1 := by
    rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (smul_eq_mul _ _).symm
  have hrlρ : (∫ η in (0 : ℝ)..ρ, ((ρ - η) ^ (q - 1) / Real.Gamma q) * h η) =
      riemannLiouvilleIntegral q 0 h ρ := by
    rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hρ.1,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (smul_eq_mul _ _).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hG_int_0ρ hG_int_ρ1, hpart1, hpart2,
    show ρ * (∫ η in (0 : ℝ)..ρ, ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) -
        (∫ η in (0 : ℝ)..ρ, ((ρ - η) ^ (q - 1) / Real.Gamma q) * h η) +
        ρ * (∫ η in ρ..1, ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) =
      ρ * ((∫ η in (0 : ℝ)..ρ, ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) +
        ∫ η in ρ..1, ((1 - η) ^ (q - 1) / Real.Gamma q) * h η) -
        ∫ η in (0 : ℝ)..ρ, ((ρ - η) ^ (q - 1) / Real.Gamma q) * h η by ring,
    intervalIntegral.integral_add_adjacent_intervals h1_int_0ρ h1_int_ρ1, hrl1, hrlρ]

private lemma contDiffOn_one_primitive_of_continuousOn {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 1)) :
    let Ψ : ℝ → ℝ := fun t ↦ ψ (clampUnitIcc t).1
    ContDiffOn ℝ 1 (fun x ↦ ∫ t in (0 : ℝ)..x, Ψ t) (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ t in (0 : ℝ)..x, Ψ t) = ∫ t in Ioo 0 x, ψ t ∧
          derivWithin (fun y ↦ ∫ t in (0 : ℝ)..y, Ψ t) (Set.Icc 0 1) x = ψ x := by
  intro Ψ
  have hΨ_cont : Continuous Ψ :=
    hψ.comp_continuous (continuous_subtype_val.comp continuous_clampUnitIcc)
      fun t ↦ (clampUnitIcc t).2
  have hΨ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ t = ψ t := fun t ht ↦ by
    dsimp only [Ψ]; rw [clampUnitIcc_of_mem ht]
  have hd : ∀ x, HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, Ψ t) (Ψ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hΨ_cont.intervalIntegrable 0 x)
      hΨ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hΨ_cont.continuousAt
  refine ⟨(contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
      (funext fun x ↦ (hd x).deriv).symm ▸ hΨ_cont⟩).contDiffOn, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      hΨ_eq t ⟨ht.1.le, ht.2.le.trans hx.2⟩
  · rw [((hd x).hasDerivWithinAt (s := Set.Icc 0 1)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx), hΨ_eq x hx]

private lemma caputoDirichletBVP_of_integral_eq {q : ℝ} {h g : ℝ → ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) (hh : ContinuousOn h (Set.Icc 0 1))
    (hg_eq : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      g ρ = ∫ η in (0 : ℝ)..1, caputoDirichletGreen q ρ η * h η) :
    ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧ IsCaputoC1DifferentiableOnIoo q g ∧
      g 0 = 0 ∧ g 1 = 0 ∧ ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, caputoDerivC1 q g ρ + h ρ = 0 := by
  have hα0 : 0 < q - 1 := sub_pos.mpr hq1
  let c : ℝ := riemannLiouvilleIntegral q 0 h 1
  let ψ : ℝ → ℝ := riemannLiouvilleIntegral (q - 1) 0 h
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    continuousOn_riemannLiouvilleIntegral hα0 zero_le_one hh
  let Ψ : ℝ → ℝ := fun t ↦ ψ (clampUnitIcc t).1
  obtain ⟨hP_c1, hP_spec⟩ := contDiffOn_one_primitive_of_continuousOn hψ_cont
  let Gfun : ℝ → ℝ := fun ρ ↦ c * ρ - ∫ t in (0 : ℝ)..ρ, Ψ t
  have hG_eq : EqOn g Gfun (Set.Icc 0 1) := fun ρ hρ ↦ by
    rw [hg_eq ρ hρ, integral_caputoDirichletGreen_mul_eq hq1 hh hρ]; dsimp only [Gfun, c]
    have hsemi : riemannLiouvilleIntegral q 0 h ρ = ∫ t in Ioo 0 ρ, ψ t := by
      rw [show q = 1 + (q - 1) by ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα0 hh hρ,
        riemannLiouvilleIntegral_one]
    rw [mul_comm ρ c, hsemi, (hP_spec ρ hρ).1]
  have hg_c1 : ContDiffOn ℝ 1 g (Set.Icc 0 1) :=
    ((contDiffOn_const.mul contDiffOn_id).sub hP_c1).congr hG_eq
  have hg0 : g 0 = 0 := by
    rw [hg_eq 0 ⟨le_rfl, zero_le_one⟩,
      integral_caputoDirichletGreen_mul_eq hq1 hh ⟨le_rfl, zero_le_one⟩,
      zero_mul, riemannLiouvilleIntegral_same, sub_self]
  have hg1 : g 1 = 0 := by
    rw [hg_eq 1 ⟨zero_le_one, le_rfl⟩,
      integral_caputoDirichletGreen_mul_eq hq1 hh ⟨zero_le_one, le_rfl⟩, one_mul, sub_self]
  have hd_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin g (Set.Icc 0 1) t = c - ψ t := fun t ht ↦ by
    have hd_lin : HasDerivWithinAt (fun y : ℝ ↦ c * y) c (Set.Icc 0 1) t := by
      simpa using (hasDerivWithinAt_id t (Set.Icc 0 1)).const_mul c
    have hd_P : HasDerivWithinAt (fun y ↦ ∫ s in (0 : ℝ)..y, Ψ s) (ψ t) (Set.Icc 0 1) t := by
      have hΨ_cont : Continuous Ψ :=
        hψ_cont.comp_continuous (continuous_subtype_val.comp continuous_clampUnitIcc)
          fun s ↦ (clampUnitIcc s).2
      have hd_at := intervalIntegral.integral_hasDerivAt_right (hΨ_cont.intervalIntegrable 0 t)
        hΨ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hΨ_cont.continuousAt
      have hΨt : Ψ t = ψ t := by dsimp only [Ψ]; rw [clampUnitIcc_of_mem ht]
      exact hΨt ▸ hd_at.hasDerivWithinAt
    have hd_G : HasDerivWithinAt Gfun (c - ψ t) (Set.Icc 0 1) t := hd_lin.sub hd_P
    rw [derivWithin_congr hG_eq (hG_eq ht), hd_G.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  have hdiff_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0 = -ψ t := fun t ht ↦ by
    rw [hd_eq t ht, hd_eq 0 ⟨le_rfl, zero_le_one⟩, show ψ 0 = 0 from
      riemannLiouvilleIntegral_same (q - 1) 0 h]; ring
  let H : ℝ → ℝ := fun t ↦ h (clampUnitIcc t).1
  have hH_cont : Continuous H :=
    hh.comp_continuous (continuous_subtype_val.comp continuous_clampUnitIcc)
      fun t ↦ (clampUnitIcc t).2
  have hev_prim : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      riemannLiouvilleIntegral (1 - (q - 1)) 0
        (fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0) =ᶠ[𝓝 ρ]
      fun y ↦ -(∫ t in (0 : ℝ)..y, H t) := fun ρ hρ ↦ by
    filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with y hy
    rw [show riemannLiouvilleIntegral (1 - (q - 1)) 0
          (fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0) y =
          riemannLiouvilleIntegral (1 - (q - 1)) 0 (-ψ) y from
        riemannLiouvilleIntegral_congr fun t ht ↦ hdiff_d t ⟨ht.1.le, ht.2.le.trans hy.2.le⟩,
      riemannLiouvilleIntegral_neg,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hα0 hh
        (Ioo_subset_Icc_self hy),
      sub_add_cancel, riemannLiouvilleIntegral_one, neg_inj,
      intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      dsimp only [H]; rw [clampUnitIcc_of_mem ⟨ht.1.le, ht.2.le.trans hy.2.le⟩]
  have hcap_diff : IsCaputoC1DifferentiableOnIoo q g := fun ρ hρ ↦
    (((intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 ρ)
      hH_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hH_cont.continuousAt).neg).congr_of_eventuallyEq
      (hev_prim ρ hρ)).differentiableAt.differentiableWithinAt
  refine ⟨hg_c1, hcap_diff, hg0, hg1, fun ρ hρ ↦ ?_⟩
  have hd_H := (intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 ρ)
    hH_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hH_cont.continuousAt).neg
  have hHρ : H ρ = h ρ := by dsimp only [H]; rw [clampUnitIcc_of_mem (Ioo_subset_Icc_self hρ)]
  have hval : caputoDerivC1 q g ρ = -h ρ := by
    rw [caputoDerivC1_def, riemannLiouvilleDeriv_def]
    exact (hHρ ▸ hd_H.congr_of_eventuallyEq (hev_prim ρ hρ)).deriv
  linarith

private lemma eq_zero_on_Icc_of_caputoDerivC1_eq_zero {q : ℝ} {w : ℝ → ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) (hw : ContDiffOn ℝ 1 w (Set.Icc 0 1))
    (hw_diff : IsCaputoC1DifferentiableOnIoo q w)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hode : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, caputoDerivC1 q w ρ = 0) :
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, w ρ = 0 := by
  have hα0 : 0 < q - 1 := sub_pos.mpr hq1
  let d : ℝ → ℝ := derivWithin w (Set.Icc 0 1)
  let φ : ℝ → ℝ := fun t ↦ d t - d 0
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    (hw.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).sub continuousOn_const
  let F : ℝ → ℝ := riemannLiouvilleIntegral (1 - (q - 1)) 0 φ
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    continuousOn_riemannLiouvilleIntegral (by linarith) zero_le_one hφ_cont
  have hF_const_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, F x = F y :=
    fun x hx y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hw_diff
      (fun t ht ↦ hode t ht) hx hy
  have hF_zero_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, F x = 0 := fun x hx ↦ by
    have hx_pos : 0 < x := hx.1
    have hseq : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ⟨div_nonneg hx_pos.le (by positivity),
        (div_le_self hx_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hx.2.le⟩⟩
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h0
    have hlim0 : Tendsto (fun n : ℕ ↦ F (x / ((n : ℝ) + 2))) atTop (𝓝 (F 0)) :=
      (hF_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hseq
    have hev_const : ∀ n : ℕ, F (x / ((n : ℝ) + 2)) = F x := fun n ↦
      hF_const_Ioo _ ⟨div_pos hx_pos (by positivity),
        (div_lt_self hx_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans hx.2⟩ x hx
    have hlimx : Tendsto (fun n : ℕ ↦ F (x / ((n : ℝ) + 2))) atTop (𝓝 (F x)) := by
      simp_rw [hev_const]; exact tendsto_const_nhds
    rw [tendsto_nhds_unique hlimx hlim0, show F 0 = 0 from riemannLiouvilleIntegral_same _ 0 φ]
  have hprim_φ_zero : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ t in Ioo 0 y, φ t = 0 := fun y hy ↦ by
    rw [← riemannLiouvilleIntegral_one 0 φ y, show (1 : ℝ) = (q - 1) + (1 - (q - 1)) by ring,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (by linarith) hφ_cont hy]
    change riemannLiouvilleIntegral (q - 1) 0 F y = 0
    rw [show riemannLiouvilleIntegral (q - 1) 0 F y =
          riemannLiouvilleIntegral (q - 1) 0 (0 : ℝ → ℝ) y from
        riemannLiouvilleIntegral_congr fun t ht ↦ hF_zero_Ioo t ⟨ht.1, ht.2.trans_le hy.2⟩,
      riemannLiouvilleIntegral_zero]
  have hφ_zero_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t = 0 := fun t ht ↦ by
    obtain ⟨_, hP_spec⟩ := contDiffOn_one_primitive_of_continuousOn hφ_cont
    have hP_zero : EqOn (fun y ↦ ∫ s in (0 : ℝ)..y, φ (clampUnitIcc s).1) 0 (Set.Icc 0 1) :=
      fun y hy ↦ (hP_spec y hy).1.trans (hprim_φ_zero y hy)
    have hd_zero := derivWithin_congr hP_zero (hP_zero (Ioo_subset_Icc_self ht))
    rwa [(hP_spec t (Ioo_subset_Icc_self ht)).2, derivWithin_zero] at hd_zero
  have hw_lin : ∀ y ∈ Set.Icc (0 : ℝ) 1, w y = d 0 * y := fun y hy ↦ by
    have hint := intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hw.mono (Icc_subset_Icc_right hy.2)) hy.1
    rw [hw0, sub_zero, intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo] at hint
    have hcongr : ∫ t in Ioo 0 y, deriv w t = ∫ t in Ioo 0 y, d 0 :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hy.2⟩
        have hdt : deriv w t = d t :=
          (derivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)).symm
        linarith [hφ_zero_Ioo t ht_Ioo, hdt]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hint
    exact hint.symm
  have hd0 : d 0 = 0 := by linarith [hw1, hw_lin 1 ⟨zero_le_one, le_rfl⟩]
  intro ρ hρ; rw [hw_lin ρ hρ, hd0, zero_mul]

/-- **Caputo Fractional Dirichlet BVP — Integral Equation Equivalence (`1 < q < 2`)**: for
$1 < q < 2$ and $h : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$, a function
$g : \mathbb{R} \to \mathbb{R}$ is $C^1$ on $[0, 1]$ with differentiable Caputo kernel
(`IsCaputoC1DifferentiableOnIoo q g`) and solves the two-point Dirichlet boundary-value problem
$({}^C D_{0^+}^q g)(\rho) + h(\rho) = 0$ ($\rho \in (0, 1)$), $g(0) = g(1) = 0$, if and only if
$g(\rho) = \int_0^1 G_q(\rho, \eta)\,h(\eta)\,\mathrm{d}\eta$ for all $\rho \in [0, 1]$. -/
theorem caputoDirichletBVP_iff_integral_eq {q : ℝ} {h g : ℝ → ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) (hh : ContinuousOn h (Set.Icc 0 1)) :
    (ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧ IsCaputoC1DifferentiableOnIoo q g ∧
      g 0 = 0 ∧ g 1 = 0 ∧ ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, caputoDerivC1 q g ρ + h ρ = 0) ↔
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, g ρ = ∫ η in (0 : ℝ)..1, caputoDirichletGreen q ρ η * h η := by
  refine ⟨?_, caputoDirichletBVP_of_integral_eq hq1 hq2 hh⟩
  rintro ⟨hg_c1, hg_cap_diff, hg0, hg1, hode⟩
  let gInt : ℝ → ℝ := fun ρ ↦ ∫ η in (0 : ℝ)..1, caputoDirichletGreen q ρ η * h η
  obtain ⟨hgInt_c1, hgInt_cap_diff, hgInt0, hgInt1, hgInt_ode⟩ :=
    caputoDirichletBVP_of_integral_eq (g := gInt) hq1 hq2 hh (fun _ _ ↦ rfl)
  let w : ℝ → ℝ := fun ρ ↦ g ρ - gInt ρ
  let φg : ℝ → ℝ := fun t ↦ derivWithin g (Set.Icc 0 1) t - derivWithin g (Set.Icc 0 1) 0
  let φI : ℝ → ℝ := fun t ↦ derivWithin gInt (Set.Icc 0 1) t - derivWithin gInt (Set.Icc 0 1) 0
  let φw : ℝ → ℝ := fun t ↦ derivWithin w (Set.Icc 0 1) t - derivWithin w (Set.Icc 0 1) 0
  have hφg_cont : ContinuousOn φg (Set.Icc 0 1) :=
    (hg_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).sub continuousOn_const
  have hφI_cont : ContinuousOn φI (Set.Icc 0 1) :=
    (hgInt_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).sub continuousOn_const
  have hφw_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, φw t = φg t - φI t := fun t ht ↦ by
    have hd_t := derivWithin_fun_sub (hg_c1.differentiableOn one_ne_zero t ht)
      (hgInt_c1.differentiableOn one_ne_zero t ht)
    have hd_0 := derivWithin_fun_sub (hg_c1.differentiableOn one_ne_zero 0 ⟨le_rfl, zero_le_one⟩)
      (hgInt_c1.differentiableOn one_ne_zero 0 ⟨le_rfl, zero_le_one⟩)
    dsimp only [φw, φg, φI, w]; rw [hd_t, hd_0]; ring
  have hRL_sub : EqOn (riemannLiouvilleIntegral (1 - (q - 1)) 0 φw)
      (fun y ↦ riemannLiouvilleIntegral (1 - (q - 1)) 0 φg y -
        riemannLiouvilleIntegral (1 - (q - 1)) 0 φI y) (Set.Icc 0 1) := fun y hy ↦ by
    rw [show riemannLiouvilleIntegral (1 - (q - 1)) 0 φw y =
          riemannLiouvilleIntegral (1 - (q - 1)) 0 (φg - φI) y from
        riemannLiouvilleIntegral_congr fun t ht ↦ hφw_eq t ⟨ht.1.le, ht.2.le.trans hy.2⟩]
    exact riemannLiouvilleIntegral_sub
      (ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        (hφg_cont.mono (Icc_subset_Icc_right hy.2)))
      (ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        (hφI_cont.mono (Icc_subset_Icc_right hy.2)))
  have hw_cap_diff : IsCaputoC1DifferentiableOnIoo q w :=
    (hg_cap_diff.sub hgInt_cap_diff).congr fun y hy ↦ hRL_sub (Ioo_subset_Icc_self hy)
  have hw_ode : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, caputoDerivC1 q w ρ = 0 := fun ρ hρ ↦ by
    have hev : riemannLiouvilleIntegral (1 - (q - 1)) 0 φw =ᶠ[𝓝 ρ]
        fun y ↦ riemannLiouvilleIntegral (1 - (q - 1)) 0 φg y -
          riemannLiouvilleIntegral (1 - (q - 1)) 0 φI y := by
      filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with y hy; exact hRL_sub (Ioo_subset_Icc_self hy)
    have h1 := hode ρ hρ; have h2 := hgInt_ode ρ hρ
    rw [caputoDerivC1_def, riemannLiouvilleDeriv_def] at h1 h2 ⊢
    change deriv (riemannLiouvilleIntegral (1 - (q - 1)) 0 φw) ρ = 0
    rw [hev.deriv_eq, deriv_fun_sub ((hg_cap_diff ρ hρ).differentiableAt (Ioo_mem_nhds hρ.1 hρ.2))
      ((hgInt_cap_diff ρ hρ).differentiableAt (Ioo_mem_nhds hρ.1 hρ.2))]; linarith
  have hw_zero := eq_zero_on_Icc_of_caputoDerivC1_eq_zero hq1 hq2 (hg_c1.sub hgInt_c1) hw_cap_diff
    (sub_eq_zero.mpr (hg0.trans hgInt0.symm)) (sub_eq_zero.mpr (hg1.trans hgInt1.symm)) hw_ode
  intro ρ hρ; exact sub_eq_zero.mp (hw_zero ρ hρ)

/-- **Caputo Fractional Dirichlet BVP Existence and Uniqueness**: for every fractional order
$1 < q < 2$, continuous nonlinearity $\omega : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
contraction constant $0 < \sigma < 1$ satisfying $|\omega(\rho, x) - \omega(\rho, y)| \le
\sigma |x - y|$ on $[0, 1]$, there exists a unique $g \in C([0, 1], \mathbb{R})$ that is a fixed
point of the Caputo Hammerstein operator, its canonical extension `fun ρ ↦ g (clampUnitIcc ρ)` is
$C^1$ on $[0, 1]$ and solves $({}^C D_{0^+}^q u)(\rho) + \omega(\rho, u(\rho)) = 0$ on $(0, 1)$
with $u(0) = u(1) = 0$, and every solution $u$ on $[0, 1]$ restricts to $g$. -/
theorem existsUnique_solution_caputoDirichletBVP {q σ : ℝ} {ω : ℝ → ℝ → ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) (hω : Continuous (Function.uncurry ω))
    (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlip : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω ρ x - ω ρ y| ≤ σ * |x - y|) :
    ∃! g : C(Set.Icc (0 : ℝ) 1, ℝ),
      Function.IsFixedPt
        (hammersteinIccMap (caputoDirichletGreen q) (continuousOn_caputoDirichletGreen hq1) ω hω)
        g ∧
      (∀ g₀ : C(Set.Icc (0 : ℝ) 1, ℝ),
        Tendsto (fun n ↦
          (hammersteinIccMap (caputoDirichletGreen q)
            (continuousOn_caputoDirichletGreen hq1) ω hω)^[n] g₀) atTop (nhds g)) ∧
      ContDiffOn ℝ 1 (fun ρ ↦ g (clampUnitIcc ρ)) (Set.Icc 0 1) ∧
      IsCaputoC1DifferentiableOnIoo q (fun ρ ↦ g (clampUnitIcc ρ)) ∧
      g ⟨0, le_rfl, zero_le_one⟩ = 0 ∧
      g ⟨1, zero_le_one, le_rfl⟩ = 0 ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        caputoDerivC1 q (fun t ↦ g (clampUnitIcc t)) ρ + ω ρ (g (clampUnitIcc ρ)) = 0) ∧
      ∀ u : ℝ → ℝ,
        ContDiffOn ℝ 1 u (Set.Icc 0 1) → IsCaputoC1DifferentiableOnIoo q u →
        u 0 = 0 → u 1 = 0 →
        (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, caputoDerivC1 q u ρ + ω ρ (u ρ) = 0) →
        ∀ ρ : Set.Icc (0 : ℝ) 1, u ρ.1 = g ρ := by
  have hK := continuousOn_caputoDirichletGreen hq1
  have hK1 : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ η in (0 : ℝ)..1, |caputoDirichletGreen q ρ η|) ≤ 1 :=
    fun ρ hρ ↦ integral_abs_caputoDirichletGreen_le_one hq1 hρ
  obtain ⟨g, ⟨hg_fix, hg_orb⟩, hg_uniq⟩ :=
    existsUnique_fixedPt_hammersteinIccMap hK hω hσ0 hσ1 hlip hK1
  let gExt : ℝ → ℝ := fun ρ ↦ g (clampUnitIcc ρ)
  let hSrc : ℝ → ℝ := fun η ↦ ω η (gExt η)
  have hhSrc_cont : ContinuousOn hSrc (Set.Icc 0 1) :=
    (hω.comp (continuous_id.prodMk (g.continuous.comp continuous_clampUnitIcc))).continuousOn
  have hgExt_int : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      gExt ρ = ∫ η in (0 : ℝ)..1, caputoDirichletGreen q ρ η * hSrc η := fun ρ hρ ↦ by
    have hpt := DFunLike.congr_fun hg_fix.eq.symm ⟨ρ, hρ⟩
    dsimp only [gExt, hSrc]; rw [clampUnitIcc_of_mem hρ, hpt, hammersteinIccMap_apply]
  obtain ⟨hgExt_c1, hgExt_cap, hgExt0, hgExt1, hgExt_ode⟩ :=
    (caputoDirichletBVP_iff_integral_eq hq1 hq2 hhSrc_cont).mpr hgExt_int
  have hg0 : g ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    dsimp only [gExt] at hgExt0
    rwa [clampUnitIcc_of_mem (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)] at hgExt0
  have hg1 : g ⟨1, zero_le_one, le_rfl⟩ = 0 := by
    dsimp only [gExt] at hgExt1
    rwa [clampUnitIcc_of_mem (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)] at hgExt1
  have huniq_bvp : ∀ u : ℝ → ℝ,
      ContDiffOn ℝ 1 u (Set.Icc 0 1) → IsCaputoC1DifferentiableOnIoo q u →
      u 0 = 0 → u 1 = 0 →
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, caputoDerivC1 q u ρ + ω ρ (u ρ) = 0) →
      ∀ ρ : Set.Icc (0 : ℝ) 1, u ρ.1 = g ρ := by
    intro u hu_c1 hu_cap hu0 hu1 hu_ode
    let uMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun ρ ↦ u ρ.1, hu_c1.continuousOn.comp_continuous continuous_subtype_val fun ρ ↦ ρ.2⟩
    have hu_int := (caputoDirichletBVP_iff_integral_eq hq1 hq2
      (hω.comp_continuousOn (continuousOn_id.prodMk hu_c1.continuousOn))).mp
      ⟨hu_c1, hu_cap, hu0, hu1, hu_ode⟩
    have hu_fix : Function.IsFixedPt (hammersteinIccMap (caputoDirichletGreen q) hK ω hω) uMap := by
      ext ρ; rw [hammersteinIccMap_apply_eq_integral _ hK ω hω uMap (fun _ ↦ rfl) ρ]
      exact (hu_int ρ.1 ρ.2).symm
    have heq_map : uMap = g :=
      (isCovariantBanachContraction_hammersteinIccMap hK hω hσ0 hσ1 hlip hK1).eq_of_isFixedPt
        isBipolarMetric_univ_dist (isComplete_univ_dist_iff.mpr inferInstance)
        (Or.inl (mem_univ uMap)) (Or.inl (mem_univ g)) hu_fix hg_fix
    exact fun ρ ↦ DFunLike.congr_fun heq_map ρ
  refine ⟨g, ⟨hg_fix, hg_orb, hgExt_c1, hgExt_cap, hg0, hg1, hgExt_ode, huniq_bvp⟩, ?_⟩
  rintro w ⟨hw_fix, hw_orb, _⟩; exact hg_uniq w ⟨hw_fix, hw_orb⟩

/-- Concrete non-zero nonlinear instantiation of `existsUnique_solution_caputoDirichletBVP` at
$q = \frac{3}{2}$, $\sigma = \frac{1}{4}$, and $\omega(\rho, x) = \frac{1}{4}\sin x + 1$: all
hypotheses hold and the unique solution $g^* \in C([0, 1], \mathbb{R})$ is strictly nonzero. -/
theorem existsUnique_solution_caputoDirichletBVP_three_halves_sin :
    let ω : ℝ → ℝ → ℝ := fun _ x ↦ (1 / 4 : ℝ) * Real.sin x + 1
    have hω : Continuous (Function.uncurry ω) :=
      ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).add continuous_const)
    ∃! g : C(Set.Icc (0 : ℝ) 1, ℝ),
      Function.IsFixedPt
        (hammersteinIccMap (caputoDirichletGreen (3 / 2))
          (continuousOn_caputoDirichletGreen (by norm_num : (1 : ℝ) < 3 / 2)) ω hω) g ∧
      g ≠ 0 ∧
      ContDiffOn ℝ 1 (fun ρ ↦ g (clampUnitIcc ρ)) (Set.Icc 0 1) ∧
      IsCaputoC1DifferentiableOnIoo (3 / 2) (fun ρ ↦ g (clampUnitIcc ρ)) ∧
      g ⟨0, le_rfl, zero_le_one⟩ = 0 ∧
      g ⟨1, zero_le_one, le_rfl⟩ = 0 ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        caputoDerivC1 (3 / 2) (fun t ↦ g (clampUnitIcc t)) ρ + ω ρ (g (clampUnitIcc ρ)) = 0 := by
  intro ω hω
  have hq1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hlip : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℝ, |ω ρ x - ω ρ y| ≤ (1 / 4 : ℝ) * |x - y| := by
    intro _ _ x y; dsimp only [ω]
    rw [show (1 / 4 : ℝ) * Real.sin x + 1 - ((1 / 4 : ℝ) * Real.sin y + 1) =
        (1 / 4 : ℝ) * (Real.sin x - Real.sin y) by ring,
      abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x y) (by norm_num)
  obtain ⟨g, ⟨hg_fix, _, hg_c1, hg_cap, hg0, hg1, hg_ode, _⟩, _⟩ :=
    existsUnique_solution_caputoDirichletBVP hq1 (by norm_num) hω (by norm_num) (by norm_num) hlip
  have hg_ne : g ≠ 0 := by
    intro hg_zero
    have hode_half := hg_ode (1 / 2) ⟨by norm_num, by norm_num⟩
    have hg_ext_zero : (fun t ↦ g (clampUnitIcc t)) = 0 := by ext t; simp [hg_zero]
    have hg_half_zero : g (clampUnitIcc (1 / 2)) = 0 := by simp [hg_zero]
    rw [hg_ext_zero, hg_half_zero, caputoDerivC1_def] at hode_half
    have hd0 : (fun t ↦ derivWithin (0 : ℝ → ℝ) (Set.Icc 0 1) t -
        derivWithin (0 : ℝ → ℝ) (Set.Icc 0 1) 0) = 0 := by ext t; simp
    rw [hd0, riemannLiouvilleDeriv_def,
      show riemannLiouvilleIntegral (1 - (3 / 2 - 1)) 0 (0 : ℝ → ℝ) = 0 from
        funext fun y ↦ riemannLiouvilleIntegral_zero _ 0 y, deriv_zero] at hode_half
    dsimp only [ω] at hode_half; rw [Real.sin_zero] at hode_half; norm_num at hode_half
  have hban := isCovariantBanachContraction_hammersteinIccMap
    (continuousOn_caputoDirichletGreen hq1) hω (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    hlip (fun ρ hρ ↦ integral_abs_caputoDirichletGreen_le_one hq1 hρ)
  refine ⟨g, ⟨hg_fix, hg_ne, hg_c1, hg_cap, hg0, hg1, hg_ode⟩, fun w ⟨hw_fix, _⟩ ↦ ?_⟩
  exact hban.eq_of_isFixedPt isBipolarMetric_univ_dist
    (isComplete_univ_dist_iff.mpr inferInstance)
    (Or.inl (mem_univ w)) (Or.inl (mem_univ g)) hw_fix hg_fix

end Papers.arxiv_2508_05566

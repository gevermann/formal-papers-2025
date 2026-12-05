/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Andrei Stan, "Stratified
   equatorial flows in cylindrical coordinates with surface tension", arXiv:2506.08016,
   https://arxiv.org/abs/2506.08016, DOI: https://doi.org/10.1007/s00605-024-02007-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import PaperLib.Analysis.Calculus.ParametricImplicit
import PaperLib.Analysis.ODE.Wronskian
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Banach Implicit Function Theorem and Commuting Linear ODE Systems

Formalization of the first two theorems in the Appendix (`\section*{Appendix}`, lines 578–605) of
`arXiv:2506.08016v1` (*Stratified equatorial flows in cylindrical coordinates with surface
tension*).
Both appendix statements in the source manuscript have statement discrepancies as printed; this
module provides compiling Lean counterexamples to the verbatim source claims (satisfying all
remaining hypotheses) together with complete proofs of the sharp repaired theorems on canonical
carriers.

## Main declarations

* Banach implicit function theorem:
  * `Papers.arxiv_2506_08016.not_unique_implicit_of_single_point_fderiv`: counterexample showing
    that existence and invertibility of $f_y(x_0, y_0)$ at $(x_0, y_0)$ alone does not yield local
    uniqueness of a continuous implicit branch.
  * `Papers.arxiv_2506_08016.existsUnique_implicit_function_banach`: sharp repaired Banach-space
    implicit function theorem yielding an open neighborhood $U_1$ of $x_0$ and a continuous branch
    $g$ globally unique among all continuous solutions on $U_1$ with $g(x_0) = y_0$.
  * `Papers.arxiv_2506_08016.existsUnique_implicit_function_continuousMap`: bundled `C(U₁, Y)`
    unique-existence formulation of `existsUnique_implicit_function_banach`.
  * `Papers.arxiv_2506_08016.existsUnique_implicit_function_banach_of_bijective`: Banach
    open-mapping specialization assuming only bijectivity of $D_2 f(x_0, y_0)$.
* Commuting linear ODE systems:
  * `Papers.arxiv_2506_08016.not_fundamentalMatrix_integral_matrix`: counterexample refuting the
    claim that $\Phi(t) := \int_0^t A(s)\,ds$ is a fundamental matrix of $X' = A(t) X$.
  * `Papers.arxiv_2506_08016.not_solution_integral_exp_of_commute_integral`: three-dimensional
    strictly upper-triangular Heisenberg counterexample showing that $[A(t), \int_0^t A(s)\,ds] = 0$
    on $[0, T]$ does not imply $X(t) = \int_0^t \exp(\int_s^t A(\xi)\,d\xi) B(s)\,ds$ solves
    $X' = A(t) X + B(t)$.
  * `Papers.arxiv_2506_08016.existsUnique_commute_integral_ode_system`: Martin's theorem under
    $[A(t), \int_0^t A(s)\,ds] = 0$, proving $\Phi(t) = \exp(\int_0^t A(s)\,ds)$ is the invertible
    fundamental matrix and $X(t) = \Phi(t) \int_0^t \exp(-\int_0^s A(\xi)\,d\xi) B(s)\,ds$ is the
    unique $C^1$ solution of $X' = A X + B$, $X(0) = 0$ on $[0, T]$.
  * `Papers.arxiv_2506_08016.existsUnique_pairwise_commute_ode_system`: pairwise-commuting
    strengthening $A(t) A(s) = A(s) A(t)$ recovering $X(t) = \int_0^t \exp(\int_s^t A(\xi)\,d\xi)
    B(s)\,ds$ as the unique $C^1$ solution on $[0, T]$.

## Source correspondence

* `formatul_revistei.tex`, Appendix (lines 578–605):
  * `\label{teorema functiei implicie}` (lines 580–586):
    `not_unique_implicit_of_single_point_fderiv`, `existsUnique_implicit_function_banach`,
    `existsUnique_implicit_function_continuousMap`,
    `existsUnique_implicit_function_banach_of_bijective`.
  * `\label{sistem_cauchy_general}` and `\label{teorema_existenta_solutie_si_reprezentare}`
    (lines 588–605): `not_fundamentalMatrix_integral_matrix`,
    `not_solution_integral_exp_of_commute_integral`,
    `existsUnique_commute_integral_ode_system`, `existsUnique_pairwise_commute_ode_system`.

## Formalization Notes

1. **Banach implicit function theorem (`\label{teorema functiei implicie}`, lines 580–586)**:
   Assumes existence and invertibility of $f_y$ only at $(x_0, y_0)$. Disproved by
   $f(x, y) = y - 2\sqrt{|x|\,|y|}$ at $(0, 0)$ on $\mathbb{R} \times \mathbb{R}$, which admits two
   continuous zero branches $g_1(x) = 0$ and $g_2(x) = 4|x|$
   (`not_unique_implicit_of_single_point_fderiv`). Repaired by requiring continuous partial Fréchet
   differentiability $D_2 f$ on $U$, establishing global uniqueness on the convex ball $U_1$ without
   restricting $g'(U_1)$ (`existsUnique_implicit_function_banach`).
2. **Commuting linear ODE representation (`\label{teorema_existenta_solutie_si_reprezentare}`,
   lines 588–605)**: (a) Line 593 types $B$ as an $n \times n$ matrix rather than $[0, T] \to
   \mathbb{R}^n$. (b) Lines 600–602 define $\Phi(t) := \int_0^t A(s)\,ds$ instead of
   $\exp(\int_0^t A(s)\,ds)$, which vanishes at $t = 0$ and fails $\Phi' = A \Phi$ for $n = 1,
   A = 1$ (`not_fundamentalMatrix_integral_matrix`). (c) Lines 603–604 write
   $\int_0^t \exp(\int_s^t A(\xi)\,d\xi) B(s)\,ds$ under $[A(t), \int_0^t A(s)\,ds] = 0$, which
   fails when $\int_0^t A$ and $\int_0^s A$ do not commute
   (`not_solution_integral_exp_of_commute_integral`). Repaired via Martin's factored formula
   (`existsUnique_commute_integral_ode_system`) and pairwise commutativity
   (`existsUnique_pairwise_commute_ode_system`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2506_08016

/-! ### 1. Banach Implicit Function Theorem: Counterexample and Sharp Repair -/

section BanachImplicitFunction

/-- Single-point partial Fréchet differentiability with invertible derivative at $(0, 0)$ does not
imply local uniqueness of a continuous implicit function: the continuous map
$f(x, y) = y - 2\sqrt{|x|\,|y|}$ on $\mathbb{R} \times \mathbb{R}$ satisfies $f(0, 0) = 0$ and has
partial derivative $\mathrm{id}_{\mathbb{R}}$ at $(0, 0)$, yet both $g_1(x) = 0$ and $g_2(x) = 4|x|$
are continuous zero branches through $(0, 0)$ that disagree on every open neighborhood of $0$. -/
theorem not_unique_implicit_of_single_point_fderiv :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.2 - 2 * Real.sqrt (|p.1| * |p.2|)
    IsOpen (Set.univ : Set (ℝ × ℝ)) ∧ ((0 : ℝ), (0 : ℝ)) ∈ (Set.univ : Set (ℝ × ℝ)) ∧
    Continuous f ∧ f (0, 0) = 0 ∧
    HasFDerivAt (fun y : ℝ ↦ f (0, y)) (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 ∧
    (¬ ∃ U₁ : Set ℝ, IsOpen U₁ ∧ (0 : ℝ) ∈ U₁ ∧
      ∃ g : ℝ → ℝ, ContinuousOn g U₁ ∧ g 0 = 0 ∧ (∀ x ∈ U₁, f (x, g x) = 0) ∧
        ∀ g' : ℝ → ℝ, ContinuousOn g' U₁ → g' 0 = 0 →
          (∀ x ∈ U₁, f (x, g' x) = 0) → Set.EqOn g' g U₁) ∧
    (¬ ∃ U₁ : Set ℝ, IsOpen U₁ ∧ ∃ h0 : (0 : ℝ) ∈ U₁,
      ∃! g : C(U₁, ℝ), g ⟨0, h0⟩ = 0 ∧ ∀ x : U₁, f (x.1, g x) = 0) := by
  intro f
  have hf_cont : Continuous f := by
    change Continuous (fun p : ℝ × ℝ ↦ p.2 - 2 * Real.sqrt (|p.1| * |p.2|)); fun_prop
  have hf_slice : (fun y : ℝ ↦ f (0, y)) = id := by ext y; simp [f]
  have hg₂_sol : ∀ x : ℝ, f (x, 4 * |x|) = 0 := fun x ↦ by
    have hsq : |x| * abs (4 * |x|) = (2 * |x|) ^ 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 4 * |x|)]; ring
    simp only [f, hsq, Real.sqrt_sq (by positivity : 0 ≤ 2 * |x|)]; ring
  refine ⟨isOpen_univ, mem_univ _, hf_cont, by simp [f], hf_slice ▸ hasFDerivAt_id 0, ?_, ?_⟩
  · rintro ⟨U₁, hU₁_open, h0U₁, g, -, -, -, hg_uniq⟩
    obtain ⟨r, hr, hrU₁⟩ := Metric.isOpen_iff.mp hU₁_open 0 h0U₁
    have hxU₁ : r / 2 ∈ U₁ := hrU₁ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
    have heq₁ : (0 : ℝ) = g (r / 2) :=
      hg_uniq (fun _ ↦ 0) continuousOn_const rfl (fun _ _ ↦ by simp [f]) hxU₁
    have heq₂ : 4 * |r / 2| = g (r / 2) :=
      hg_uniq (fun x ↦ 4 * |x|) (by fun_prop) (by simp) (fun x _ ↦ hg₂_sol x) hxU₁
    rw [abs_of_pos (half_pos hr)] at heq₂; linarith
  · rintro ⟨U₁, hU₁_open, h0U₁, g, -, hg_uniq⟩
    obtain ⟨r, hr, hrU₁⟩ := Metric.isOpen_iff.mp hU₁_open 0 h0U₁
    let x₁ : U₁ := ⟨r / 2, hrU₁ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)⟩
    let c₁ : C(U₁, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩
    let c₂ : C(U₁, ℝ) := ⟨fun x ↦ 4 * |x.1|, by fun_prop⟩
    have hc₁ : c₁ = g := hg_uniq c₁ ⟨rfl, fun _ ↦ by simp [f, c₁]⟩
    have hc₂ : c₂ = g := hg_uniq c₂ ⟨by simp [c₂], fun x ↦ hg₂_sol x.1⟩
    have hval : c₁ x₁ = c₂ x₁ := congrArg (fun h : C(U₁, ℝ) ↦ h x₁) (hc₁.trans hc₂.symm)
    change (0 : ℝ) = 4 * |r / 2| at hval; rw [abs_of_pos (half_pos hr)] at hval; linarith

/-- Sharp Banach-space implicit function theorem with global branch uniqueness on an open
neighborhood of $x_0$: if $U \subseteq X \times Y$ is open, $(x_0, y_0) \in U$,
$f : X \times Y \to Z$ is continuous on $U$ with $f(x_0, y_0) = 0$, the partial Fréchet derivative
$D_2 f$ exists and is continuous on $U$, and $D_2 f(x_0, y_0)$ is represented by a continuous
linear equivalence $e : Y \simeq_L Z$, then there exist an open neighborhood $U_1$ of $x_0$ and a
continuous map $g : X \to Y$ on $U_1$ with $g(x_0) = y_0$ and $(x, g(x)) \in U$, $f(x, g(x)) = 0$
on $U_1$, unique among all continuous maps $g'$ on $U_1$ satisfying $g'(x_0) = y_0$ and
$f(x, g'(x)) = 0$ (with no range restriction on $g'$). -/
theorem existsUnique_implicit_function_banach
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (X × Y)} {x₀ : X} {y₀ : Y} {f : X × Y → Z} {D₂f : X × Y → (Y →L[ℝ] Z)}
    (hU : IsOpen U) (hmem : (x₀, y₀) ∈ U) (hf : ContinuousOn f U) (hf₀ : f (x₀, y₀) = 0)
    (hderiv : ∀ p ∈ U, HasFDerivAt (fun y ↦ f (p.1, y)) (D₂f p) p.2)
    (hD₂f : ContinuousOn D₂f U) (e : Y ≃L[ℝ] Z) (he : (e : Y →L[ℝ] Z) = D₂f (x₀, y₀)) :
    ∃ U₁ : Set X, IsOpen U₁ ∧ x₀ ∈ U₁ ∧
      ∃ g : X → Y, ContinuousOn g U₁ ∧ g x₀ = y₀ ∧
        (∀ x ∈ U₁, (x, g x) ∈ U ∧ f (x, g x) = 0) ∧
        ∀ g' : X → Y, ContinuousOn g' U₁ → g' x₀ = y₀ →
          (∀ x ∈ U₁, f (x, g' x) = 0) → Set.EqOn g' g U₁ := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hx₀, hy₀, hUV₀⟩ := isOpen_prod_iff.mp hU x₀ y₀ hmem
  obtain ⟨ε, N₂, g, hε, hballU₀, hN₂_open, _, hN₂V₀, hgx₀, hg_cont, hg_sol, hg_uniq⟩ :=
    exists_implicit_function_ball (𝕜 := ℝ) hU₀ hV₀ hx₀ hy₀ (hf.mono hUV₀) (hD₂f.mono hUV₀)
      (fun p hp ↦ hderiv p (hUV₀ hp)) hf₀ e he
  let U₁ : Set X := Metric.ball x₀ ε
  have hx₀U₁ : x₀ ∈ U₁ := Metric.mem_ball_self hε
  refine ⟨U₁, Metric.isOpen_ball, hx₀U₁, g, hg_cont, hgx₀,
    fun x hx ↦ ⟨hUV₀ ⟨hballU₀ hx, hN₂V₀ (hg_sol x hx).1⟩, (hg_sol x hx).2⟩, ?_⟩
  intro g' hg'_cont hg'x₀ hg'_zero x hx
  let I := Set.Icc (0 : ℝ) 1
  let _ : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  let γ : I → X := fun t ↦ (1 - t.1) • x₀ + t.1 • x
  have hγ_mem : ∀ t : I, γ t ∈ U₁ := fun t ↦
    (convex_ball x₀ ε) hx₀U₁ hx (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)
  have hγ_cont : Continuous γ := by fun_prop
  have hgγ_cont : Continuous (fun t : I ↦ g (γ t)) := hg_cont.comp_continuous hγ_cont hγ_mem
  have hg'γ_cont : Continuous (fun t : I ↦ g' (γ t)) := hg'_cont.comp_continuous hγ_cont hγ_mem
  let S : Set I := {t : I | g' (γ t) = g (γ t)}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦ by
    have ht₀N₂ : g' (γ t₀) ∈ N₂ := ht₀.symm ▸ (hg_sol (γ t₀) (hγ_mem t₀)).1
    filter_upwards [hg'γ_cont.continuousAt.preimage_mem_nhds (hN₂_open.mem_nhds ht₀N₂)] with t ht
    exact hg_uniq (γ t) (hγ_mem t) (g' (γ t)) ht (hg'_zero (γ t) (hγ_mem t))
  have h0S : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : I) ∈ S := by
    change g' ((1 - (0 : ℝ)) • x₀ + (0 : ℝ) • x) = g ((1 - (0 : ℝ)) • x₀ + (0 : ℝ) • x)
    simp [hg'x₀, hgx₀]
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hg'γ_cont hgγ_cont, hS_open⟩ ⟨_, h0S⟩
  have h1S : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : I) ∈ S := hS_univ ▸ mem_univ _
  change g' ((1 - (1 : ℝ)) • x₀ + (1 : ℝ) • x) = g ((1 - (1 : ℝ)) • x₀ + (1 : ℝ) • x) at h1S
  simpa using h1S

/-- Bundled continuous-map (`C(U₁, Y)`) formulation of `existsUnique_implicit_function_banach`:
there exists an open neighborhood $U_1$ of $x_0$ supporting a unique continuous map
$g \in C(U_1, Y)$ such that $g(x_0) = y_0$ and $f(x, g(x)) = 0$ for all $x \in U_1$. -/
theorem existsUnique_implicit_function_continuousMap
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (X × Y)} {x₀ : X} {y₀ : Y} {f : X × Y → Z} {D₂f : X × Y → (Y →L[ℝ] Z)}
    (hU : IsOpen U) (hmem : (x₀, y₀) ∈ U) (hf : ContinuousOn f U) (hf₀ : f (x₀, y₀) = 0)
    (hderiv : ∀ p ∈ U, HasFDerivAt (fun y ↦ f (p.1, y)) (D₂f p) p.2)
    (hD₂f : ContinuousOn D₂f U) (e : Y ≃L[ℝ] Z) (he : (e : Y →L[ℝ] Z) = D₂f (x₀, y₀)) :
    ∃ U₁ : Set X, IsOpen U₁ ∧ ∃ hx₀ : x₀ ∈ U₁,
      ∃! g : C(U₁, Y), g ⟨x₀, hx₀⟩ = y₀ ∧
        (∀ x : U₁, (x.1, g x) ∈ U) ∧ ∀ x : U₁, f (x.1, g x) = 0 := by
  obtain ⟨U₁, hU₁_open, hx₀, g, hg_cont, hgx₀, hg_sol, hg_uniq⟩ :=
    existsUnique_implicit_function_banach hU hmem hf hf₀ hderiv hD₂f e he
  let gC : C(U₁, Y) := ⟨U₁.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
  refine ⟨U₁, hU₁_open, hx₀, gC,
    ⟨hgx₀, fun x ↦ (hg_sol x.1 x.2).1, fun x ↦ (hg_sol x.1 x.2).2⟩, ?_⟩
  rintro g' ⟨hg'x₀, -, hg'_zero⟩; classical
  let g'_ext : X → Y := fun x ↦ if hx : x ∈ U₁ then g' ⟨x, hx⟩ else y₀
  have hrestrict : U₁.domRestrict g'_ext = g' := by ext x; simp [g'_ext, x.2]
  have hg'_cont : ContinuousOn g'_ext U₁ := by
    rw [continuousOn_iff_continuous_domRestrict, hrestrict]; exact g'.continuous
  have heq : Set.EqOn g'_ext g U₁ := hg_uniq g'_ext hg'_cont (by simp [g'_ext, hx₀, hg'x₀])
    (fun x hx ↦ by simpa [g'_ext, hx] using hg'_zero ⟨x, hx⟩)
  ext x; simpa [gC, g'_ext, x.2] using heq x.2

/-- Banach open-mapping specialization of `existsUnique_implicit_function_banach`: when both $Y$
and $Z$ are real Banach spaces, bijectivity of the continuous partial Fréchet derivative
$D_2 f(x_0, y_0) : Y \to_L Z$ automatically makes it a continuous linear homeomorphism. -/
theorem existsUnique_implicit_function_banach_of_bijective
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {U : Set (X × Y)} {x₀ : X} {y₀ : Y} {f : X × Y → Z} {D₂f : X × Y → (Y →L[ℝ] Z)}
    (hU : IsOpen U) (hmem : (x₀, y₀) ∈ U) (hf : ContinuousOn f U) (hf₀ : f (x₀, y₀) = 0)
    (hderiv : ∀ p ∈ U, HasFDerivAt (fun y ↦ f (p.1, y)) (D₂f p) p.2)
    (hD₂f : ContinuousOn D₂f U) (hbij : Function.Bijective (D₂f (x₀, y₀))) :
    ∃ U₁ : Set X, IsOpen U₁ ∧ x₀ ∈ U₁ ∧
      ∃ g : X → Y, ContinuousOn g U₁ ∧ g x₀ = y₀ ∧
        (∀ x ∈ U₁, (x, g x) ∈ U ∧ f (x, g x) = 0) ∧
        ∀ g' : X → Y, ContinuousOn g' U₁ → g' x₀ = y₀ →
          (∀ x ∈ U₁, f (x, g' x) = 0) → Set.EqOn g' g U₁ :=
  have ⟨e, he⟩ := (ContinuousLinearMap.isInvertible_iff_bijective (f := D₂f (x₀, y₀))).mpr hbij
  existsUnique_implicit_function_banach hU hmem hf hf₀ hderiv hD₂f e he

end BanachImplicitFunction

/-! ### 2. Commuting Linear ODE Systems: Counterexamples and Sharp Repairs -/

section CommutingLinearODESystem

/-- Uniqueness helper on a convex interval $J \subseteq \mathbb{R}$: for any continuous path of
bounded linear operators $M : \mathbb{R} \to X \to_L X$ on a real Banach space $X$, any curve
$Z : \mathbb{R} \to X$ solving $Z'(s) = M(s)(Z(s))$ within $J$ with $Z(x_0) = 0$ vanishes on $J$. -/
private lemma eq_zero_of_hasDerivWithinAt_clm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {M : ℝ → X →L[ℝ] X} (hM : Continuous M)
    {J : Set ℝ} (hJ : Convex ℝ J) {x₀ : ℝ} (hx₀ : x₀ ∈ J) {Z : ℝ → X}
    (hZ₀ : Z x₀ = 0) (hZ : ∀ s ∈ J, HasDerivWithinAt Z (M s (Z s)) J s)
    {x : ℝ} (hx : x ∈ J) : Z x = 0 := by
  let F : ℝ → X := fun s ↦ TauCeti.linearPropagator M x₀ s (Z s)
  have hF : ∀ s ∈ J, HasDerivWithinAt F 0 J s := fun s hs ↦ by
    refine (((TauCeti.hasDerivAt_linearPropagator_right hM x₀ s).hasDerivWithinAt).clm_apply
      (hZ s hs)).congr_deriv ?_
    simp [ContinuousLinearMap.mul_def]
  have hle := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hF
    (fun _ _ ↦ norm_zero.le) hx₀ hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  have hFx : F x = 0 := hle.trans (by simp [F, hZ₀])
  calc Z x = (TauCeti.linearPropagator M x x₀ * TauCeti.linearPropagator M x₀ x) (Z x) := by
          rw [TauCeti.linearPropagator_mul_swap hM x x₀]; rfl
    _ = TauCeti.linearPropagator M x x₀ (F x) := rfl
    _ = 0 := by rw [hFx, map_zero]

private def matrixEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  { toFun M := M i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    cont := (continuous_apply j).comp (continuous_apply i) }

@[simp]
private lemma matrixEntryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntryCLM i j M = M i j := rfl

private lemma continuous_matrix_frobenius {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Continuous f) :
    @Continuous α (Matrix (Fin n) (Fin n) ℝ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace f := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply_apply i j).comp hf

private lemma instTopologicalSpaceMatrix_eq_frobenius (n : ℕ) :
    (instTopologicalSpaceMatrix : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)) =
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let t₁ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) := instTopologicalSpaceMatrix
  let t₂ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  refine le_antisymm ((@continuous_id_iff_le _ t₁ t₂).mp ?_) ((@continuous_id_iff_le _ t₂ t₁).mp ?_)
  · exact continuous_matrix_frobenius (@continuous_id _ t₁)
  · let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) := t₂
    exact continuous_matrix (f := id) fun i j ↦ (matrixEntryCLM i j).continuous

private lemma exp_frobenius_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (by
        let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        exact inferInstance) M = NormedSpace.exp M := by
  have htopo := (instTopologicalSpaceMatrix_eq_frobenius n).symm
  revert M
  exact Eq.ndrec (motive := fun t ↦
    ∀ (ht : @IsTopologicalRing (Matrix (Fin n) (Fin n) ℝ) t _),
      ∀ M, @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _ t ht M = NormedSpace.exp M)
    (fun _ _ ↦ rfl) htopo _

private def matrixMulVecCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ∑ j : Fin n, ∑ i : Fin n,
    A i j • (ContinuousLinearMap.proj (R := ℝ) j).smulRight (Pi.single i (1 : ℝ))

private lemma matrixMulVecCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixMulVecCLM A v = A.mulVec v := by
  ext k; simp [matrixMulVecCLM, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma continuous_matrixMulVecCLM {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, Continuous (fun t ↦ A t i j)) :
    Continuous (fun t ↦ matrixMulVecCLM (A t)) := by
  unfold matrixMulVecCLM; fun_prop

private lemma hasDerivWithinAt_mulVec {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {v : ℝ → (Fin n → ℝ)} {v' : Fin n → ℝ}
    {S : Set ℝ} {t : ℝ} (hM : HasDerivWithinAt M M' S t) (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun s ↦ (M s).mulVec (v s)) (M'.mulVec (v t) + (M t).mulVec v') S t := by
  rw [hasDerivWithinAt_pi]
  intro i
  have hMi : ∀ j : Fin n, HasDerivWithinAt (fun s ↦ M s i j) (M' i j) S t := fun j ↦
    (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t hM
  have hvj : ∀ j : Fin n, HasDerivWithinAt (fun s ↦ v s j) (v' j) S t := hasDerivWithinAt_pi.mp hv
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin n, M s i j * v s j)
      (∑ j : Fin n, (M' i j * v t j + M t i j * v' j)) S t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ by simpa [add_comm] using (hMi j).fun_mul (hvj j)
  simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum

private lemma hasDerivWithinAt_exp_of_commute {n : ℕ} {G : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G' : Matrix (Fin n) (Fin n) ℝ} {S : Set ℝ} {t : ℝ}
    (hG : HasDerivWithinAt G G' S t) (hcomm : Commute G' (G t)) :
    HasDerivWithinAt (fun s ↦ NormedSpace.exp (G s)) (G' * NormedSpace.exp (G t)) S t := by
  let exp₀ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp
  change HasDerivWithinAt (fun s ↦ exp₀ (G s)) (G' * exp₀ (G t)) S t
  let _ : UniformSpace (Matrix (Fin n) (Fin n) ℝ) := PseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hexp : HasDerivWithinAt (fun s ↦ NormedSpace.exp (G s))
      (G' * NormedSpace.exp (G t)) S t := by
    refine ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (G t)).comp_hasDerivWithinAt t hG).congr_deriv ?_
    rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) (G t) G']
    have hcongr : ∀ τ : ℝ,
        NormedSpace.exp ((1 - τ) • G t) * G' * NormedSpace.exp (τ • G t) =
          G' * NormedSpace.exp (G t) := fun τ ↦ by
      rw [((hcomm.smul_right (1 - τ)).exp_right).symm.eq, Matrix.mul_assoc,
        ← NormedSpace.exp_add_smul (G t) (1 - τ) τ, sub_add_cancel, one_smul]
    simp_rw [hcongr]
    simp [intervalIntegral.integral_const]
  exact (hexp.congr (fun s _ ↦ (exp_frobenius_eq (G s)).symm)
    (exp_frobenius_eq (G t)).symm).congr_deriv (by rw [exp_frobenius_eq])

/-- Counterexample refuting the unexponentiated fundamental-matrix formula
$\Phi(t) := \int_0^t A(s)\,ds$: for $n = 1$, $T = 1$, and constant matrix $A(t) = 1$, $A(t)$
commutes with $\int_0^t A(s)\,ds$ on $[0, 1]$, yet $\Phi(0) = 0$ is non-invertible and $\Phi$
fails the matrix differential equation $\Phi'(t) = A(t)\Phi(t)$ at $t = 1/2$. -/
theorem not_fundamentalMatrix_integral_matrix :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Φ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, A s
    ContinuousOn A (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      A t * (∫ s in (0 : ℝ)..t, A s) = (∫ s in (0 : ℝ)..t, A s) * A t) ∧
    Φ 0 = 0 ∧
    ¬ IsUnit (Φ 0) ∧
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ (A t * Φ t) (Set.Icc 0 1) t) := by
  intro A Φ
  have hΦ_eq : ∀ t : ℝ, Φ t = t • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun t ↦ by simp [Φ, A]
  refine ⟨continuousOn_const, fun t _ ↦ by simp [A], by simp [Φ], ?_, ?_⟩
  · rw [show Φ 0 = 0 by simp [Φ], Matrix.isUnit_iff_isUnit_det]; simp
  · intro hderiv
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hd₁ : HasDerivWithinAt Φ (A (1 / 2) * Φ (1 / 2)) (Set.Icc 0 1) (1 / 2) :=
      hderiv (1 / 2) hmem
    have hd₂ : HasDerivWithinAt Φ 1 (Set.Icc 0 1) (1 / 2) := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ t • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Set.Icc 0 1) (1 / 2) :=
        (hasDerivWithinAt_id (1 / 2) (Set.Icc 0 1)).smul_const 1
      simpa [funext hΦ_eq] using hlin
    have huniq := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) (1 / 2) hmem).eq_deriv _ hd₁ hd₂
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) huniq
    simp [A, hΦ_eq] at h00

private def heisenbergN₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
private def heisenbergN₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 2 1
private def heisenbergN₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 2 1

private lemma heisenberg_sq (α β : ℝ) :
    (α • heisenbergN₁ + β • heisenbergN₂) ^ 2 = (α * β) • heisenbergN₃ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, heisenbergN₁, heisenbergN₂, heisenbergN₃, Matrix.single_apply]

private lemma heisenberg_cube (α β : ℝ) : (α • heisenbergN₁ + β • heisenbergN₂) ^ 3 = 0 := by
  rw [pow_succ, heisenberg_sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, heisenbergN₁, heisenbergN₂, heisenbergN₃, Matrix.single_apply]

private lemma exp_heisenberg (α β : ℝ) :
    NormedSpace.exp (α • heisenbergN₁ + β • heisenbergN₂) =
      1 + (α • heisenbergN₁ + β • heisenbergN₂) + (α * β / 2) • heisenbergN₃ := by
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, pow_one, Nat.factorial_two]
    rw [heisenberg_sq]; ext i j; simp [smul_smul, div_eq_mul_inv, mul_comm]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, heisenberg_cube, zero_mul, smul_zero]

private lemma exp_heisenberg_mulVec_e₂ (α β : ℝ) :
    (NormedSpace.exp (α • heisenbergN₁ + β • heisenbergN₂)).mulVec ![0, 0, 1] =
      ![α * β / 2, β, 1] := by
  rw [exp_heisenberg]; ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, heisenbergN₁, heisenbergN₂,
      heisenbergN₃, Matrix.single_apply]

private def heisenbergPhi₁ (t : ℝ) : ℝ := if t ≤ 1 then t * (1 - t) ^ 2 else 0
private def heisenbergDPhi₁ (t : ℝ) : ℝ := if t ≤ 1 then (1 - t) * (1 - 3 * t) else 0
private def heisenbergPhi₂ (t : ℝ) : ℝ := if t ≤ 1 then 0 else (t - 1) ^ 2
private def heisenbergDPhi₂ (t : ℝ) : ℝ := if t ≤ 1 then 0 else 2 * (t - 1)

private lemma continuous_heisenbergDPhi₁ : Continuous heisenbergDPhi₁ := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    fun x hx ↦ by subst hx; ring

private lemma continuous_heisenbergDPhi₂ : Continuous heisenbergDPhi₂ := by
  refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
    fun x hx ↦ by subst hx; ring

private lemma hasDerivAt_heisenbergPhi₁ (t : ℝ) :
    HasDerivAt heisenbergPhi₁ (heisenbergDPhi₁ t) t := by
  have hp : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x * (1 - x) ^ 2) ((1 - s) * (1 - 3 * s)) s := fun s ↦
    ((hasDerivAt_id s).fun_mul (((hasDerivAt_id s).const_sub 1).fun_pow 2)).congr_deriv
      (by dsimp; ring)
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [heisenbergDPhi₁, ite_eq_left ht.le]
    refine (hp t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using ite_eq_left (mem_Iio.mp hs).le
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    have hd1 : heisenbergDPhi₁ 1 = 0 := by rw [heisenbergDPhi₁, ite_eq_left le_rfl]; ring
    rw [hd1]
    have hL : HasDerivWithinAt heisenbergPhi₁ 0 (Set.Iic 1) 1 :=
      (by simpa using (hp 1).hasDerivWithinAt :
        HasDerivWithinAt (fun x : ℝ ↦ x * (1 - x) ^ 2) 0 (Set.Iic 1) 1).congr
        (fun s hs ↦ ite_eq_left (mem_Iic.mp hs)) (by simp [heisenbergPhi₁])
    have hR : HasDerivWithinAt heisenbergPhi₁ 0 (Set.Ici 1) 1 :=
      (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr
        (fun s hs ↦ (eq_or_lt_of_le (mem_Ici.mp hs)).elim
          (fun h ↦ by subst h; simp [heisenbergPhi₁]) (fun h ↦ ite_eq_right (not_le.mpr h)))
        (by simp [heisenbergPhi₁])
    exact hL.union hR
  · rw [heisenbergDPhi₁, ite_eq_right (not_le.mpr ht)]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using ite_eq_right (not_le.mpr (mem_Ioi.mp hs))

private lemma hasDerivAt_heisenbergPhi₂ (t : ℝ) :
    HasDerivAt heisenbergPhi₂ (heisenbergDPhi₂ t) t := by
  have hp : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (s - 1)) s := fun s ↦
    (((hasDerivAt_id s).sub_const 1).fun_pow 2).congr_deriv (by dsimp; ring)
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [heisenbergDPhi₂, ite_eq_left ht.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using ite_eq_left (mem_Iio.mp hs).le
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    have hd1 : heisenbergDPhi₂ 1 = 0 := by rw [heisenbergDPhi₂, ite_eq_left le_rfl]
    rw [hd1]
    have hL : HasDerivWithinAt heisenbergPhi₂ 0 (Set.Iic 1) 1 :=
      (hasDerivWithinAt_const 1 (Set.Iic 1) (0 : ℝ)).congr
        (fun s hs ↦ ite_eq_left (mem_Iic.mp hs)) (by simp [heisenbergPhi₂])
    have hR : HasDerivWithinAt heisenbergPhi₂ 0 (Set.Ici 1) 1 :=
      (by simpa using (hp 1).hasDerivWithinAt :
        HasDerivWithinAt (fun x : ℝ ↦ (x - 1) ^ 2) 0 (Set.Ici 1) 1).congr
        (fun s hs ↦ (eq_or_lt_of_le (mem_Ici.mp hs)).elim
          (fun h ↦ by subst h; simp [heisenbergPhi₂]) (fun h ↦ ite_eq_right (not_le.mpr h)))
        (by simp [heisenbergPhi₂])
    exact hL.union hR
  · rw [heisenbergDPhi₂, ite_eq_right (not_le.mpr ht)]
    refine (hp t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using ite_eq_right (not_le.mpr (mem_Ioi.mp hs))

private def heisenbergA (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  heisenbergDPhi₁ t • heisenbergN₁ + heisenbergDPhi₂ t • heisenbergN₂

private lemma continuous_heisenbergA : Continuous heisenbergA :=
  (continuous_heisenbergDPhi₁.smul continuous_const).add
    (continuous_heisenbergDPhi₂.smul continuous_const)

private lemma integral_heisenbergA (a b : ℝ) :
    ∫ ξ in a..b, heisenbergA ξ = (heisenbergPhi₁ b - heisenbergPhi₁ a) • heisenbergN₁ +
      (heisenbergPhi₂ b - heisenbergPhi₂ a) • heisenbergN₂ := by
  let _ : UniformSpace (Matrix (Fin 3) (Fin 3) ℝ) := PseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_heisenbergPhi₁ x)
    (continuous_heisenbergDPhi₁.intervalIntegrable a b)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_heisenbergPhi₂ x)
    (continuous_heisenbergDPhi₂.intervalIntegrable a b)
  have hi₁ : IntervalIntegrable (fun ξ ↦ heisenbergDPhi₁ ξ • heisenbergN₁)
      MeasureTheory.volume a b :=
    (continuous_heisenbergDPhi₁.smul continuous_const).intervalIntegrable a b
  have hi₂ : IntervalIntegrable (fun ξ ↦ heisenbergDPhi₂ ξ • heisenbergN₂)
      MeasureTheory.volume a b :=
    (continuous_heisenbergDPhi₂.smul continuous_const).intervalIntegrable a b
  change ∫ ξ in a..b, (heisenbergDPhi₁ ξ • heisenbergN₁ + heisenbergDPhi₂ ξ • heisenbergN₂) = _
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, h₁, h₂]

private lemma heisenberg_first_coord_gt_one {τ : ℝ} (hτ : 1 < τ) :
    (∫ s in (0 : ℝ)..τ, (NormedSpace.exp (∫ ξ in s..τ, heisenbergA ξ)).mulVec ![0, 0, 1]) 0 =
      -(τ - 1) ^ 2 / 24 := by
  have hc₁ : Continuous heisenbergPhi₁ :=
    Differentiable.continuous fun x ↦ (hasDerivAt_heisenbergPhi₁ x).differentiableAt
  have hc₂ : Continuous heisenbergPhi₂ :=
    Differentiable.continuous fun x ↦ (hasDerivAt_heisenbergPhi₂ x).differentiableAt
  have hvec_eq : ∀ s : ℝ, (NormedSpace.exp (∫ ξ in s..τ, heisenbergA ξ)).mulVec ![0, 0, 1] =
      ![(heisenbergPhi₁ τ - heisenbergPhi₁ s) * (heisenbergPhi₂ τ - heisenbergPhi₂ s) / 2,
        heisenbergPhi₂ τ - heisenbergPhi₂ s, 1] := fun s ↦ by
    simp only [integral_heisenbergA s τ, exp_heisenberg_mulVec_e₂]
  have hvec_cont : Continuous
      (fun s : ℝ ↦ (NormedSpace.exp (∫ ξ in s..τ, heisenbergA ξ)).mulVec ![0, 0, 1]) := by
    rw [funext hvec_eq, continuous_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop
  let proj₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  have hproj := proj₀.intervalIntegral_comp_comm
    (hvec_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
  change proj₀
    (∫ s in (0 : ℝ)..τ, (NormedSpace.exp (∫ ξ in s..τ, heisenbergA ξ)).mulVec ![0, 0, 1]) = _
  rw [← hproj]
  have hscalar_cont : Continuous (fun s : ℝ ↦
      (heisenbergPhi₁ τ - heisenbergPhi₁ s) * (heisenbergPhi₂ τ - heisenbergPhi₂ s) / 2) := by
    fun_prop
  have heval : (fun s : ℝ ↦ proj₀
      ((NormedSpace.exp (∫ ξ in s..τ, heisenbergA ξ)).mulVec ![0, 0, 1])) = fun s : ℝ ↦
      (heisenbergPhi₁ τ - heisenbergPhi₁ s) * (heisenbergPhi₂ τ - heisenbergPhi₂ s) / 2 := by
    ext s; simp [proj₀, hvec_eq s]
  rw [heval, ← intervalIntegral.integral_add_adjacent_intervals
    (hscalar_cont.intervalIntegrable 0 1) (hscalar_cont.intervalIntegrable 1 τ)]
  have hτ₁ : heisenbergPhi₁ τ = 0 := ite_eq_right (not_le.mpr hτ)
  have hτ₂ : heisenbergPhi₂ τ = (τ - 1) ^ 2 := ite_eq_right (not_le.mpr hτ)
  have hint₂ : (∫ s in (1 : ℝ)..τ, (heisenbergPhi₁ τ - heisenbergPhi₁ s) *
      (heisenbergPhi₂ τ - heisenbergPhi₂ s) / 2) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hτ.le] at hs
    have hs1 : heisenbergPhi₁ s = 0 := (eq_or_lt_of_le hs.1).elim
      (fun h ↦ by subst h; simp [heisenbergPhi₁]) (fun h ↦ ite_eq_right (not_le.mpr h))
    simp [hτ₁, hs1]
  have hint₁ : (∫ s in (0 : ℝ)..1, (heisenbergPhi₁ τ - heisenbergPhi₁ s) *
      (heisenbergPhi₂ τ - heisenbergPhi₂ s) / 2) = -(τ - 1) ^ 2 / 24 := by
    have hcongr : (∫ s in (0 : ℝ)..1, (heisenbergPhi₁ τ - heisenbergPhi₁ s) *
        (heisenbergPhi₂ τ - heisenbergPhi₂ s) / 2) =
        ∫ s in (0 : ℝ)..1, (-((τ - 1) ^ 2 / 2)) * (s * (1 - s) ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [hτ₁, hτ₂]; simp only [heisenbergPhi₁, heisenbergPhi₂, hs.2, ↓reduceIte]; ring
    let P : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - 2 * s ^ 3 / 3 + s ^ 4 / 4
    have hP : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt P (s * (1 - s) ^ 2) s := fun s _ ↦
      ((((hasDerivAt_id s).fun_pow 2).div_const 2).fun_sub
        ((((hasDerivAt_id s).fun_pow 3).const_mul 2).div_const 3) |>.fun_add
        (((hasDerivAt_id s).fun_pow 4).div_const 4)).congr_deriv (by dsimp; ring)
    have hintP : IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) ^ 2) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ s * (1 - s) ^ 2).intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hP hintP]
    norm_num [P]; ring
  rw [hint₁, hint₂, add_zero]

/-- Three-dimensional Heisenberg counterexample refuting the representation formula
$X(t) = \int_0^t \exp(\int_s^t A(\xi)\,d\xi) B(s)\,ds$ under the sole hypothesis
$[A(t), \int_0^t A(s)\,ds] = 0$: on $[0, 2]$, a continuous $3 \times 3$ strictly upper-triangular
matrix path $A$ commutes with $\int_0^t A(s)\,ds$ at every $t \in [0, 2]$, yet the formula fails
to satisfy $X'(t) = A(t) X(t) + B(t)$ at $t = 3/2$. -/
theorem not_solution_integral_exp_of_commute_integral :
    ∃ (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ → (Fin 3 → ℝ)),
      ContinuousOn A (Set.Icc 0 2) ∧
      ContinuousOn B (Set.Icc 0 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2,
        A t * (∫ s in (0 : ℝ)..t, A s) = (∫ s in (0 : ℝ)..t, A s) * A t) ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 2,
        HasDerivWithinAt
          (fun τ ↦ ∫ s in (0 : ℝ)..τ, (NormedSpace.exp (∫ ξ in s..τ, A ξ)).mulVec (B s))
          ((A t).mulVec
            (∫ s in (0 : ℝ)..t, (NormedSpace.exp (∫ ξ in s..t, A ξ)).mulVec (B s)) + B t)
          (Set.Icc 0 2) t) := by
  let B : ℝ → (Fin 3 → ℝ) := fun _ ↦ ![0, 0, 1]
  have hN₁_sq : heisenbergN₁ * heisenbergN₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, heisenbergN₁, Matrix.single_apply]
  have hN₂_sq : heisenbergN₂ * heisenbergN₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, heisenbergN₂, Matrix.single_apply]
  refine ⟨heisenbergA, B, continuous_heisenbergA.continuousOn, continuousOn_const, ?_, ?_⟩
  · intro t _
    rw [integral_heisenbergA 0 t]
    have hp₁0 : heisenbergPhi₁ 0 = 0 := by simp [heisenbergPhi₁]
    have hp₂0 : heisenbergPhi₂ 0 = 0 := by simp [heisenbergPhi₂]
    rw [hp₁0, hp₂0, sub_zero, sub_zero]
    by_cases ht : t ≤ 1
    · have hA_t : heisenbergA t = heisenbergDPhi₁ t • heisenbergN₁ := by
        simp [heisenbergA, heisenbergDPhi₂, ht]
      rw [hA_t, show heisenbergPhi₂ t = 0 from ite_eq_left ht, zero_smul, add_zero,
        smul_mul_smul_comm, smul_mul_smul_comm, hN₁_sq, smul_zero, smul_zero]
    · have hA_t : heisenbergA t = heisenbergDPhi₂ t • heisenbergN₂ := by
        simp [heisenbergA, heisenbergDPhi₁, ht]
      rw [hA_t, show heisenbergPhi₁ t = 0 from ite_eq_right ht, zero_smul, zero_add,
        smul_mul_smul_comm, smul_mul_smul_comm, hN₂_sq, smul_zero, smul_zero]
  · intro hsol
    let X : ℝ → (Fin 3 → ℝ) :=
      fun τ ↦ ∫ s in (0 : ℝ)..τ, (NormedSpace.exp (∫ ξ in s..τ, heisenbergA ξ)).mulVec (B s)
    let proj₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
    have hmem : (3 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by norm_num
    have hd_ode : HasDerivWithinAt (fun τ ↦ X τ 0)
        (((heisenbergA (3 / 2)).mulVec (X (3 / 2)) + B (3 / 2)) 0) (Set.Icc 0 2) (3 / 2) :=
      proj₀.hasFDerivAt.comp_hasDerivWithinAt (3 / 2) (hsol (3 / 2) hmem)
    have hrhs0 : ((heisenbergA (3 / 2)).mulVec (X (3 / 2)) + B (3 / 2)) 0 = 0 := by
      simp [heisenbergA, B, heisenbergDPhi₁, show ¬ ((3 / 2 : ℝ) ≤ 1) by norm_num,
        Matrix.mulVec, dotProduct, heisenbergN₂]
    rw [hrhs0] at hd_ode
    have hd_actual : HasDerivWithinAt (fun τ ↦ X τ 0) (-1 / 24 : ℝ) (Set.Icc 0 2) (3 / 2) := by
      have hpoly : HasDerivAt (fun τ : ℝ ↦ -(τ - 1) ^ 2 / 24) (-1 / 24 : ℝ) (3 / 2) :=
        (((((hasDerivAt_id (3 / 2 : ℝ)).sub_const 1).fun_pow 2).fun_neg).div_const 24).congr_deriv
          (by dsimp; norm_num)
      refine (hpoly.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)] with τ hτ
        using heisenberg_first_coord_gt_one hτ
    have huniq :=
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) (3 / 2) hmem).eq_deriv _ hd_ode hd_actual
    norm_num at huniq

/-- **Martin's theorem for linear ODE systems commuting with their integral.** Let $T > 0$,
$A : \mathbb{R} \to M_n(\mathbb{R})$ and $B : \mathbb{R} \to \mathbb{R}^n$ be continuous on
$[0, T]$, and assume $A(t)$ commutes with $\int_0^t A(s)\,ds$ for every $t \in [0, T]$. Then:
1. $\Phi(t) := \exp(\int_0^t A(s)\,ds)$ satisfies $\Phi(0) = 1$, is invertible on $[0, T]$ with
   explicit inverse $\exp(-\int_0^t A(s)\,ds)$, and solves $\Phi'(t) = A(t)\Phi(t)$ within
   $[0, T]$;
2. $X(t) := \Phi(t) \int_0^t \exp(-\int_0^s A(\xi)\,d\xi) B(s)\,ds$ belongs to $C^1([0, T])$ and
   is the unique curve on $[0, T]$ solving $X(0) = 0$ and $X'(t) = A(t) X(t) + B(t)$. -/
theorem existsUnique_commute_integral_ode_system {n : ℕ} {T : ℝ} (hT : 0 < T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → (Fin n → ℝ)}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hcomm : ∀ t ∈ Set.Icc 0 T,
      A t * (∫ s in (0 : ℝ)..t, A s) = (∫ s in (0 : ℝ)..t, A s) * A t) :
    let Φ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ NormedSpace.exp (∫ s in (0 : ℝ)..t, A s)
    let X : ℝ → (Fin n → ℝ) := fun t ↦
      (Φ t).mulVec (∫ s in (0 : ℝ)..t,
        (NormedSpace.exp (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s))
    Φ 0 = 1 ∧
    (∀ t ∈ Set.Icc 0 T, IsUnit (Φ t) ∧
      Φ t * NormedSpace.exp (-∫ s in (0 : ℝ)..t, A s) = 1 ∧
      NormedSpace.exp (-∫ s in (0 : ℝ)..t, A s) * Φ t = 1) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Φ (A t * Φ t) (Set.Icc 0 T) t) ∧
    ContDiffOn ℝ 1 X (Set.Icc 0 T) ∧
    X 0 = 0 ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt X ((A t).mulVec (X t) + B t) (Set.Icc 0 T) t) ∧
    ∀ Y : ℝ → (Fin n → ℝ), Y 0 = 0 →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Y ((A t).mulVec (Y t) + B t) (Set.Icc 0 T) t) →
      Set.EqOn Y X (Set.Icc 0 T) := by
  let exp₀ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  intro Φ X
  let J := Set.Icc (0 : ℝ) T
  have hΦ_inv : ∀ t : ℝ, Φ t * exp₀ (-∫ s in (0 : ℝ)..t, A s) = 1 ∧
      exp₀ (-∫ s in (0 : ℝ)..t, A s) * Φ t = 1 := fun t ↦ by
    let I_t : Matrix (Fin n) (Fin n) ℝ := ∫ s in (0 : ℝ)..t, A s
    refine ⟨?_, ?_⟩
    · change NormedSpace.exp I_t * NormedSpace.exp (-I_t) = 1
      rw [← Matrix.exp_add_of_commute I_t (-I_t) (Commute.refl I_t).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    · change NormedSpace.exp (-I_t) * NormedSpace.exp I_t = 1
      rw [← Matrix.exp_add_of_commute (-I_t) I_t (Commute.refl I_t).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
  have hΦ_unit : ∀ t : ℝ, IsUnit (Φ t) := fun t ↦ Matrix.isUnit_exp (∫ s in (0 : ℝ)..t, A s)
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hX0 : X 0 = 0 := by simp [X]
  let A_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ A (Set.projIcc 0 T hT.le t)
  let B_ext : ℝ → (Fin n → ℝ) := fun t ↦ B (Set.projIcc 0 T hT.le t)
  have hA_ext_frob : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace A_ext :=
    continuous_matrix_frobenius <|
      hA.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  let _ : UniformSpace (Matrix (Fin n) (Fin n) ℝ) := PseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hA_ext_cont : Continuous A_ext := hA_ext_frob
  have hB_ext_cont : Continuous B_ext :=
    hB.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hA_eq : ∀ t ∈ J, A_ext t = A t := fun t ht ↦ by simp [A_ext, Set.projIcc_of_mem hT.le ht]
  have hB_eq : ∀ t ∈ J, B_ext t = B t := fun t ht ↦ by simp [B_ext, Set.projIcc_of_mem hT.le ht]
  let G_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, A_ext s
  have hG_ext_deriv : ∀ t : ℝ, HasDerivAt G_ext (A_ext t) t :=
    fun t ↦ (hA_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG_eq : ∀ t ∈ J, G_ext t = ∫ s in (0 : ℝ)..t, A s := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact hA_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hG_within : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ ∫ ξ in (0 : ℝ)..s, A ξ) (A t) J t :=
    fun t ht ↦ (hA_eq t ht ▸ (hG_ext_deriv t).hasDerivWithinAt).congr
      (fun s hs ↦ (hG_eq s hs).symm) (hG_eq t ht).symm
  have hΦ_deriv : ∀ t ∈ J, HasDerivWithinAt Φ (A t * Φ t) J t := fun t ht ↦
    hasDerivWithinAt_exp_of_commute (hG_within t ht) (hcomm t ht)
  let K_ext : ℝ → (Fin n → ℝ) := fun s ↦ (NormedSpace.exp (-G_ext s)).mulVec (B_ext s)
  have hG_ext_c1 : ContDiff ℝ 1 G_ext :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hG_ext_deriv t).differentiableAt,
      by simpa [funext fun t ↦ (hG_ext_deriv t).deriv] using hA_ext_cont⟩
  have hΦ_ext_c1 : ContDiff ℝ 1 (fun t ↦ NormedSpace.exp (G_ext t)) :=
    (NormedSpace.contDiff_exp ℝ).comp hG_ext_c1
  have hΨ_ext_cont : Continuous (fun s ↦ NormedSpace.exp (-G_ext s)) :=
    (NormedSpace.contDiff_exp ℝ (k := 1)).continuous.comp hG_ext_c1.continuous.neg
  have hK_ext_cont : Continuous K_ext := by
    refine continuous_pi fun i ↦ ?_
    have hsum : (fun s ↦ K_ext s i) =
        fun s ↦ ∑ j : Fin n, matrixEntryCLM i j (NormedSpace.exp (-G_ext s)) * B_ext s j := by
      ext s; simp [K_ext, Matrix.mulVec, dotProduct]
    rw [hsum]
    have _ : ∀ j : Fin n, Continuous (fun s ↦ matrixEntryCLM i j (NormedSpace.exp (-G_ext s))) :=
      fun j ↦ (matrixEntryCLM i j).continuous.comp hΨ_ext_cont
    fun_prop
  let H_ext : ℝ → (Fin n → ℝ) := fun t ↦ ∫ s in (0 : ℝ)..t, K_ext s
  have hH_ext_deriv : ∀ t : ℝ, HasDerivAt H_ext (K_ext t) t :=
    fun t ↦ (hK_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hH_ext_c1 : ContDiff ℝ 1 H_ext :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hH_ext_deriv t).differentiableAt,
      by simpa [funext fun t ↦ (hH_ext_deriv t).deriv] using hK_ext_cont⟩
  let X_ext : ℝ → (Fin n → ℝ) := fun t ↦ (NormedSpace.exp (G_ext t)).mulVec (H_ext t)
  have hX_ext_c1 : ContDiff ℝ 1 X_ext := by
    rw [contDiff_pi]; intro i
    have hcoord : (fun t ↦ X_ext t i) =
        fun t ↦ ∑ j : Fin n, (NormedSpace.exp (G_ext t)) i j * H_ext t j := by
      ext t; simp [X_ext, Matrix.mulVec, dotProduct]
    rw [hcoord]
    exact ContDiff.sum fun j _ ↦
      ((matrixEntryCLM i j).contDiff.comp hΦ_ext_c1).mul ((contDiff_pi.mp hH_ext_c1) j)
  have hK_eq : ∀ s ∈ J, K_ext s = (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s) := fun s hs ↦ by
    change (NormedSpace.exp (-G_ext s)).mulVec (B_ext s) =
      (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s)
    rw [exp_frobenius_eq, hG_eq s hs, hB_eq s hs]
  have hH_eq : ∀ t ∈ J,
      H_ext t = ∫ s in (0 : ℝ)..t, (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s) :=
    fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact hK_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hX_eq : ∀ t ∈ J, X_ext t = X t := fun t ht ↦ by
    change (NormedSpace.exp (G_ext t)).mulVec (H_ext t) = (exp₀ (∫ s in (0 : ℝ)..t, A s)).mulVec
      (∫ s in (0 : ℝ)..t, (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s))
    rw [exp_frobenius_eq, hG_eq t ht, hH_eq t ht]
  have hX_deriv : ∀ t ∈ J, HasDerivWithinAt X ((A t).mulVec (X t) + B t) J t := fun t ht ↦ by
    have hHt : HasDerivWithinAt
        (fun τ ↦ ∫ s in (0 : ℝ)..τ, (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s))
        ((exp₀ (-∫ ξ in (0 : ℝ)..t, A ξ)).mulVec (B t)) J t :=
      (hK_eq t ht ▸ (hH_ext_deriv t).hasDerivWithinAt).congr
        (fun s hs ↦ (hH_eq s hs).symm) (hH_eq t ht).symm
    refine (hasDerivWithinAt_mulVec (hΦ_deriv t ht) hHt).congr_deriv ?_
    rw [← Matrix.mulVec_mulVec _ (A t) (Φ t), Matrix.mulVec_mulVec _ (Φ t), (hΦ_inv t).1,
      Matrix.one_mulVec]
  refine ⟨hΦ0, fun t _ ↦ ⟨hΦ_unit t, (hΦ_inv t).1, (hΦ_inv t).2⟩,
    hΦ_deriv, hX_ext_c1.contDiffOn.congr fun t ht ↦ (hX_eq t ht).symm, hX0, hX_deriv, ?_⟩
  intro Y hY0 hY t ht
  let M : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun s ↦ matrixMulVecCLM (A_ext s)
  have hM_cont : Continuous M := continuous_matrixMulVecCLM (A := A_ext) fun i j ↦
    (matrixEntryCLM i j).continuous.comp hA_ext_cont
  have hZ : ∀ s ∈ J, HasDerivWithinAt (fun τ ↦ Y τ - X τ) (M s (Y s - X s)) J s := fun s hs ↦
    ((hY s hs).sub (hX_deriv s hs)).congr_deriv (by
      rw [matrixMulVecCLM_apply, hA_eq s hs, Matrix.mulVec_sub]; abel)
  exact sub_eq_zero.mp <| eq_zero_of_hasDerivWithinAt_clm hM_cont (convex_Icc 0 T)
    ⟨le_refl 0, hT.le⟩ (by simp [hY0, hX0]) hZ ht

/-- Commutation of a fixed matrix $M$ with $\int_a^b A(s)\,ds$ on $[0, T]$ when $M$ commutes
pointwise with $A$ across `uIcc a b`. -/
private lemma mul_integral_eq_integral_mul_of_commute {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A (Set.Icc 0 T))
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ s ∈ uIcc a b, M * A s = A s * M) :
    M * (∫ s in a..b, A s) = (∫ s in a..b, A s) * M := by
  let A_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ A (Set.projIcc 0 T hT τ)
  have hA_ext_frob : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace A_ext :=
    continuous_matrix_frobenius <|
      hA.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  let _ : UniformSpace (Matrix (Fin n) (Fin n) ℝ) := PseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hint : IntervalIntegrable A MeasureTheory.volume a b :=
    (hA_ext_frob.intervalIntegrable a b).congr fun s hs ↦ by
      simp [A_ext, Set.projIcc_of_mem hT ((ordConnected_Icc).uIcc_subset ha hb
        (uIoc_subset_uIcc hs))]
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) M
  let R : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M
  change L (∫ s in a..b, A s) = R (∫ s in a..b, A s)
  rw [← L.intervalIntegral_comp_comm hint, ← R.intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_congr fun s hs ↦ hM s hs

/-- **Pairwise-commuting linear ODE system representation.** When $A(t) A(s) = A(s) A(t)$ for all
$s, t \in [0, T]$ ($T > 0$), $A(t)$ commutes with $\int_0^t A(s)\,ds$, the fundamental matrix is
$\Phi(t) = \exp(\int_0^t A(s)\,ds)$, and $X(t) = \int_0^t \exp(\int_s^t A(\xi)\,d\xi) B(s)\,ds$ is
$C^1$ on $[0, T]$ and the unique solution of $X(0) = 0$, $X'(t) = A(t) X(t) + B(t)$. -/
theorem existsUnique_pairwise_commute_ode_system {n : ℕ} {T : ℝ} (hT : 0 < T)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → (Fin n → ℝ)}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hcomm : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, A t * A s = A s * A t) :
    let Φ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ NormedSpace.exp (∫ s in (0 : ℝ)..t, A s)
    let X : ℝ → (Fin n → ℝ) := fun t ↦
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp (∫ ξ in s..t, A ξ)).mulVec (B s)
    (∀ t ∈ Set.Icc 0 T,
      A t * (∫ s in (0 : ℝ)..t, A s) = (∫ s in (0 : ℝ)..t, A s) * A t) ∧
    Φ 0 = 1 ∧
    (∀ t ∈ Set.Icc 0 T, IsUnit (Φ t) ∧ HasDerivWithinAt Φ (A t * Φ t) (Set.Icc 0 T) t) ∧
    ContDiffOn ℝ 1 X (Set.Icc 0 T) ∧
    X 0 = 0 ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt X ((A t).mulVec (X t) + B t) (Set.Icc 0 T) t) ∧
    ∀ Y : ℝ → (Fin n → ℝ), Y 0 = 0 →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Y ((A t).mulVec (Y t) + B t) (Set.Icc 0 T) t) →
      Set.EqOn Y X (Set.Icc 0 T) := by
  let exp₀ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  intro Φ X
  let J := Set.Icc (0 : ℝ) T
  have h0J : (0 : ℝ) ∈ J := ⟨le_refl 0, hT.le⟩
  have hcomm_int : ∀ t ∈ J,
      A t * (∫ s in (0 : ℝ)..t, A s) = (∫ s in (0 : ℝ)..t, A s) * A t := fun t ht ↦
    mul_integral_eq_integral_mul_of_commute hT.le hA h0J ht (A t) fun s hs ↦
      hcomm s ((ordConnected_Icc).uIcc_subset h0J ht hs) t ht
  obtain ⟨hΦ0, hΦ_unit, hΦ_deriv, hX₁_c1, -, hX₁_deriv, hX₁_uniq⟩ :=
    existsUnique_commute_integral_ode_system hT hA hB hcomm_int
  let X₁ : ℝ → (Fin n → ℝ) := fun t ↦
    (Φ t).mulVec (∫ s in (0 : ℝ)..t,
      (NormedSpace.exp (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s))
  let A_ext : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ A (Set.projIcc 0 T hT.le τ)
  have hA_ext_frob : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace A_ext :=
    continuous_matrix_frobenius <|
      hA.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hX_eq : Set.EqOn X X₁ J := by
    intro t ht; symm
    have hsub : uIcc 0 t ⊆ J := (ordConnected_Icc).uIcc_subset h0J ht
    have hint_K : IntervalIntegrable
        (fun s ↦ (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s)) MeasureTheory.volume 0 t := by
      let _ : UniformSpace (Matrix (Fin n) (Fin n) ℝ) := PseudoMetricSpace.toUniformSpace
      let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      have hprim : Continuous (fun s ↦ ∫ ξ in (0 : ℝ)..s, A_ext ξ) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hA_ext_frob.intervalIntegrable a b) 0
      have hG_cont : ContinuousOn (fun s ↦ ∫ ξ in (0 : ℝ)..s, A ξ) (uIcc 0 t) :=
        hprim.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun ξ hξ ↦ by
          simp [A_ext, Set.projIcc_of_mem hT.le ((ordConnected_Icc).uIcc_subset h0J (hsub hs) hξ)]
      have hexp_cont : ContinuousOn
          (fun s ↦ NormedSpace.exp (-∫ ξ in (0 : ℝ)..s, A ξ)) (uIcc 0 t) :=
        (NormedSpace.contDiff_exp ℝ (k := 1)).continuous.comp_continuousOn hG_cont.neg
      have hprod_cont : ContinuousOn
          (fun s ↦ (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s)) (uIcc 0 t) := by
        rw [continuousOn_pi]; intro i
        have hcoord : (fun s ↦ ((exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s)) i) = fun s ↦
            ∑ j : Fin n,
              matrixEntryCLM i j (NormedSpace.exp (-∫ ξ in (0 : ℝ)..s, A ξ)) * B s j := by
          ext s; simp only [Matrix.mulVec, dotProduct, matrixEntryCLM_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [exp_frobenius_eq]
        rw [hcoord]
        have hterm : ∀ j : Fin n, ContinuousOn
            (fun s ↦ matrixEntryCLM i j (NormedSpace.exp (-∫ ξ in (0 : ℝ)..s, A ξ)) * B s j)
            (uIcc 0 t) := fun j ↦
          ((matrixEntryCLM i j).continuous.comp_continuousOn hexp_cont).mul
            ((continuousOn_pi.mp (hB.mono hsub)) j)
        refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun j s hj ih ↦ ?_
        exact ((hterm j).add ih).congr fun _ _ ↦ Finset.sum_insert hj
      exact hprod_cont.intervalIntegrable
    dsimp only [X₁]
    change (Φ t).mulVec (∫ s in (0 : ℝ)..t, (exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ)).mulVec (B s)) = X t
    rw [← matrixMulVecCLM_apply (Φ t), ← (matrixMulVecCLM (Φ t)).intervalIntegral_comp_comm hint_K]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsJ : s ∈ J := hsub hs
    rw [matrixMulVecCLM_apply, Matrix.mulVec_mulVec]
    have hcomm_ints : Commute (∫ u in (0 : ℝ)..t, A u) (-∫ ξ in (0 : ℝ)..s, A ξ) := by
      refine Commute.neg_right ?_
      change (∫ u in (0 : ℝ)..t, A u) * (∫ ξ in (0 : ℝ)..s, A ξ) =
        (∫ ξ in (0 : ℝ)..s, A ξ) * (∫ u in (0 : ℝ)..t, A u)
      refine mul_integral_eq_integral_mul_of_commute hT.le hA h0J hsJ
        (∫ u in (0 : ℝ)..t, A u) fun ξ hξ ↦ ?_
      have hξJ : ξ ∈ J := (ordConnected_Icc).uIcc_subset h0J hsJ hξ
      exact (mul_integral_eq_integral_mul_of_commute hT.le hA h0J ht (A ξ) fun u hu ↦
        hcomm u ((ordConnected_Icc).uIcc_subset h0J ht hu) ξ hξJ).symm
    have hadj : (∫ ξ in (0 : ℝ)..s, A ξ) + (∫ ξ in s..t, A ξ) = ∫ ξ in (0 : ℝ)..t, A ξ := by
      let _ : UniformSpace (Matrix (Fin n) (Fin n) ℝ) := PseudoMetricSpace.toUniformSpace
      let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      have hint_ab : ∀ a ∈ J, ∀ b ∈ J, IntervalIntegrable A MeasureTheory.volume a b :=
        fun a ha b hb ↦ (hA_ext_frob.intervalIntegrable a b).congr fun ξ hξ ↦ by
          simp [A_ext, Set.projIcc_of_mem hT.le
            ((ordConnected_Icc).uIcc_subset ha hb (uIoc_subset_uIcc hξ))]
      exact intervalIntegral.integral_add_adjacent_intervals (hint_ab 0 h0J s hsJ)
        (hint_ab s hsJ t ht)
    have hexp_mul : Φ t * exp₀ (-∫ ξ in (0 : ℝ)..s, A ξ) = NormedSpace.exp (∫ ξ in s..t, A ξ) := by
      dsimp only [Φ, exp₀]; rw [← Matrix.exp_add_of_commute _ _ hcomm_ints]; congr 1
      rw [← hadj]; abel
    rw [hexp_mul]
  have hX_deriv : ∀ t ∈ J, HasDerivWithinAt X ((A t).mulVec (X t) + B t) J t := fun t ht ↦ by
    have hd : HasDerivWithinAt X ((A t).mulVec (X₁ t) + B t) J t :=
      (hX₁_deriv t ht).congr hX_eq (hX_eq ht)
    rwa [← hX_eq ht] at hd
  refine ⟨hcomm_int, hΦ0, fun t ht ↦ ⟨(hΦ_unit t ht).1, hΦ_deriv t ht⟩,
    hX₁_c1.congr hX_eq, by simp [X], hX_deriv,
    fun Y hY0 hY t ht ↦ (hX₁_uniq Y hY0 hY ht).trans (hX_eq ht).symm⟩

end CommutingLinearODESystem

end Papers.arxiv_2506_08016

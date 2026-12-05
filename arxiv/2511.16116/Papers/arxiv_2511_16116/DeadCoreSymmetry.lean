module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Dat Khuu, Trung-Hieu Huynh, Hoang-Hung
   Vo, "Liouville--Type Results for Infinity Elliptic Equations Involving Gradient and
   Hardy--Hénon Nonlinearities", arXiv:2511.16116, https://arxiv.org/abs/2511.16116. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16116.Defs
public import Papers.arxiv_2511_16116.RadialParameters
public import Papers.arxiv_2511_16116.RegularityComparison

import PaperLib.Analysis.Viscosity.Semijet
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Viscosity Dead-Core Barriers, $\mathcal{O}(n)$ Radial Symmetry, and Plateau Points

Section 4 (`\label{sec: 4}`) of Khuu–Huynh–Vo (`arXiv:2511.16116v1`, lines 1456–1545 and
1817–1860) under standard Lean axioms:

1. **Radial dead-core viscosity supersolutions & barriers (`\label{u_solution_2}`)**:
   `isFracInftySupersolOn_radialDeadCore` bridges classical radial ODE supersolutions on
   $\rho_0 < \|x - x_0\| < R$ with free-boundary power growth at $\|x - x_0\| = \rho_0$ to
   viscosity supersolutions for all $\nu > 1$, specializing to `deadCoreBarrier` in the
   potential, combined Hardy–Hénon, and generalized Lane–Emden–Matukuma (LEM) regimes.
2. **Radial symmetry via $\mathcal{O}(n)$-invariance (`\label{gene_main_rad}`)**: Householder
   reflection transitivity on spheres (`exists_linearIsometryEquiv_map_eq_of_norm_eq`,
   `exists_orthogonalGroup_map_eq_of_norm_eq`) and radial symmetry of unique Dirichlet viscosity
   solutions (`radial_of_unique_dirichletSolOn_ball`,
   `radial_of_unique_nonneg_dirichletSolOn_ball`,
   `radial_of_unique_dirichletSolOn_ball_euclidean`).
3. **Plateau-point theorems (`\label{sec: 4}`, lines 1846–1859)**: $v \equiv 0$ on $B_\rho(x_0)$
   when $\sup_{B_R(x_0)} v < \Lambda R^\nu$ (`plateau_of_potential_solOn`,
   `plateau_of_combined_solOn`, `plateau_of_lem_solOn`, `plateau_of_lem_pure_solOn`), with a
   witness on `EuclideanSpace ℝ (Fin 2)` (`witness_deadCore_and_plateau_R2`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix NNReal

namespace Papers.arxiv_2511_16116

/-! ### Section 1: Radial Dead-Core Viscosity Supersolutions and Dirichlet Barriers -/

section DeadCoreViscosityBridges

/-- Value exponent `q` associated with a `HamiltonianKind` (`0` for `.gradPower`). -/
def modelValueExp (kind : HamiltonianKind) : ℝ :=
  match kind with
  | .gradPower => 0
  | .negValueGrad q => q
  | .posValueGrad q => q

theorem modelValueExp_def (kind : HamiltonianKind) :
    modelValueExp kind =
      match kind with
      | .gradPower => 0
      | .negValueGrad q => q
      | .posValueGrad q => q := by cases kind <;> rw [modelValueExp]

@[simp] theorem modelValueExp_gradPower : modelValueExp .gradPower = 0 := by rw [modelValueExp]
@[simp] theorem modelValueExp_negValueGrad (q : ℝ) : modelValueExp (.negValueGrad q) = q := by
  rw [modelValueExp]
@[simp] theorem modelValueExp_posValueGrad (q : ℝ) : modelValueExp (.posValueGrad q) = q := by
  rw [modelValueExp]

theorem modelValueExp_nonneg {kind : HamiltonianKind} {c : ℝ} (hc : IsProperModelCoeff kind c) :
    0 ≤ modelValueExp kind := by
  cases kind with
  | gradPower => simp
  | negValueGrad q => simpa using ((isProperModelCoeff_negValueGrad q c).mp hc).1
  | posValueGrad q => simpa using ((isProperModelCoeff_posValueGrad q c).mp hc).1

theorem mul_modelHamiltonian_eq_abs {E : Type*} [NormedAddCommGroup E] {kind : HamiltonianKind}
    {c : ℝ} (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c) (m : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (p : E) :
    c * modelHamiltonian kind m r p = |c| * r ^ modelValueExp kind * ‖p‖ ^ m := by
  cases kind with
  | gradPower => simp [gradPowerHamiltonian_def, abs_of_nonneg (hgrad rfl)]
  | negValueGrad q =>
    have hc' := (isProperModelCoeff_negValueGrad q c).mp hc
    simp [negValueGradHamiltonian_def, max_eq_left hr, abs_of_nonpos hc'.2]; ring
  | posValueGrad q =>
    have hc' := (isProperModelCoeff_posValueGrad q c).mp hc
    simp [posValueGradHamiltonian_def, max_eq_left hr, abs_of_nonneg hc'.2, mul_assoc]

private lemma frontier_ball_subset_sphere_normed {E : Type*} [NormedAddCommGroup E] (x₀ : E)
    (R : ℝ) : frontier (ball x₀ R) ⊆ sphere x₀ R := fun x hx ↦ by
  rw [frontier, isOpen_ball.interior_eq] at hx
  exact mem_sphere_iff_norm.mpr (le_antisymm
    (mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hx.1))
    (not_lt.mp (hx.2 ∘ mem_ball_iff_norm.mpr)))

private lemma fracInftyLowerJet_zero_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (β : ℝ) {X : E →L[ℝ] E} (hX : ∀ v : E, ⟪X v, v⟫_ℝ ≤ 0) :
    fracInftyLowerJet β (0 : E) X ≤ 0 := by
  have h0 : fracInftyLowerJet β (0 : E) (0 : E →L[ℝ] E) = 0 := by
    rcases eq_or_ne β 2 with rfl | hβ <;> simp [*]
  rw [← h0]; exact fracInftyLowerJet_mono β 0 fun v ↦ by simpa [real_inner_comm] using hX v

private lemma fracInftyUpperJet_zero_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (β : ℝ) {X : E →L[ℝ] E} (hX : ∀ v : E, 0 ≤ ⟪X v, v⟫_ℝ) :
    0 ≤ fracInftyUpperJet β (0 : E) X := by
  have h0 : fracInftyUpperJet β (0 : E) (0 : E →L[ℝ] E) = 0 := by
    rcases eq_or_ne β 2 with rfl | hβ <;> simp [*]
  rw [← h0]; exact fracInftyUpperJet_mono β 0 fun v ↦ by simpa [real_inner_comm] using hX v

private lemma continuousOn_zeroExtendLeft {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 L)) (hg0 : g 0 = 0) :
    ContinuousOn (fun t : ℝ ↦ if t ≤ 0 then 0 else g t) (Iic L) := by
  set G : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else g t
  intro t ht; rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · refine ⟨-t, neg_pos.mpr ht_neg, fun y _ hy ↦ ?_⟩
    have hy0 : y ≤ 0 := by rw [Real.dist_eq] at hy; linarith [(abs_lt.mp hy).2]
    simp [G, ht_neg.le, hy0, hε]
  · obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.mp (hg_cont 0 ⟨le_rfl, hL⟩) ε hε
    refine ⟨δ, hδ, fun y hy_le hy_dist ↦ ?_⟩
    by_cases hy0 : y ≤ 0
    · simp [G, hy0, hε]
    · push Not at hy0; simpa [G, not_le.mpr hy0, hg0] using hδg ⟨hy0.le, hy_le⟩ hy_dist
  · obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.mp (hg_cont t ⟨ht_pos.le, ht⟩) ε hε
    refine ⟨min δ t, lt_min hδ ht_pos, fun y hy_le hy_dist ↦ ?_⟩
    have hy_pos : 0 < y := by
      have h1 : |y - t| < t := lt_of_lt_of_le (by simpa [Real.dist_eq] using hy_dist)
        (min_le_right _ _)
      linarith [(abs_lt.mp h1).1]
    simpa [G, not_le.mpr hy_pos, not_le.mpr ht_pos] using
      hδg ⟨hy_pos.le, hy_le⟩ (lt_of_lt_of_le hy_dist (min_le_left _ _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **General Radial Dead-Core Viscosity Supersolution Bridge (`\label{u_solution_2}`)**:
if `g : ℝ → ℝ` is continuous on `[0, R - ρ₀]` with `g 0 = 0`, bounded near `0` by `C * s ^ ν`
for some `ν > 1`, `C²` with positive derivative on `(0, R - ρ₀)`, and satisfies the radial
fractional $\infty$-Laplacian ODE supersolution inequality against `F`, then the zero-extended
radial profile `V x := if ‖x - x₀‖ ≤ ρ₀ then 0 else g (‖x - x₀‖ - ρ₀)` is continuous on
`closedBall x₀ R` and is an interior viscosity supersolution of $\Delta_\infty^\beta V \le F$ on
`ball x₀ R`. -/
theorem isFracInftySupersolOn_radialDeadCore {β ρ₀ R : ℝ} (hρ₀ : 0 < ρ₀) (hρR : ρ₀ < R)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 (R - ρ₀))) (hg0 : g 0 = 0)
    (hg_bound : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ ν : ℝ, 1 < ν ∧
      ∀ s ∈ Icc 0 δ, 0 ≤ g s ∧ g s ≤ C * s ^ ν)
    (hg_smooth : ∀ s ∈ Ioo 0 (R - ρ₀), ContDiffAt ℝ 2 g s ∧ 0 < deriv g s)
    {F : E → ℝ → E → ℝ} {x₀ : E}
    (hF_core : ∀ x ∈ ball x₀ R, ‖x - x₀‖ ≤ ρ₀ → 0 ≤ F x 0 0)
    (hF_ann : ∀ x ∈ ball x₀ R, ρ₀ < ‖x - x₀‖ →
      (deriv g (‖x - x₀‖ - ρ₀)) ^ (2 - β) * iteratedDeriv 2 g (‖x - x₀‖ - ρ₀) ≤
        F x (g (‖x - x₀‖ - ρ₀)) ((deriv g (‖x - x₀‖ - ρ₀) / ‖x - x₀‖) • (x - x₀))) :
    let V : E → ℝ := fun x ↦ if ‖x - x₀‖ ≤ ρ₀ then 0 else g (‖x - x₀‖ - ρ₀)
    ContinuousOn V (closedBall x₀ R) ∧ IsFracInftySupersolOn (ball x₀ R) β F V := by
  intro V
  have hV_eq : V = fun x ↦ (fun t : ℝ ↦ if t ≤ 0 then 0 else g t) (‖x - x₀‖ - ρ₀) := by
    ext x; dsimp [V]; simp
  have hV_cont : ContinuousOn V (closedBall x₀ R) := by
    rw [hV_eq]
    exact (continuousOn_zeroExtendLeft (sub_pos.mpr hρR).le hg_cont hg0).comp
      ((continuous_norm.comp (continuous_id.sub continuous_const)).sub
        continuous_const).continuousOn
      fun x hx ↦ sub_le_sub_right (mem_closedBall_iff_norm.mp hx) ρ₀
  refine ⟨hV_cont, isFracInftySupersolOn_iff.mpr
    ⟨(hV_cont.mono ball_subset_closedBall).lowerSemicontinuousOn, fun x hx φ hφ ht ↦ ?_⟩⟩
  have hx_lt_R : ‖x - x₀‖ < R := mem_ball_iff_norm.mp hx
  rcases lt_trichotomy ‖x - x₀‖ ρ₀ with hlt | heq | hgt
  · have hV_zero : V =ᶠ[𝓝 x] fun _ : E ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hlt)] with y hy
      simp [V, (mem_ball_iff_norm.mp hy).le]
    have ht0 : TauCeti.PDE.TouchesFromBelowOn (ball x₀ R) (fun _ : E ↦ (0 : ℝ)) φ x := by
      have ht' := TauCeti.PDE.touchesFromBelowOn_iff.mp ht.touchesFromBelowOn
      refine TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hx, by simpa [V, hlt.le] using ht'.2.1, ?_⟩
      filter_upwards [ht'.2.2, nhdsWithin_le_nhds hV_zero] with y hy hy0; rwa [hy0] at hy
    obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet
      isOpen_ball contDiffAt_const (TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ ht0)
    have hgrad0 : ∇ φ x = 0 := by simpa [gradient] using hgrad
    have hhess0 : ∀ v : E, ⟪TauCeti.hessianOperator φ x v, v⟫_ℝ ≤ 0 := fun v ↦ by
      have h0 : TauCeti.hessianOperator (fun _ : E ↦ (0 : ℝ)) x = 0 := by
        rw [← TauCeti.fderiv_gradient,
          show ∇ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ (0 : E) by ext z; simp [gradient],
          fderiv_const_apply]
      simpa [h0] using hhess v
    rw [hgrad0, show V x = 0 by simp [V, hlt.le]]
    exact (fracInftyLowerJet_zero_nonpos β hhess0).trans (hF_core x hx hlt.le)
  · obtain ⟨δ, hδ, C, hC, ν, hν, hg_le⟩ := hg_bound
    set R₁ : ℝ := ρ₀ + (1 / C) ^ (1 / ν)
    have hρ₁_eq : R₁ - (1 / C) ^ (1 / ν) = ρ₀ := by dsimp [R₁]; ring
    have ht' := TauCeti.PDE.touchesFromBelowOn_iff.mp ht.touchesFromBelowOn
    have hφ_x : φ x = 0 := by simpa [V, heq.le] using ht'.2.1.symm
    have hφ_le_nhds : ∀ᶠ y in 𝓝 x, φ y ≤ V y := by
      simpa [isOpen_ball.nhdsWithin_eq hx] using ht'.2.2
    have hnorm_lt : ∀ᶠ y in 𝓝 x, ‖y - x₀‖ < ρ₀ + δ :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.eventually
        (Iio_mem_nhds (by dsimp; linarith))
    have hle_bar : ∀ᶠ y in 𝓝 x, φ y ≤ deadCoreBarrier C ν R₁ 1 x₀ y := by
      filter_upwards [hφ_le_nhds, hnorm_lt] with y hy_φ hy_δ
      refine hy_φ.trans ?_
      by_cases hy_le : ‖y - x₀‖ ≤ ρ₀
      · simpa [V, hy_le] using deadCoreBarrier_nonneg hC.le ν R₁ 1 x₀ y
      · push Not at hy_le
        have hbar_eq : deadCoreBarrier C ν R₁ 1 x₀ y = C * (‖y - x₀‖ - ρ₀) ^ ν := by
          rw [deadCoreBarrier_eq_deadCoreProfile, hρ₁_eq, deadCoreProfile_def,
            max_eq_left (sub_pos.mpr hy_le).le]
        rw [hbar_eq]; simpa [V, not_le.mpr hy_le] using
          (hg_le _ ⟨(sub_pos.mpr hy_le).le, by linarith⟩).2
    obtain ⟨hgrad0, hhess0⟩ :=
      gradient_eq_zero_and_inner_hessianOperator_nonpos_of_le_deadCoreBarrier
        hν (by rw [hρ₁_eq]; exact hρ₀) (by rw [hρ₁_eq]; exact heq) hφ hφ_x hle_bar
    rw [hgrad0, show V x = 0 by simp [V, heq.le]]
    exact (fracInftyLowerJet_zero_nonpos β hhess0).trans (hF_core x hx heq.le)
  · set s : ℝ := ‖x - x₀‖ - ρ₀
    obtain ⟨hg_cd, hdg_pos⟩ := hg_smooth s ⟨sub_pos.mpr hgt, sub_lt_sub_right hx_lt_R ρ₀⟩
    have hne : x ≠ x₀ := sub_ne_zero.mp (norm_pos_iff.mp (hρ₀.trans hgt))
    set h : ℝ → ℝ := fun r ↦ g (r - ρ₀)
    have hh_eq : h = fun r ↦ g ((-ρ₀) + r) := funext fun r ↦ by dsimp [h]; ring_nf
    have hh_cd : ContDiffAt ℝ 2 h ‖x - x₀‖ :=
      hg_cd.fun_comp ‖x - x₀‖ (contDiffAt_id.sub contDiffAt_const)
    have hh_d1 : deriv h ‖x - x₀‖ = deriv g s := by
      rw [hh_eq, deriv_comp_const_add]; dsimp [s]; ring_nf
    have hh_d2 : iteratedDeriv 2 h ‖x - x₀‖ = iteratedDeriv 2 g s := by
      rw [hh_eq, congrFun (iteratedDeriv_comp_const_add 2 g (-ρ₀)) ‖x - x₀‖]; dsimp [s]; ring_nf
    obtain ⟨hcd_rad, hgrad_rad, hgn_rad, hlap_rad⟩ := radial_gradient_and_fracInftyLaplacian
      (E := E) hne hh_cd (Or.inr (by rw [hh_d1]; exact hdg_pos.ne'))
    have hV_ev : V =ᶠ[𝓝 x] fun y : E ↦ h ‖y - x₀‖ := by
      have hopen : IsOpen {y : E | ρ₀ < ‖y - x₀‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds hgt] with y hy; simp [V, h, not_le.mpr hy]
    have heq_g : ∇ V x = ∇ (fun y : E ↦ h ‖y - x₀‖) x := by
      simp only [gradient, Filter.EventuallyEq.fderiv_eq hV_ev]
    have hV_hess : TauCeti.hessianOperator V x =
        TauCeti.hessianOperator (fun y : E ↦ h ‖y - x₀‖) x := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
      exact Filter.EventuallyEq.fderiv_eq ((eventually_eventually_nhds.mpr hV_ev).mono fun y hy ↦ by
        simp only [gradient, Filter.EventuallyEq.fderiv_eq hy])
    have hV_gn : ‖∇ V x‖ = deriv g s := by rw [heq_g, hgn_rad, hh_d1, abs_of_pos hdg_pos]
    have hV_jet : fracInftyJet β (∇ V x) (TauCeti.hessianOperator V x) =
        (deriv g s) ^ (2 - β) * iteratedDeriv 2 g s := by
      rw [fracInftyJet_def, heq_g, hV_hess, ← TauCeti.PDE.infinityLaplacian_def, hlap_rad, hh_d1,
        hh_d2, abs_of_pos hdg_pos]
    obtain ⟨hgrad_φ, hhess_φ⟩ := TauCeti.PDE.eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet
      isOpen_ball (hcd_rad.congr_of_eventuallyEq hV_ev)
      (TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ ht.touchesFromBelowOn)
    rw [hgrad_φ, fracInftyLowerJet_eq_fracInftyJet_of_ne_zero β
      (norm_pos_iff.mp (by rw [hV_gn]; exact hdg_pos))]
    refine (fracInftyJet_mono β (∇ V x) (hhess_φ (∇ V x))).trans ?_
    rw [hV_jet, heq_g, hgrad_rad, hh_d1, show V x = g s by simp [V, not_le.mpr hgt, s]]
    exact hF_ann x hx hgt

private lemma deadCoreBarrier_isDirichletSupersolOn_of_annulus {β Λ ν R d : ℝ}
    (hΛ : 0 < Λ) (hν : 1 < ν) (hd : 0 ≤ d) (hρ : 0 < R - (d / Λ) ^ (1 / ν))
    {F : E → ℝ → E → ℝ} {x₀ : E}
    (hF_core : ∀ x ∈ ball x₀ R, ‖x - x₀‖ ≤ R - (d / Λ) ^ (1 / ν) → 0 ≤ F x 0 0)
    (hF_ann : ∀ x ∈ ball x₀ R, R - (d / Λ) ^ (1 / ν) < ‖x - x₀‖ →
      ‖∇ (deadCoreBarrier Λ ν R d x₀) x‖ ^ (-β) *
          TauCeti.PDE.infinityLaplacian (deadCoreBarrier Λ ν R d x₀) x ≤
        F x (deadCoreBarrier Λ ν R d x₀ x) (∇ (deadCoreBarrier Λ ν R d x₀) x)) :
    IsDirichletSupersolOn (ball x₀ R) β F (fun _ ↦ d) (deadCoreBarrier Λ ν R d x₀) := by
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  set ρ := R - (d / Λ) ^ (1 / ν); set u := deadCoreBarrier Λ ν R d x₀
  have hu_cont : Continuous u := deadCoreBarrier_continuous Λ hν_pos R d x₀
  refine isDirichletSupersolOn_iff.mpr ⟨hu_cont.continuousOn.lowerSemicontinuousOn,
    fun x hx ↦ (deadCoreBarrier_eq_on_sphere hΛ hν_pos.ne' hd
      (frontier_ball_subset_sphere_normed x₀ R hx)).ge, ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hρ_eq : ρ = R := by
      dsimp [ρ]; rw [zero_div, Real.zero_rpow (one_div_ne_zero hν_pos.ne'), sub_zero]
    have hu_zero : EqOn u (fun _ : E ↦ (0 : ℝ)) (ball x₀ R) := fun x hx ↦
      deadCoreBarrier_eq_zero_of_mem_closedBall Λ hν_pos.ne' R 0
        (mem_closedBall_iff_norm.mpr (by rw [← hρ_eq] at hx; exact (mem_ball_iff_norm.mp hx).le))
    refine isFracInftySupersolOn_of_contDiffOn isOpen_ball
      (contDiffOn_const.congr hu_zero) fun x hx ↦ ?_
    have hev : u =ᶠ[𝓝 x] fun _ : E ↦ (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball x₀ R, isOpen_ball.mem_nhds hx, hu_zero⟩
    have hgrad0 : ∇ u x = 0 := by simp [gradient, Filter.EventuallyEq.fderiv_eq hev]
    have hhess0 : TauCeti.hessianOperator u x = 0 := by
      rw [← TauCeti.fderiv_gradient]
      have hg0 : ∇ u =ᶠ[𝓝 x] fun _ : E ↦ (0 : E) :=
        (eventually_eventually_nhds.mpr hev).mono fun y hy ↦ by
          simp [gradient, Filter.EventuallyEq.fderiv_eq hy]
      rw [Filter.EventuallyEq.fderiv_eq hg0, fderiv_const_apply]
    rw [hu_zero hx, hgrad0, hhess0]
    exact (fracInftyLowerJet_zero_nonpos β fun _ ↦ by simp).trans
      (hF_core x hx (by rw [hρ_eq]; exact (mem_ball_iff_norm.mp hx).le))
  · have hρR : ρ < R := by dsimp [ρ]; linarith [Real.rpow_pos_of_pos (div_pos hd_pos hΛ) (1 / ν)]
    set g : ℝ → ℝ := powerProfile Λ ν
    have hu_eq_V : u = fun x ↦ if ‖x - x₀‖ ≤ ρ then 0 else g (‖x - x₀‖ - ρ) := by
      ext x; by_cases hx : ‖x - x₀‖ ≤ ρ
      · simp only [hx, ↓reduceIte]
        exact deadCoreBarrier_eq_zero_of_mem_closedBall Λ hν_pos.ne' R d
          (mem_closedBall_iff_norm.mpr hx)
      · push Not at hx; simp only [not_le.mpr hx, ↓reduceIte, u, g]
        rw [deadCoreBarrier_eq_deadCoreProfile, deadCoreProfile_def, powerProfile_def,
          max_eq_left (sub_pos.mpr hx).le]
    rw [hu_eq_V]
    have hg_cont : ContinuousOn g (Icc 0 (R - ρ)) := by
      change ContinuousOn (fun s : ℝ ↦ Λ * s ^ ν) (Icc 0 (R - ρ))
      exact (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hν_pos.le)).continuousOn
    refine (isFracInftySupersolOn_radialDeadCore (g := g) hρ hρR hg_cont
      (powerProfile_zero Λ hν_pos)
      ⟨1, zero_lt_one, Λ, hΛ, ν, hν, fun s hs ↦ ⟨powerProfile_nonneg hΛ.le hs.1, le_rfl⟩⟩
      (fun s hs ↦ ⟨powerProfile_contDiffAt Λ ν hs.1, powerProfile_deriv_pos hΛ hν_pos hs.1⟩)
      hF_core fun x hx hx_gt ↦ ?_).2
    set s := ‖x - x₀‖ - ρ; have hs : 0 < s := sub_pos.mpr hx_gt
    obtain ⟨_, hgrad_u, _, hlap_u⟩ := deadCoreBarrier_annulus_calculus hΛ hν_pos hρ.le hx_gt β
    have hlhs : (deriv g s) ^ (2 - β) * iteratedDeriv 2 g s =
        ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x := by
      rw [mul_comm, powerProfile_lhs_eq hΛ hν_pos hs β, ← hlap_u]
    have hux : g s = u x := by
      dsimp [u, g]; rw [deadCoreBarrier_eq_deadCoreProfile, deadCoreProfile_def, powerProfile_def,
        max_eq_left hs.le]
    have hgx : ((deriv g s / ‖x - x₀‖) • (x - x₀)) = ∇ u x := by
      dsimp [u, g]; rw [hgrad_u, powerProfile_deriv Λ ν hs]
    rw [hlhs, hux, hgx]; exact hF_ann x hx hx_gt

/-- Dirichlet viscosity supersolution property of `deadCoreBarrier` for the pure Hardy–Hénon
potential equation (`\label{u_solution_2}`). -/
theorem deadCoreBarrier_potential_isDirichletSupersolOn {lam γ β α R d : ℝ}
    (hlam : 0 < lam) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hd : 0 ≤ d)
    (hρ : 0 < R - (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α)) (x₀ : E) :
    let Λ := potentialCoeff lam γ β α; let ν := potentialExp β γ α
    let ρ := R - (d / Λ) ^ (1 / ν)
    IsDirichletSupersolOn (ball x₀ R) β
      (fun x r _ ↦ lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier Λ ν R d x₀) := by
  intro Λ ν ρ
  refine deadCoreBarrier_isDirichletSupersolOn_of_annulus
    (potentialCoeff_pos hlam hβγ hαγ) (one_lt_potentialExp hβγ hαγ) hd hρ
    (fun x _ _ ↦ mul_nonneg (mul_nonneg hlam.le (shiftedHardyHenonWeight_nonneg x₀ ρ α x))
      (Real.rpow_nonneg (le_max_right _ _) γ)) fun x _ hx ↦ ?_
  have hpde := deadCoreBarrier_potential_pde_annulus (E := E) hlam hβγ hαγ hρ.le (x₀ := x₀) hx
  dsimp only at hpde
  have hu_nn := deadCoreBarrier_nonneg (potentialCoeff_pos hlam hβγ hαγ).le ν R d x₀ x
  dsimp only [Λ, ν, ρ]
  rw [hpde, shiftedHardyHenonWeight_def, max_eq_left (sub_pos.mpr hx).le, max_eq_left hu_nn]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma shiftedHardyHenonWeight_mono_shift {x₀ x : E} {ρ₁ ρ₂ α : ℝ} (hα : 0 ≤ α)
    (hρ : ρ₁ ≤ ρ₂) : shiftedHardyHenonWeight x₀ ρ₂ α x ≤ shiftedHardyHenonWeight x₀ ρ₁ α x := by
  rw [shiftedHardyHenonWeight_def, shiftedHardyHenonWeight_def]
  exact Real.rpow_le_rpow (le_max_right _ 0)
    (max_le_max_right 0 (sub_le_sub_left hρ ‖x - x₀‖)) hα

/-- Shifted-weight monotonicity variant of `deadCoreBarrier_potential_isDirichletSupersolOn` for
`0 ≤ α` and `ρ_fixed ≤ ρ`. -/
theorem deadCoreBarrier_potential_shifted_isDirichletSupersolOn {lam γ β α R d ρ_fixed : ℝ}
    (hlam : 0 < lam) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hα : 0 ≤ α) (hd : 0 ≤ d)
    (hρ : 0 < R - (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α))
    (hρ_le : ρ_fixed ≤ R - (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α)) (x₀ : E) :
    let Λ := potentialCoeff lam γ β α; let ν := potentialExp β γ α
    IsDirichletSupersolOn (ball x₀ R) β
      (fun x r _ ↦ lam * shiftedHardyHenonWeight x₀ ρ_fixed α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier Λ ν R d x₀) := by
  intro Λ ν
  have hsup := deadCoreBarrier_potential_isDirichletSupersolOn (E := E) (β := β) hlam hβγ hαγ hd
    hρ x₀
  dsimp only at hsup; rw [isDirichletSupersolOn_iff] at hsup ⊢
  refine ⟨hsup.1, hsup.2.1, hsup.2.2.mono_forcing fun x _ _ ↦ ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shiftedHardyHenonWeight_mono_shift (x₀ := x₀) (x := x) hα hρ_le)
      hlam.le)
    (Real.rpow_nonneg (le_max_right _ 0) γ)

/-- Full Dirichlet viscosity **solution** property of `deadCoreBarrier` for the pure Hardy–Hénon
potential equation when `0 < γ < 3 - β` (`\label{u_solution_2}`). -/
theorem deadCoreBarrier_potential_isDirichletSolOn {lam γ β α R d : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hd : 0 ≤ d)
    (hρ : 0 < R - (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α)) (x₀ : E) :
    let Λ := potentialCoeff lam γ β α; let ν := potentialExp β γ α
    let ρ := R - (d / Λ) ^ (1 / ν)
    IsDirichletSolOn (ball x₀ R) β
      (fun x r _ ↦ lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier Λ ν R d x₀) := by
  intro Λ ν ρ
  have hΛ := potentialCoeff_pos hlam hβγ hαγ
  have hν_pos := potentialExp_pos hβγ hαγ
  set u := deadCoreBarrier Λ ν R d x₀
  have hu_cont : Continuous u := deadCoreBarrier_continuous Λ hν_pos R d x₀
  refine isDirichletSolOn_iff.mpr ⟨isDirichletSubsolOn_iff.mpr
    ⟨hu_cont.continuousOn.upperSemicontinuousOn,
      fun x hx ↦ (deadCoreBarrier_eq_on_sphere hΛ hν_pos.ne' hd
        (frontier_ball_subset_sphere_normed x₀ R hx)).le,
      isFracInftySubsolOn_iff.mpr
        ⟨hu_cont.continuousOn.upperSemicontinuousOn, fun x hx φ hφ ht ↦ ?_⟩⟩,
    deadCoreBarrier_potential_isDirichletSupersolOn hlam hβγ hαγ hd hρ x₀⟩
  by_cases hx_core : ‖x - x₀‖ ≤ ρ
  · have hux0 : u x = 0 := deadCoreBarrier_eq_zero_of_mem_closedBall Λ hν_pos.ne' R d
      (mem_closedBall_iff_norm.mpr hx_core)
    have ht' := TauCeti.PDE.touchesFromAboveOn_iff.mp ht.touchesFromAboveOn
    have ht0 : TauCeti.PDE.TouchesFromAboveOn (ball x₀ R) (fun _ : E ↦ (0 : ℝ)) φ x :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, by linarith [ht'.2.1, hux0],
        ht'.2.2.mono fun y hy ↦ (deadCoreBarrier_nonneg hΛ.le ν R d x₀ y).trans hy⟩
    obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet
      isOpen_ball contDiffAt_const (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht0)
    have hgrad0 : ∇ φ x = 0 := by simpa [gradient] using hgrad
    have hhess0 : ∀ v : E, 0 ≤ ⟪TauCeti.hessianOperator φ x v, v⟫_ℝ := fun v ↦ by
      have h0 : TauCeti.hessianOperator (fun _ : E ↦ (0 : ℝ)) x = 0 := by
        rw [← TauCeti.fderiv_gradient,
          show ∇ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ (0 : E) by ext z; simp [gradient],
          fderiv_const_apply]
      simpa [h0] using hhess v
    rw [hux0, hgrad0, max_self, Real.zero_rpow hγ.ne', mul_zero]
    exact fracInftyUpperJet_zero_nonneg β hhess0
  · push Not at hx_core
    obtain ⟨hcd_u, _, hgn_u, _⟩ := deadCoreBarrier_annulus_calculus hΛ hν_pos hρ.le hx_core β
    obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet
      isOpen_ball hcd_u
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht.touchesFromAboveOn)
    have hgn_pos : 0 < ‖∇ u x‖ := by
      dsimp [u]; rw [hgn_u]
      exact mul_pos (mul_pos hΛ hν_pos) (Real.rpow_pos_of_pos (sub_pos.mpr hx_core) _)
    have hpde := deadCoreBarrier_potential_pde_annulus (E := E) hlam hβγ hαγ hρ.le
      (x₀ := x₀) hx_core
    dsimp only at hpde
    have hu_nn := deadCoreBarrier_nonneg hΛ.le ν R d x₀ x
    rw [hgrad, fracInftyUpperJet_eq_fracInftyJet_of_ne_zero β (norm_pos_iff.mp hgn_pos)]
    refine le_trans ?_ (fracInftyJet_mono β (∇ u x) (hhess (∇ u x)))
    rw [fracInftyJet_def, ← TauCeti.PDE.infinityLaplacian_def]
    dsimp only [u, Λ, ν, ρ]
    rw [hpde, shiftedHardyHenonWeight_def, max_eq_left (sub_pos.mpr hx_core).le, max_eq_left hu_nn]

/-- Dirichlet viscosity supersolution property of `deadCoreBarrier` for the combined model-gradient
and Hardy–Hénon equation (`\label{u_solution_2}`). -/
theorem deadCoreBarrier_combined_isDirichletSupersolOn {kind : HamiltonianKind}
    {c lam β m γ α R d : ℝ} (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hc_ne : c ≠ 0) (hlam : 0 < lam) (hmqβ : m + modelValueExp kind + β < 3)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hd : 0 ≤ d)
    (hρ : 0 < R - (d / combinedCoeff |c| lam β m (modelValueExp kind) γ α) ^
      (1 / combinedExp β m (modelValueExp kind) γ α)) (x₀ : E) :
    let q := modelValueExp kind
    let Λ := combinedCoeff |c| lam β m q γ α; let ν := combinedExp β m q γ α
    let ρ := R - (d / Λ) ^ (1 / ν)
    IsDirichletSupersolOn (ball x₀ R) β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier Λ ν R d x₀) := by
  intro q Λ ν ρ
  have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
  have hq : 0 ≤ q := modelValueExp_nonneg hc
  have hΛ := combinedCoeff_pos hc_pos hlam hq hmqβ hβγ hαγ
  refine deadCoreBarrier_isDirichletSupersolOn_of_annulus hΛ
    (one_lt_combinedExp hq hmqβ hβγ hαγ) hd hρ
    (fun x _ _ ↦ add_nonneg (nonneg_mul_modelHamiltonian hc hgrad m 0 0)
      (mul_nonneg (mul_nonneg hlam.le (shiftedHardyHenonWeight_nonneg x₀ ρ α x))
        (Real.rpow_nonneg (le_max_right _ _) γ))) fun x _ hx ↦ ?_
  have hpde := deadCoreBarrier_combined_pde_annulus (E := E) hc_pos hlam hq hmqβ hβγ hαγ hρ.le
    (x₀ := x₀) hx
  dsimp only at hpde
  have hu_nn := deadCoreBarrier_nonneg hΛ.le ν R d x₀ x
  dsimp only [Λ, ν, ρ] at hu_nn ⊢
  rw [mul_modelHamiltonian_eq_abs hc hgrad m hu_nn, shiftedHardyHenonWeight_def,
    max_eq_left (sub_pos.mpr hx).le, max_eq_left hu_nn]
  exact hpde

/-- Shifted-weight monotonicity variant of `deadCoreBarrier_combined_isDirichletSupersolOn` for
`0 ≤ α` and `ρ_fixed ≤ ρ`. -/
theorem deadCoreBarrier_combined_shifted_isDirichletSupersolOn {kind : HamiltonianKind}
    {c lam β m γ α R d ρ_fixed : ℝ} (hc : IsProperModelCoeff kind c)
    (hgrad : kind = .gradPower → 0 ≤ c) (hc_ne : c ≠ 0) (hlam : 0 < lam)
    (hmqβ : m + modelValueExp kind + β < 3) (hβγ : β + γ < 3) (hαγ : -1 < α + γ)
    (hα : 0 ≤ α) (hd : 0 ≤ d)
    (hρ : 0 < R - (d / combinedCoeff |c| lam β m (modelValueExp kind) γ α) ^
      (1 / combinedExp β m (modelValueExp kind) γ α))
    (hρ_le : ρ_fixed ≤ R - (d / combinedCoeff |c| lam β m (modelValueExp kind) γ α) ^
      (1 / combinedExp β m (modelValueExp kind) γ α)) (x₀ : E) :
    let q := modelValueExp kind
    let Λ := combinedCoeff |c| lam β m q γ α; let ν := combinedExp β m q γ α
    IsDirichletSupersolOn (ball x₀ R) β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedHardyHenonWeight x₀ ρ_fixed α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier Λ ν R d x₀) := by
  intro q Λ ν
  have hsup := deadCoreBarrier_combined_isDirichletSupersolOn (E := E) (β := β) hc hgrad hc_ne
    hlam hmqβ hβγ hαγ hd hρ x₀
  dsimp only at hsup; rw [isDirichletSupersolOn_iff] at hsup ⊢
  refine ⟨hsup.1, hsup.2.1, hsup.2.2.mono_forcing fun x _ _ ↦ ?_⟩
  have hw := shiftedHardyHenonWeight_mono_shift (x₀ := x₀) (x := x) hα hρ_le
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hlam.le)
    (Real.rpow_nonneg (le_max_right (deadCoreBarrier Λ ν R d x₀ x) 0) γ)
  linarith

/-- Dirichlet viscosity supersolution property of `deadCoreBarrier` for the LEM equation at an
implicit thickness `T` solving `lemBoundaryMap |c| lam β m q γ α T = d` with `0 < T < R`. -/
theorem deadCoreBarrier_lem_isDirichletSupersolOn {kind : HamiltonianKind}
    {c lam β m γ α R d T : ℝ} (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hc_ne : c ≠ 0) (hlam : 0 < lam) (hmqβ : m + modelValueExp kind + β < 3)
    (hβγ : β + γ < 3) (hγ : -1 < γ) (hα : 0 ≤ α) (hT : 0 < T) (hTR : T < R)
    (hTeq : lemBoundaryMap |c| lam β m (modelValueExp kind) γ α T = d) (x₀ : E) :
    let q := modelValueExp kind
    let Λ := lemChi β m q γ α T * lemCoeff |c| lam β m q γ; let ν := lemExp β m q γ
    IsDirichletSupersolOn (ball x₀ R) β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedLemWeight x₀ (R - T) α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier Λ ν R d x₀) := by
  intro q Λ ν
  have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
  have hq : 0 ≤ q := modelValueExp_nonneg hc
  have hΛ : 0 < Λ := mul_pos (lemChi_pos β m q γ α T) (lemCoeff_pos hc_pos hlam hq hmqβ hβγ hγ)
  have hν1 : 1 < ν := one_lt_lemExp hq hmqβ hβγ hγ
  have hν_pos : 0 < ν := zero_lt_one.trans hν1
  have hd : 0 ≤ d := by
    rw [← hTeq, lemBoundaryMap_def]; exact mul_nonneg hΛ.le (Real.rpow_nonneg hT.le _)
  have hrad_eq : (d / Λ) ^ (1 / ν) = T := by
    rw [← hTeq, lemBoundaryMap_def,
      show lemChi β m q γ α T * lemCoeff |c| lam β m q γ = Λ from rfl,
      mul_div_cancel_left₀ _ hΛ.ne', one_div, Real.rpow_rpow_inv hT.le hν_pos.ne']
  have hρ : 0 < R - (d / Λ) ^ (1 / ν) := by rw [hrad_eq]; linarith
  refine deadCoreBarrier_isDirichletSupersolOn_of_annulus hΛ hν1 hd hρ
    (fun x _ _ ↦ add_nonneg (nonneg_mul_modelHamiltonian hc hgrad m 0 0)
      (mul_nonneg (mul_nonneg hlam.le (shiftedLemWeight_pos x₀ (R - T) α x).le)
        (Real.rpow_nonneg (le_max_right _ _) γ))) fun x hx_ball hx_gt ↦ ?_
  rw [hrad_eq] at hx_gt
  have hpde := deadCoreBarrier_lem_pde_annulus (E := E) hc_pos hlam hq hmqβ hβγ hγ hα hT hTR.le
    hTeq hx_gt (mem_ball_iff_norm.mp hx_ball).le
  dsimp only at hpde
  have hu_nn := deadCoreBarrier_nonneg hΛ.le ν R d x₀ x
  dsimp only [Λ, ν] at hu_nn ⊢
  rw [mul_modelHamiltonian_eq_abs hc hgrad m hu_nn, shiftedLemWeight_def, max_eq_left hu_nn]
  exact hpde

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma one_add_R_sq_neg_rpow_le_shiftedLemWeight {x₀ x : E} {ρ R α : ℝ} (hρ0 : 0 ≤ ρ)
    (hρR : ρ ≤ R) (hα : 0 ≤ α) (hx : x ∈ ball x₀ R) :
    (1 + R ^ 2) ^ (-α) ≤ shiftedLemWeight x₀ ρ α x := by
  have hx_lt : ‖x - x₀‖ < R := mem_ball_iff_norm.mp hx
  have habs : |‖x - x₀‖ - ρ| ≤ R :=
    abs_le.mpr ⟨by linarith [norm_nonneg (x - x₀)], by linarith⟩
  rw [shiftedLemWeight_def, ← sq_abs (‖x - x₀‖ - ρ)]
  exact one_add_sq_neg_rpow_le hα (abs_nonneg _) habs

/-- Global radius-`R` LEM Dirichlet viscosity supersolution (`\label{u_solution_2}`): for any
`0 ≤ ρ ≤ R`, `0 ≤ α`, `0 ≤ d`, and `0 < R - (d / Λ_R) ^ (1 / ν)` with
`Λ_R = lemChi β m q γ α R * lemCoeff |c| lam β m q γ` and `ν = lemExp β m q γ`, the barrier
`deadCoreBarrier Λ_R ν R d x₀` is a Dirichlet supersolution against `shiftedLemWeight x₀ ρ α` on
`ball x₀ R` (including `d = 0`). -/
theorem deadCoreBarrier_lem_global_isDirichletSupersolOn {kind : HamiltonianKind}
    {c lam β m γ α R ρ d : ℝ} (hc : IsProperModelCoeff kind c)
    (hgrad : kind = .gradPower → 0 ≤ c) (hc_ne : c ≠ 0) (hlam : 0 < lam)
    (hmqβ : m + modelValueExp kind + β < 3) (hβγ : β + γ < 3) (hγ : -1 < γ) (hα : 0 ≤ α)
    (hρ0 : 0 ≤ ρ) (hρR : ρ ≤ R) (hd : 0 ≤ d)
    (hρ_bar : 0 < R - (d / (lemChi β m (modelValueExp kind) γ α R *
      lemCoeff |c| lam β m (modelValueExp kind) γ)) ^
      (1 / lemExp β m (modelValueExp kind) γ)) (x₀ : E) :
    let q := modelValueExp kind
    let Λ_R := lemChi β m q γ α R * lemCoeff |c| lam β m q γ; let ν := lemExp β m q γ
    IsDirichletSupersolOn (ball x₀ R) β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier Λ_R ν R d x₀) := by
  intro q Λ_R ν
  have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
  have hq : 0 ≤ q := modelValueExp_nonneg hc
  have hΛ : 0 < Λ_R := mul_pos (lemChi_pos β m q γ α R) (lemCoeff_pos hc_pos hlam hq hmqβ hβγ hγ)
  have hν1 : 1 < ν := one_lt_lemExp hq hmqβ hβγ hγ
  have hν_pos : 0 < ν := zero_lt_one.trans hν1
  refine deadCoreBarrier_isDirichletSupersolOn_of_annulus hΛ hν1 hd hρ_bar
    (fun x _ _ ↦ add_nonneg (nonneg_mul_modelHamiltonian hc hgrad m 0 0)
      (mul_nonneg (mul_nonneg hlam.le (shiftedLemWeight_pos x₀ ρ α x).le)
        (Real.rpow_nonneg (le_max_right _ _) γ))) fun x hx_ball hx_gt ↦ ?_
  set s := ‖x - x₀‖ - (R - (d / Λ_R) ^ (1 / ν)); have hs : 0 < s := sub_pos.mpr hx_gt
  obtain ⟨_, _, hgn_u, hlap_u⟩ := deadCoreBarrier_annulus_calculus hΛ hν_pos hρ_bar.le hx_gt β
  have hu_eq : deadCoreBarrier Λ_R ν R d x₀ x = powerProfile Λ_R ν s := by
    dsimp [s]; rw [deadCoreBarrier_eq_deadCoreProfile, deadCoreProfile_def, powerProfile_def,
      max_eq_left hs.le]
  have hgn_eq : ‖∇ (deadCoreBarrier Λ_R ν R d x₀) x‖ = deriv (powerProfile Λ_R ν) s := by
    dsimp [s]; rw [hgn_u, powerProfile_deriv Λ_R ν hs]
  have hlap_eq : ‖∇ (deadCoreBarrier Λ_R ν R d x₀) x‖ ^ (-β) *
      TauCeti.PDE.infinityLaplacian (deadCoreBarrier Λ_R ν R d x₀) x =
      iteratedDeriv 2 (powerProfile Λ_R ν) s * (deriv (powerProfile Λ_R ν) s) ^ (2 - β) := by
    dsimp [s]; rw [hlap_u, powerProfile_lhs_eq hΛ hν_pos hs β]
  have hu_nn : 0 ≤ deadCoreBarrier Λ_R ν R d x₀ x := deadCoreBarrier_nonneg hΛ.le ν R d x₀ x
  rw [hlap_eq, mul_modelHamiltonian_eq_abs hc hgrad m hu_nn, max_eq_left hu_nn, hu_eq, hgn_eq]
  dsimp only [Λ_R, ν]; rw [lemChi_def, lemCoeff_def, lemExp_def]
  split_ifs with hlt
  · rw [one_mul, min_eq_left hlt.le, gradProfile_ode hc_pos hq hmqβ hs]
    have hpot_nn : 0 ≤ lam * shiftedLemWeight x₀ ρ α x *
        (powerProfile (gradCoeff |c| β m q) (gradExp β m q) s) ^ γ :=
      mul_nonneg (mul_nonneg hlam.le (shiftedLemWeight_pos x₀ ρ α x).le)
        (Real.rpow_nonneg (powerProfile_nonneg (gradCoeff_pos hc_pos hq hmqβ).le hs.le) γ)
    linarith
  · rw [min_eq_right (not_lt.mp hlt), ← lemCoeff2_def,
      lemCoeff2_eq_potentialCoeff hlam.le hβγ hγ (by linarith), lemExp2_eq_potentialExp]
    have hlam' : 0 < lam * (1 + R ^ 2) ^ (-α) :=
      mul_pos hlam (Real.rpow_pos_of_pos (by positivity) (-α))
    rw [potentialProfile_ode (α := 0) hlam' hβγ (by linarith) hs]
    simp only [Real.rpow_zero, mul_one]
    set h₂ := powerProfile (potentialCoeff (lam * (1 + R ^ 2) ^ (-α)) γ β 0) (potentialExp β γ 0)
    have hτ := potentialCoeff_pos (α := 0) hlam' hβγ (by linarith)
    have hp := potentialExp_pos hβγ (show -1 < (0 : ℝ) + γ by linarith)
    have hgrad_nn : 0 ≤ |c| * (h₂ s) ^ q * (deriv h₂ s) ^ m :=
      mul_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (powerProfile_nonneg hτ.le hs.le) q))
        (Real.rpow_nonneg (powerProfile_deriv_pos hτ hp hs).le m)
    have hw_le : lam * (1 + R ^ 2) ^ (-α) * (h₂ s) ^ γ ≤
        lam * shiftedLemWeight x₀ ρ α x * (h₂ s) ^ γ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_add_R_sq_neg_rpow_le_shiftedLemWeight hρ0 hρR hα hx_ball)
          hlam.le)
        (Real.rpow_nonneg (powerProfile_nonneg hτ.le hs.le) γ)
    linarith

/-- Pure-potential (`c = 0`) global radius-`R` LEM Dirichlet viscosity supersolution. -/
theorem deadCoreBarrier_lem_pure_global_isDirichletSupersolOn {lam β γ α R ρ d : ℝ}
    (hlam : 0 < lam) (hβγ : β + γ < 3) (hγ : -1 < γ) (hα : 0 ≤ α)
    (hρ0 : 0 ≤ ρ) (hρR : ρ ≤ R) (hd : 0 ≤ d)
    (hρ_bar : 0 < R - (d / lemCoeff2 lam R γ β α) ^ (1 / lemExp2 β γ)) (x₀ : E) :
    IsDirichletSupersolOn (ball x₀ R) β
      (fun x r _ ↦ lam * shiftedLemWeight x₀ ρ α x * (max r 0) ^ γ)
      (fun _ ↦ d) (deadCoreBarrier (lemCoeff2 lam R γ β α) (lemExp2 β γ) R d x₀) := by
  have hlam' : 0 < lam * (1 + R ^ 2) ^ (-α) :=
    mul_pos hlam (Real.rpow_pos_of_pos (by positivity) (-α))
  have hβ4 : 0 < 4 - β := by linarith
  have hαγ0 : -1 < (0 : ℝ) + γ := by linarith
  have hc_eq : lemCoeff2 lam R γ β α = potentialCoeff (lam * (1 + R ^ 2) ^ (-α)) γ β 0 :=
    lemCoeff2_eq_potentialCoeff hlam.le hβγ hγ hβ4
  have he_eq : lemExp2 β γ = potentialExp β γ 0 := lemExp2_eq_potentialExp β γ
  rw [hc_eq, he_eq] at hρ_bar ⊢
  have hsup := deadCoreBarrier_potential_isDirichletSupersolOn (E := E) (β := β) (α := 0)
    hlam' hβγ hαγ0 hd hρ_bar x₀
  dsimp only at hsup; rw [isDirichletSupersolOn_iff] at hsup ⊢
  refine ⟨hsup.1, hsup.2.1, hsup.2.2.mono_forcing fun x hx _ ↦ ?_⟩
  rw [shiftedHardyHenonWeight_def, Real.rpow_zero, mul_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_add_R_sq_neg_rpow_le_shiftedLemWeight hρ0 hρR hα hx) hlam.le)
    (Real.rpow_nonneg (le_max_right _ 0) γ)

end DeadCoreViscosityBridges

/-! ### Section 2: Radial Symmetry via $\mathcal{O}(n)$-Invariance (`\label{gene_main_rad}`) -/

section RadialSymmetry

/-- Transitivity of `E ≃ₗᵢ[ℝ] E` on norm spheres via Householder reflection across `(v - w)ᗮ`. -/
theorem exists_linearIsometryEquiv_map_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v w : E} (h : ‖v‖ = ‖w‖) :
    ∃ O : E ≃ₗᵢ[ℝ] E, O v = w :=
  ⟨Submodule.reflection (ℝ ∙ (v - w))ᗮ, Submodule.reflection_sub h⟩

/-- Transitivity of `Matrix.orthogonalGroup (Fin n) ℝ` on Euclidean spheres. -/
theorem exists_orthogonalGroup_map_eq_of_norm_eq {n : ℕ}
    {v w : EuclideanSpace ℝ (Fin n)} (h : ‖v‖ = ‖w‖) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ,
      Matrix.UnitaryGroup.toLinearIsometryEquiv O v = w := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_map_eq_of_norm_eq h
  obtain ⟨O, rfl⟩ :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin n) (𝕜 := ℝ) L
  exact ⟨O, hL⟩

private def centeredRotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ : E) (O : E ≃ₗᵢ[ℝ] E) : E ≃ᵃⁱ[ℝ] E :=
  AffineIsometryEquiv.mk' (fun x ↦ x₀ + O (x - x₀)) O x₀ fun x ↦ by
    simp [vsub_eq_sub, vadd_eq_add, add_comm]

private lemma centeredRotation_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ : E) (O : E ≃ₗᵢ[ℝ] E) (x : E) :
    centeredRotation x₀ O x = x₀ + O (x - x₀) := rfl

@[simp] private lemma centeredRotation_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ : E) (O : E ≃ₗᵢ[ℝ] E) :
    (centeredRotation x₀ O).linearIsometryEquiv = O := rfl

@[simp] private lemma norm_centeredRotation_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ : E) (O : E ≃ₗᵢ[ℝ] E) (x : E) :
    ‖centeredRotation x₀ O x - x₀‖ = ‖x - x₀‖ := by
  rw [centeredRotation_apply, add_sub_cancel_left, O.norm_map]

private lemma image_ball_centeredRotation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ : E) (O : E ≃ₗᵢ[ℝ] E) (R : ℝ) :
    centeredRotation x₀ O '' ball x₀ R = ball x₀ R := by
  ext y; simp only [mem_image, mem_ball, dist_eq_norm]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, norm_centeredRotation_sub],
    fun hy ↦ ⟨x₀ + O.symm (y - x₀), by rwa [add_sub_cancel_left, O.symm.norm_map], ?_⟩⟩
  rw [centeredRotation_apply, add_sub_cancel_left, O.apply_symm_apply, add_sub_cancel]

/-- **Radial Symmetry of Unique Dirichlet Viscosity Solutions (`\label{gene_main_rad}`)**:
if `F` is invariant under linear isometries centered at `x₀`, `u` solves the constant-trace
Dirichlet problem on `ball x₀ R`, and `u` is unique (preserving nonnegativity when `0 ≤ u`), then
`u` is radially symmetric around `x₀` on `ball x₀ R`. -/
theorem radial_of_unique_dirichletSolOn_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x₀ : E} {R β d : ℝ} {F : E → ℝ → E → ℝ}
    {u : E → ℝ}
    (hF_inv : ∀ O : E ≃ₗᵢ[ℝ] E, ∀ z r p, F (x₀ + O z) r (O p) = F (x₀ + z) r p)
    (hu : IsDirichletSolOn (ball x₀ R) β F (fun _ ↦ d) u)
    (huniq : ∀ w : E → ℝ, IsDirichletSolOn (ball x₀ R) β F (fun _ ↦ d) w →
      ((∀ z ∈ ball x₀ R, 0 ≤ u z) → ∀ z ∈ ball x₀ R, 0 ≤ w z) →
      ∀ z ∈ ball x₀ R, w z = u z) :
    ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y := by
  intro x hx y hy hnorm
  obtain ⟨O, hO⟩ := exists_linearIsometryEquiv_map_eq_of_norm_eq hnorm
  set A := centeredRotation x₀ O
  have hAx : A x = y := by rw [centeredRotation_apply, hO, add_sub_cancel]
  have himg : A '' ball x₀ R = ball x₀ R := image_ball_centeredRotation x₀ O R
  have hu' : IsDirichletSolOn (A '' ball x₀ R) β F (fun _ ↦ d) u := by rwa [himg]
  have hcomp := hu'.comp_affineIsometryEquiv A
  have hF_eq : (fun z r p ↦ F (A z) r (A.linearIsometryEquiv p)) = F := by
    ext z r p; simpa [A, centeredRotation_apply, add_sub_cancel] using hF_inv O (z - x₀) r p
  rw [hF_eq, show (fun _ : E ↦ d) ∘ A = fun _ ↦ d from rfl] at hcomp
  have hw_eq := huniq (u ∘ A) hcomp
    (fun hu0 z hz ↦ hu0 (A z) (himg ▸ mem_image_of_mem A hz)) x hx
  simpa [Function.comp_apply, hAx] using hw_eq.symm

/-- Nonnegative-class specialization of `radial_of_unique_dirichletSolOn_ball`. -/
theorem radial_of_unique_nonneg_dirichletSolOn_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x₀ : E} {R β d : ℝ} {F : E → ℝ → E → ℝ}
    {u : E → ℝ}
    (hF_inv : ∀ O : E ≃ₗᵢ[ℝ] E, ∀ z r p, F (x₀ + O z) r (O p) = F (x₀ + z) r p)
    (hu : IsDirichletSolOn (ball x₀ R) β F (fun _ ↦ d) u)
    (hu_nonneg : ∀ z ∈ ball x₀ R, 0 ≤ u z)
    (huniq : ∀ w : E → ℝ, IsDirichletSolOn (ball x₀ R) β F (fun _ ↦ d) w →
      (∀ z ∈ ball x₀ R, 0 ≤ w z) → ∀ z ∈ ball x₀ R, w z = u z) :
    ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y :=
  radial_of_unique_dirichletSolOn_ball hF_inv hu fun w hw hnn ↦ huniq w hw (hnn hu_nonneg)

/-- `EuclideanSpace ℝ (Fin n)` specialization of `radial_of_unique_dirichletSolOn_ball` under
`Matrix.orthogonalGroup (Fin n) ℝ` invariance (`\label{gene_main_rad}`). -/
theorem radial_of_unique_dirichletSolOn_ball_euclidean {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R β d : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_inv : ∀ O : Matrix.orthogonalGroup (Fin n) ℝ, ∀ z r p,
      F (x₀ + Matrix.UnitaryGroup.toLinearIsometryEquiv O z) r
        (Matrix.UnitaryGroup.toLinearIsometryEquiv O p) = F (x₀ + z) r p)
    (hu : IsDirichletSolOn (ball x₀ R) β F (fun _ ↦ d) u)
    (huniq : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      IsDirichletSolOn (ball x₀ R) β F (fun _ ↦ d) w →
      ((∀ z ∈ ball x₀ R, 0 ≤ u z) → ∀ z ∈ ball x₀ R, 0 ≤ w z) →
      ∀ z ∈ ball x₀ R, w z = u z) :
    ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y :=
  radial_of_unique_dirichletSolOn_ball
    (fun L z r p ↦ by
      obtain ⟨O, rfl⟩ :=
        Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin n) (𝕜 := ℝ) L
      exact hF_inv O z r p)
    hu huniq

end RadialSymmetry

/-! ### Section 3: Viscosity-Solution Plateau-Point Theorems (`\label{sec: 4}`) -/

section PlateauTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma rpow_div_lt_of_lt_mul_rpow {a Λ R ν : ℝ} (ha : 0 ≤ a) (hΛ : 0 < Λ) (hR : 0 ≤ R)
    (hν : 0 < ν) (hlt : a < Λ * R ^ ν) : (a / Λ) ^ (1 / ν) < R := by
  have h := Real.rpow_lt_rpow (y := R ^ ν) (div_nonneg ha hΛ.le)
    ((div_lt_iff₀ hΛ).mpr (by linarith)) (one_div_pos.mpr hν)
  rw [one_div] at h ⊢; rwa [Real.rpow_rpow_inv hR hν.ne'] at h

private lemma continuousOn_of_nonneg_subsol_zero {Ω : Set E} (hΩ : IsOpen Ω) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sub : IsFracInftySubsolOn Ω β (fun _ _ _ ↦ 0) v) :
    ContinuousOn v Ω := by
  intro z hz
  obtain ⟨R₀, hR₀, hB₀⟩ := Metric.isOpen_iff.mp hΩ z hz
  set r₁ : ℝ := R₀ / 2; have hr₁ : 0 < r₁ := half_pos hR₀
  have hKB : closedBall z r₁ ⊆ Ω := (closedBall_subset_ball (half_lt_self hR₀)).trans hB₀
  have hB : ball z r₁ ⊆ Ω := ball_subset_closedBall.trans hKB
  obtain ⟨z_top, _, hz_top⟩ := ((isFracInftySubsolOn_iff.mp hv_sub).1.mono hKB).exists_isMaxOn
    ⟨z, mem_closedBall_self hr₁.le⟩ (isCompact_closedBall z r₁)
  set M₀ : ℝ := max (v z_top) 0 + 1; have hM₀ : 0 < M₀ := by positivity
  have hv_ball : IsFracInftySubsolOn (ball z r₁) β
      (fun _ _ (p : E) ↦ -((0 : ℝ) * ‖p‖ ^ (0 : ℝ) + (0 : ℝ) * 0)) v := by
    simpa using hv_sub.mono isOpen_ball hB
  obtain ⟨L, hLip⟩ := lipschitzOnWith_closedBall_of_fracInftySubsolOn hβ0 hβ2 le_rfl le_rfl
    le_rfl (by linarith) le_rfl hM₀ (f := fun _ _ ↦ 0)
    (fun y hy ↦ abs_le.mpr ⟨by linarith [hv_nonneg y (hB hy)],
      by have hvy : v y ≤ v z_top := hz_top (ball_subset_closedBall hy)
         linarith [le_max_left (v z_top) 0]⟩)
    (fun _ _ ↦ le_rfl) hv_ball (half_lt_self hr₁) Subset.rfl
  exact (hLip.continuousOn.continuousAt
    (closedBall_mem_nhds z (half_pos hr₁))).continuousWithinAt

private lemma sSup_sphere_bounds [Nontrivial E] {x₀ : E} {R : ℝ} (hR : 0 < R) {v : E → ℝ}
    (hv_cont : ContinuousOn v (closedBall x₀ R)) (hv_nonneg : ∀ x ∈ closedBall x₀ R, 0 ≤ v x) :
    (sphere x₀ R).Nonempty ∧ BddAbove (v '' sphere x₀ R) ∧
      0 ≤ sSup (v '' sphere x₀ R) ∧ sSup (v '' sphere x₀ R) ≤ sSup (v '' ball x₀ R) := by
  obtain ⟨e, he⟩ := sphere_zero_one_nonempty (E := E)
  have hy_sp : x₀ + R • e ∈ sphere x₀ R := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp he, mul_one]
  have hsphere_ne : (sphere x₀ R).Nonempty := ⟨x₀ + R • e, hy_sp⟩
  have hsphere_bdd : BddAbove (v '' sphere x₀ R) :=
    (isCompact_sphere x₀ R).bddAbove_image (hv_cont.mono sphere_subset_closedBall)
  have hball_bdd : BddAbove (v '' ball x₀ R) :=
    ((isCompact_closedBall x₀ R).bddAbove_image hv_cont).mono (image_mono ball_subset_closedBall)
  refine ⟨hsphere_ne, hsphere_bdd, (hv_nonneg _ (sphere_subset_closedBall hy_sp)).trans
    (le_csSup hsphere_bdd ⟨_, hy_sp, rfl⟩), csSup_le (hsphere_ne.image v) ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy_norm := mem_sphere_iff_norm.mp hy
  have hmem : ∀ᶠ t : ℝ in 𝓝[<] 1, x₀ + t • (y - x₀) ∈ ball x₀ R := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hy_norm]
    nlinarith [ht.2]
  have htend0 : Tendsto (fun t : ℝ ↦ x₀ + t • (y - x₀)) (𝓝[<] 1) (𝓝 y) := by
    have hc_l : Continuous (fun t : ℝ ↦ x₀ + t • (y - x₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [one_smul, add_sub_cancel] using
      (hc_l.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (fun t : ℝ ↦ x₀ + t • (y - x₀)) (𝓝[<] 1) (𝓝[closedBall x₀ R] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend0, hmem.mono fun _ ht ↦ ball_subset_closedBall ht⟩
  exact le_of_tendsto ((hv_cont y (sphere_subset_closedBall hy)).tendsto.comp htend)
    (hmem.mono fun t ht ↦ le_csSup hball_bdd ⟨x₀ + t • (y - x₀), ht, rfl⟩)

private lemma forcing_nonpos_of_isMaxOn_open [Nontrivial E] {U : Set E} {β : ℝ}
    (hβ2 : β ≤ 2) {F : E → ℝ → E → ℝ} {w : E → ℝ} (hw_sub : IsFracInftySubsolOn U β F w)
    {y₁ : E} (hy₁ : y₁ ∈ U) {A : ℝ} (hmax : ∀ x ∈ U, w x ≤ A) (hy₁_eq : w y₁ = A) :
    F y₁ A 0 ≤ 0 := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set η : ℝ := δ / 2; have hη : 0 < η := half_pos hδ
  set q : E → ℝ := fun z ↦ η * ⟪z, z⟫_ℝ
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have hq_grad : ∀ z : E, ∇ q z = (2 * η) • z := fun z ↦ by
    have hfd : HasFDerivAt q (innerSL ℝ ((2 * η) • z)) z :=
      (((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul η).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by
          simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq,
            smul_eq_mul, real_inner_smul_left, real_inner_comm y z]; ring)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  set φ : E → ℝ := fun x ↦ q (x + (-y₁)) + A
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    (hq_cd.comp (contDiff_id.add contDiff_const)).add contDiff_const
  have hφ_grad : ∀ x : E, ∇ φ x = (2 * η) • (x - y₁) := fun x ↦ by
    have h1 : ∇ φ x = ∇ (fun z ↦ q (z + (-y₁))) x := by simp [φ, gradient, fderiv_add_const]
    rw [h1, gradient_comp_add_right, hq_grad, ← sub_eq_add_neg]
  have hφ_hess : TauCeti.hessianOperator φ y₁ = (2 * η) • ContinuousLinearMap.id ℝ E := by
    rw [← TauCeti.fderiv_gradient, show ∇ φ = fun x ↦ (2 * η) • (x - y₁) from funext hφ_grad]
    exact (((hasFDerivAt_id y₁).sub_const y₁).const_smul (2 * η)).fderiv
  have htouch : TauCeti.PDE.StrictTouchesFromAboveOn U w φ y₁ := by
    refine TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr ⟨hy₁, by simp [φ, q, hy₁_eq], ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hxU hx_ne
    have hpos : 0 < η * ‖x - y₁‖ ^ 2 :=
      mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)))
    have hφx : φ x = A + η * ‖x - y₁‖ ^ 2 := by
      dsimp [φ, q]; rw [← sub_eq_add_neg, real_inner_self_eq_norm_sq]; ring
    rw [hφx]; linarith [hmax x hxU]
  have hjet := (isFracInftySubsolOn_iff.mp hw_sub).2 y₁ hy₁ φ
    (hφ_cd.contDiffAt.of_le (by simp)) htouch
  rw [hy₁_eq, hφ_grad y₁, sub_self, smul_zero, hφ_hess] at hjet
  have hjet_le : fracInftyUpperJet β (0 : E) ((2 * η) • ContinuousLinearMap.id ℝ E) ≤ 2 * η := by
    rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt
    · simp
    · rw [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ_lt.ne, fracInftyJet_zero_left]
      exact (mul_pos two_pos hη).le
  dsimp [η] at hjet_le; linarith

private lemma plateau_of_shifted_deadCoreBarrier [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {kind : HamiltonianKind} {β c m lam γ α Λ ν R : ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hlam : 0 < lam) (hγ : 0 < γ) (hΛ : 0 < Λ) (hν : 0 < ν) (hR : 0 < R)
    {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sub : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedHardyHenonWeight x₀
          (R - (sSup (v '' sphere x₀ R) / Λ) ^ (1 / ν)) α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) < Λ * R ^ ν)
    (hsup_shifted : ∀ d' : ℝ, 0 < d' → d' < sSup (v '' sphere x₀ R) →
      0 < R - (d' / Λ) ^ (1 / ν) →
      R - (sSup (v '' sphere x₀ R) / Λ) ^ (1 / ν) ≤ R - (d' / Λ) ^ (1 / ν) →
      IsDirichletSupersolOn (ball x₀ R) β
        (fun x r p ↦ c * modelHamiltonian kind m r p +
          lam * shiftedHardyHenonWeight x₀
            (R - (sSup (v '' sphere x₀ R) / Λ) ^ (1 / ν)) α x * (max r 0) ^ γ)
        (fun _ ↦ d') (deadCoreBarrier Λ ν R d' x₀)) :
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 := by
  intro d ρ
  set F : E → ℝ → E → ℝ := fun x r p ↦ c * modelHamiltonian kind m r p +
    lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ
  have hv_sub0 : IsFracInftySubsolOn Ω β (fun _ _ _ ↦ 0) v :=
    hv_sub.mono_forcing fun x _ p ↦ add_nonneg (nonneg_mul_modelHamiltonian hc hgrad m (v x) p)
      (mul_nonneg (mul_nonneg hlam.le (shiftedHardyHenonWeight_nonneg x₀ ρ α x))
        (Real.rpow_nonneg (le_max_right _ _) γ))
  have hv_cont : ContinuousOn v (closedBall x₀ R) :=
    (continuousOn_of_nonneg_subsol_zero hΩ hβ0 hβ2 hv_nonneg hv_sub0).mono hball_Ω
  obtain ⟨_, hsphere_bdd, hd0, hd_le_N⟩ :=
    sSup_sphere_bounds hR hv_cont (fun x hx ↦ hv_nonneg x (hball_Ω hx))
  have hd_lt : d < Λ * R ^ ν := hd_le_N.trans_lt hN
  have hρ_pos : 0 < ρ := sub_pos.mpr (rpow_div_lt_of_lt_mul_rpow hd0 hΛ hR.le hν hd_lt)
  have hρ_le_R : ρ ≤ R := sub_le_self R (Real.rpow_nonneg (div_nonneg hd0 hΛ.le) _)
  refine ⟨hρ_pos, hρ_le_R, ?_⟩
  rcases eq_or_lt_of_le hd0 with hd_zero | hd_pos
  · have hv_le0 : ∀ x ∈ closure (ball x₀ R), v x ≤ 0 :=
      le_sup_frontier_of_fracInftySubsolOn_zero isOpen_ball isBounded_ball
        (hv_cont.mono closure_ball_subset_closedBall).upperSemicontinuousOn
        (hv_sub0.mono isOpen_ball (ball_subset_closedBall.trans hball_Ω))
        fun x hx ↦ hd_zero ▸ le_csSup hsphere_bdd
          ⟨x, frontier_ball_subset_sphere_normed x₀ R hx, rfl⟩
    exact fun x hx ↦ le_antisymm (hv_le0 x (subset_closure (ball_subset_ball hρ_le_R hx)))
      (hv_nonneg x (hball_Ω (ball_subset_closedBall (ball_subset_ball hρ_le_R hx))))
  · have hρ_lt_R : ρ < R := by
      dsimp [ρ]; linarith [Real.rpow_pos_of_pos (div_pos hd_pos hΛ) (1 / ν)]
    set v_rad : E → ℝ := fun x ↦ sSup (v '' sphere x₀ ‖x - x₀‖)
    have hrot_sphere : ∀ x : E,
        (fun O : E ≃ₗᵢ[ℝ] E ↦ v (centeredRotation x₀ O x)) '' univ = v '' sphere x₀ ‖x - x₀‖ :=
      fun x ↦ by
        ext r; simp only [mem_image, mem_univ, true_and]
        refine ⟨fun ⟨O, hr⟩ ↦ ⟨centeredRotation x₀ O x, by simp [mem_sphere_iff_norm], hr⟩,
          fun ⟨y, hy, hr⟩ ↦ ?_⟩
        obtain ⟨O, hO⟩ := exists_linearIsometryEquiv_map_eq_of_norm_eq
          (mem_sphere_iff_norm.mp hy).symm
        exact ⟨O, by rw [centeredRotation_apply, hO, add_sub_cancel, hr]⟩
    have hv_le_rad : ∀ x ∈ closedBall x₀ R, v x ≤ v_rad x := fun x hx ↦
      le_csSup ((isCompact_sphere x₀ ‖x - x₀‖).bddAbove_image (hv_cont.mono fun y hy ↦
        mem_closedBall_iff_norm.mpr ((mem_sphere_iff_norm.mp hy).le.trans
          (mem_closedBall_iff_norm.mp hx)))) ⟨x, by simp, rfl⟩
    have hv_rad_cont : ContinuousOn v_rad (closedBall x₀ R) := by
      have huc := Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall x₀ R).uniformContinuousOn_of_continuous hv_cont)
      intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hδv⟩ := huc (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
      have hstep : ∀ a ∈ closedBall x₀ R, ∀ b ∈ closedBall x₀ R, dist a b < δ →
          v_rad a ≤ v_rad b + ε / 2 := fun a ha b hb hab ↦ by
        rw [show v_rad a = sSup ((fun O : E ≃ₗᵢ[ℝ] E ↦ v (centeredRotation x₀ O a)) '' univ)
          from (congrArg sSup (hrot_sphere a)).symm]
        refine csSup_le ⟨v (centeredRotation x₀ (.refl ℝ E) a), .refl ℝ E, trivial, rfl⟩ ?_
        rintro _ ⟨O, _, rfl⟩
        have hOa : centeredRotation x₀ O a ∈ closedBall x₀ R := by
          rw [mem_closedBall_iff_norm, norm_centeredRotation_sub]
          exact mem_closedBall_iff_norm.mp ha
        have hOb : centeredRotation x₀ O b ∈ closedBall x₀ R := by
          rw [mem_closedBall_iff_norm, norm_centeredRotation_sub]
          exact mem_closedBall_iff_norm.mp hb
        have hdist : dist (centeredRotation x₀ O a) (centeredRotation x₀ O b) < δ := by
          rwa [(centeredRotation x₀ O).isometry.dist_eq]
        have hv_diff := abs_lt.mp (by simpa [Real.dist_eq] using hδv _ hOa _ hOb hdist)
        have hvb : v (centeredRotation x₀ O b) ≤ v_rad b := by
          simpa [v_rad] using hv_le_rad _ hOb
        dsimp only; linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hstep x hx y hy (by rwa [dist_comm])],
        by linarith [hstep y hy x hx hxy]⟩
    have hv_rad_sub : IsFracInftySubsolOn (ball x₀ R) β F v_rad := by
      refine isFracInftySubsolOn_iff.mpr
        ⟨(hv_rad_cont.mono ball_subset_closedBall).upperSemicontinuousOn,
          fun x₁ hx₁ φ hφ ht ↦ ?_⟩
      have hcb₁ : sphere x₀ ‖x₁ - x₀‖ ⊆ closedBall x₀ R := fun z hz ↦
        mem_closedBall_iff_norm.mpr ((mem_sphere_iff_norm.mp hz).le.trans
          (mem_ball_iff_norm.mp hx₁).le)
      obtain ⟨y₁, hy₁_sp, hy₁_max⟩ := (isCompact_sphere x₀ ‖x₁ - x₀‖).exists_isMaxOn
        ⟨x₁, by simp⟩ (hv_cont.mono hcb₁)
      have hy₁_eq : v y₁ = v_rad x₁ := le_antisymm
        (le_csSup ((isCompact_sphere x₀ ‖x₁ - x₀‖).bddAbove_image (hv_cont.mono hcb₁))
          ⟨y₁, hy₁_sp, rfl⟩)
        (csSup_le ⟨v x₁, x₁, by simp, rfl⟩ fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ hy₁_max hz)
      obtain ⟨O, hO⟩ := exists_linearIsometryEquiv_map_eq_of_norm_eq
        (mem_sphere_iff_norm.mp hy₁_sp).symm
      set A_O := centeredRotation x₀ O
      have hAO_x₁ : A_O x₁ = y₁ := by rw [centeredRotation_apply, hO, add_sub_cancel]
      have himg : A_O '' ball x₀ R = ball x₀ R := image_ball_centeredRotation x₀ O R
      have hv_ball : IsFracInftySubsolOn (A_O '' ball x₀ R) β F v := by
        rw [himg]; exact hv_sub.mono isOpen_ball (ball_subset_closedBall.trans hball_Ω)
      have hvO_sub : IsFracInftySubsolOn (ball x₀ R) β F (v ∘ A_O) := by
        have hcomp := hv_ball.comp_affineIsometryEquiv A_O
        have hF_eq : (fun x r p ↦ F (A_O x) r (A_O.linearIsometryEquiv p)) = F := by
          ext x r p; dsimp [F]
          have hm_eq : modelHamiltonian kind m r (A_O.linearIsometryEquiv p) =
              modelHamiltonian kind m r p := by
            cases kind <;> simp [A_O, gradPowerHamiltonian_def, negValueGradHamiltonian_def,
              posValueGradHamiltonian_def]
          rw [hm_eq, shiftedHardyHenonWeight_def, shiftedHardyHenonWeight_def]; simp [A_O]
        rwa [hF_eq] at hcomp
      have ht' := TauCeti.PDE.strictTouchesFromAboveOn_iff.mp ht
      have htO : TauCeti.PDE.StrictTouchesFromAboveOn (ball x₀ R) (v ∘ A_O) φ x₁ := by
        refine TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
          ⟨hx₁, by simp [Function.comp_apply, hAO_x₁, hy₁_eq, ht'.2.1], ?_⟩
        filter_upwards [ht'.2.2, self_mem_nhdsWithin] with z hz hz_ball hne
        have hAz_cb : A_O z ∈ closedBall x₀ R := by
          rw [mem_closedBall_iff_norm]; dsimp only [A_O]
          rw [norm_centeredRotation_sub]; exact (mem_ball_iff_norm.mp hz_ball).le
        exact (hv_le_rad (A_O z) hAz_cb).trans_lt (by simpa [v_rad, A_O] using hz hne)
      simpa [Function.comp_apply, hAO_x₁, hy₁_eq] using
        (isFracInftySubsolOn_iff.mp hvO_sub).2 x₁ hx₁ φ hφ htO
    have hv_rad_sub0 : IsFracInftySubsolOn (ball x₀ R) β (fun _ _ _ ↦ 0) v_rad :=
      hv_rad_sub.mono_forcing fun x _ p ↦ add_nonneg
        (nonneg_mul_modelHamiltonian hc hgrad m (v_rad x) p)
        (mul_nonneg (mul_nonneg hlam.le (shiftedHardyHenonWeight_nonneg x₀ ρ α x))
          (Real.rpow_nonneg (le_max_right _ _) γ))
    obtain ⟨e₁, he₁_sp⟩ := sphere_zero_one_nonempty (E := E)
    have he₁ : ‖e₁‖ = 1 := mem_sphere_zero_iff_norm.mp he₁_sp
    have hv_rad_sphere_const : ∀ r : ℝ, 0 ≤ r → ∀ z ∈ sphere x₀ r,
        v_rad z = v_rad (x₀ + r • e₁) := fun r hr z hz ↦ by
      dsimp [v_rad]; rw [mem_sphere_iff_norm.mp hz, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr, he₁, mul_one]
    have hv_rad_le_of_le : ∀ {r : ℝ}, 0 < r → r ≤ R → ∀ x ∈ closedBall x₀ r,
        v_rad x ≤ v_rad (x₀ + r • e₁) := fun {r} hr hrR x hx ↦ by
      rw [← closure_ball x₀ hr.ne'] at hx
      exact le_sup_frontier_of_fracInftySubsolOn_zero isOpen_ball isBounded_ball
        (hv_rad_cont.mono (closure_ball_subset_closedBall.trans
          (closedBall_subset_closedBall hrR))).upperSemicontinuousOn
        (hv_rad_sub0.mono isOpen_ball (ball_subset_ball hrR))
        (fun z hz ↦ (hv_rad_sphere_const r hr.le z
          (frontier_ball_subset_sphere_normed x₀ r hz)).le) x hx
    set A : ℝ := v_rad (x₀ + ρ • e₁)
    have hA_nn : 0 ≤ A := by
      have hxρ : x₀ + ρ • e₁ ∈ closedBall x₀ R := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le,
          he₁, mul_one]; exact hρ_lt_R.le
      exact (hv_nonneg _ (hball_Ω hxρ)).trans (hv_le_rad _ hxρ)
    suffices hA_zero : A = 0 by
      intro x hx
      have hx_cb : x ∈ closedBall x₀ R :=
        ball_subset_closedBall (ball_subset_ball hρ_lt_R.le hx)
      exact le_antisymm (((hv_le_rad x hx_cb).trans
        (hv_rad_le_of_le hρ_pos hρ_lt_R.le x (ball_subset_closedBall hx))).trans_eq hA_zero)
        (hv_nonneg x (hball_Ω hx_cb))
    by_contra hA_ne
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA_ne)
    set δ_d : ℝ := min (A / 2) (d / 2)
    have hδ_pos : 0 < δ_d := lt_min (half_pos hA_pos) (half_pos hd_pos)
    set d' : ℝ := d - δ_d
    have hd'_pos : 0 < d' := by dsimp [d']; linarith [min_le_right (A / 2) (d / 2)]
    have hd'_lt : d' < d := sub_lt_self d hδ_pos
    set ρ' : ℝ := R - (d' / Λ) ^ (1 / ν)
    have hρ_lt_ρ' : ρ < ρ' := by
      dsimp [ρ, ρ']; linarith [Real.rpow_lt_rpow (div_nonneg hd'_pos.le hΛ.le)
        (div_lt_div_of_pos_right hd'_lt hΛ) (one_div_pos.mpr hν)]
    have hsup' := hsup_shifted d' hd'_pos hd'_lt (hρ_pos.trans hρ_lt_ρ') hρ_lt_ρ'.le
    set U_ann : Set E := ball x₀ R \ closedBall x₀ ρ
    have hU_open : IsOpen U_ann := isOpen_ball.sdiff isClosed_closedBall
    have hU_cl_sub : closure U_ann ⊆ closedBall x₀ R \ ball x₀ ρ :=
      closure_minimal (fun z hz ↦ ⟨ball_subset_closedBall hz.1,
        fun hb ↦ hz.2 (ball_subset_closedBall hb)⟩) (isClosed_closedBall.sdiff isOpen_ball)
    set w : E → ℝ := fun x ↦ v_rad x - A
    have hw_cont : ContinuousOn w (closure U_ann) :=
      (hv_rad_cont.mono (hU_cl_sub.trans sdiff_subset)).sub continuousOn_const
    have hw_sub : IsFracInftySubsolOn U_ann β
        (fun x r p ↦ c * modelHamiltonian kind m r p +
          (lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ) + 0) w := by
      refine isFracInftySubsolOn_iff.mpr
        ⟨(hw_cont.mono subset_closure).upperSemicontinuousOn, fun z hz φ hφ ht ↦ ?_⟩
      have ht' := TauCeti.PDE.strictTouchesFromAboveOn_iff.mp ht
      have ht_rad : TauCeti.PDE.StrictTouchesFromAboveOn (ball x₀ R) v_rad
          (fun y ↦ φ y + A) z := by
        rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
        refine ⟨hz.1, by dsimp [w] at ht'; linarith [ht'.2.1], ?_⟩
        rw [hU_open.nhdsWithin_eq hz] at ht'
        filter_upwards [nhdsWithin_le_nhds ht'.2.2] with y hy hy_ne
        have hlt_y := hy hy_ne; dsimp [w] at hlt_y; linarith
      have hjet := (isFracInftySubsolOn_iff.mp hv_rad_sub).2 z hz.1 (fun y ↦ φ y + A)
        (hφ.add contDiffAt_const) ht_rad
      have hg_add : ∇ (fun y ↦ φ y + A) z = ∇ φ z := by simp [gradient, fderiv_add_const]
      have hh_add : TauCeti.hessianOperator (fun y ↦ φ y + A) z =
          TauCeti.hessianOperator φ z := by
        rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
          show ∇ (fun y ↦ φ y + A) = ∇ φ by ext y; simp [gradient, fderiv_add_const]]
      rw [hg_add, hh_add] at hjet
      have hw_le_v : w z ≤ v_rad z := by dsimp [w]; linarith
      have hm_le := monotone_mul_modelHamiltonian hc m (∇ φ z) hw_le_v
      have hp_le := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_right _ 0) (max_le_max_right 0 hw_le_v) hγ.le)
        (mul_nonneg hlam.le (shiftedHardyHenonWeight_nonneg x₀ ρ α z))
      dsimp [F] at hjet; linarith
    set u' : E → ℝ := deadCoreBarrier Λ ν R d' x₀
    have hu'_sup : IsFracInftySupersolOn U_ann β
        (fun x r p ↦ c * modelHamiltonian kind m r p +
          (lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ) + 0) u' := by
      simpa only [add_zero] using (isDirichletSupersolOn_iff.mp hsup').2.2.mono hU_open sdiff_subset
    have hF₀_cont : ContinuousOn
        (Function.uncurry fun x r ↦ lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ)
        (U_ann ×ˢ univ) := by
      have hw_eq : EqOn (fun q : E × ℝ ↦ shiftedHardyHenonWeight x₀ ρ α q.1)
          (fun q : E × ℝ ↦ (‖q.1 - x₀‖ - ρ) ^ α) (U_ann ×ˢ univ) := fun q hq ↦ by
        have hgt : ρ < ‖q.1 - x₀‖ := not_le.mp (hq.1.2 ∘ mem_closedBall_iff_norm.mpr)
        dsimp only; rw [shiftedHardyHenonWeight_def, max_eq_left (sub_pos.mpr hgt).le]
      have hw_c : ContinuousOn (fun q : E × ℝ ↦ (‖q.1 - x₀‖ - ρ) ^ α) (U_ann ×ˢ univ) :=
        ContinuousOn.rpow_const
          (((continuous_norm.comp (continuous_fst.sub continuous_const)).sub
            continuous_const).continuousOn) fun q hq ↦
          Or.inl (sub_pos.mpr (not_le.mp (hq.1.2 ∘ mem_closedBall_iff_norm.mpr))).ne'
      exact (continuousOn_const.mul (hw_c.congr hw_eq)).mul
        (((continuous_snd.max continuous_const).rpow_const fun _ ↦ Or.inr hγ.le).continuousOn)
    have hF₀_strict : ∀ x ∈ U_ann, StrictMonoOn
        (fun r ↦ lam * shiftedHardyHenonWeight x₀ ρ α x * (max r 0) ^ γ) (Ici 0) :=
      fun x hx r₁ hr₁ r₂ hr₂ hlt ↦ by
        have hgt : ρ < ‖x - x₀‖ := not_le.mp (hx.2 ∘ mem_closedBall_iff_norm.mpr)
        dsimp only; rw [max_eq_left hr₁, max_eq_left hr₂, shiftedHardyHenonWeight_def,
          max_eq_left (sub_pos.mpr hgt).le]
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁ hlt hγ)
          (mul_pos hlam (Real.rpow_pos_of_pos (sub_pos.mpr hgt) α))
    have hbdry : ∀ z ∈ frontier U_ann, w z ≤ u' z := fun z hz ↦ by
      rw [frontier, hU_open.interior_eq] at hz
      have hz_cl := hU_cl_sub hz.1
      have hz_ge : ρ ≤ ‖z - x₀‖ := not_lt.mp (hz_cl.2 ∘ mem_ball_iff_norm.mpr)
      rcases eq_or_lt_of_le hz_ge with h_eq_ρ | h_gt_ρ
      · have hw_z : w z = 0 := by
          dsimp [w, A]
          rw [hv_rad_sphere_const ρ hρ_pos.le z (mem_sphere_iff_norm.mpr h_eq_ρ.symm), sub_self]
        rw [hw_z]; exact deadCoreBarrier_nonneg hΛ.le ν R d' x₀ z
      · have h_eq_R : ‖z - x₀‖ = R := le_antisymm (mem_closedBall_iff_norm.mp hz_cl.1)
          (not_lt.mp fun hlt_R ↦ hz.2 ⟨mem_ball_iff_norm.mpr hlt_R,
            fun hcb ↦ not_le.mpr h_gt_ρ (mem_closedBall_iff_norm.mp hcb)⟩)
        have hv_z : v_rad z = d := by dsimp [v_rad, d]; rw [h_eq_R]
        have hu'_z : u' z = d' := deadCoreBarrier_eq_on_sphere hΛ hν.ne' hd'_pos.le
          (mem_sphere_iff_norm.mpr h_eq_R)
        dsimp [w, d', δ_d] at hu'_z ⊢; rw [hv_z, hu'_z]; linarith [min_le_left (A / 2) (d / 2)]
    have hw_le_u' : ∀ z ∈ closure U_ann, w z ≤ u' z :=
      comparison_of_strictMonoOn_nonneg hU_open (isBounded_ball.subset sdiff_subset) hc hβ0 hβ2
        hm0 hm_lt (h₁ := fun _ ↦ 0) (h₂ := fun _ ↦ 0) hF₀_cont hF₀_strict continuousOn_const
        continuousOn_const (fun _ _ ↦ le_rfl) hw_cont.upperSemicontinuousOn
        (deadCoreBarrier_continuous Λ hν R d' x₀).continuousOn.lowerSemicontinuousOn
        hw_sub hu'_sup (fun z _ ↦ deadCoreBarrier_nonneg hΛ.le ν R d' x₀ z) hbdry
    set ρ₂ : ℝ := (ρ + min ρ' R) / 2
    have hmin_gt : ρ < min ρ' R := lt_min hρ_lt_ρ' hρ_lt_R
    have hρ_lt_ρ₂ : ρ < ρ₂ := by dsimp [ρ₂]; linarith
    have hρ₂_lt_min : ρ₂ < min ρ' R := by dsimp [ρ₂]; linarith
    set U_col : Set E := ball x₀ (min ρ' R) \ closedBall x₀ ρ
    have hU_col_open : IsOpen U_col := isOpen_ball.sdiff isClosed_closedBall
    have hcol_le_A : ∀ x ∈ U_col, v_rad x ≤ A := fun x hx ↦ by
      have hu'_zero : u' x = 0 := deadCoreBarrier_eq_zero_of_mem_closedBall Λ hν.ne' R d'
        (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hx.1))
      have hle := hw_le_u' x (subset_closure ⟨ball_subset_ball (min_le_right _ _) hx.1, hx.2⟩)
      dsimp [w] at hle; linarith
    set y₁ : E := x₀ + ρ₂ • e₁
    have hy₁_norm : ‖y₁ - x₀‖ = ρ₂ := by
      dsimp [y₁]; rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hρ_pos.trans hρ_lt_ρ₂).le, he₁, mul_one]
    have hy₁_col : y₁ ∈ U_col := ⟨mem_ball_iff_norm.mpr (by rw [hy₁_norm]; exact hρ₂_lt_min),
      fun hcb ↦ not_le.mpr hρ_lt_ρ₂ (hy₁_norm ▸ mem_closedBall_iff_norm.mp hcb)⟩
    have hy₁_eq_A : v_rad y₁ = A := le_antisymm (hcol_le_A y₁ hy₁_col) <|
      hv_rad_le_of_le (hρ_pos.trans hρ_lt_ρ₂) (hρ₂_lt_min.trans_le (min_le_right _ _)).le
        (x₀ + ρ • e₁) (mem_closedBall_iff_norm.mpr (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le, he₁, mul_one]
          exact hρ_lt_ρ₂.le))
    have hF_nonpos := forcing_nonpos_of_isMaxOn_open hβ2
      (hv_rad_sub.mono hU_col_open fun x hx ↦ ball_subset_ball (min_le_right _ _) hx.1)
      hy₁_col hcol_le_A hy₁_eq_A
    have hF_pos : 0 < F y₁ A 0 := by
      dsimp [F]
      have hm_nn := nonneg_mul_modelHamiltonian hc hgrad m A (0 : E)
      have hw_pos : 0 < lam * shiftedHardyHenonWeight x₀ ρ α y₁ * (max A 0) ^ γ := by
        rw [shiftedHardyHenonWeight_def, hy₁_norm, max_eq_left (sub_pos.mpr hρ_lt_ρ₂).le,
          max_eq_left hA_pos.le]
        exact mul_pos (mul_pos hlam (Real.rpow_pos_of_pos (sub_pos.mpr hρ_lt_ρ₂) α))
          (Real.rpow_pos_of_pos hA_pos γ)
      linarith
    linarith

/-- **Plateau-Point Theorem for Pure-Potential Subsolutions (`\label{sec: 4}`)**:
nonnegative subsolution `v` on `Ω` with `closedBall x₀ R ⊆ Ω` and `sSup (v '' ball x₀ R) <
potentialCoeff lam γ β α * R ^ potentialExp β γ α` vanishes identically on `ball x₀ ρ`. -/
theorem plateau_of_potential_subsolOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {β lam γ α R : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hlam : 0 < lam) (hγ : 0 < γ)
    (hβγ : β + γ < 3) (hα : 0 ≤ α) (hR : 0 < R) {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω)
    {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sub : IsFracInftySubsolOn Ω β
      (fun x r _ ↦ lam * shiftedHardyHenonWeight x₀
        (R - (sSup (v '' sphere x₀ R) / potentialCoeff lam γ β α) ^
          (1 / potentialExp β γ α)) α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) < potentialCoeff lam γ β α * R ^ potentialExp β γ α) :
    let Λ := potentialCoeff lam γ β α; let ν := potentialExp β γ α
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 := by
  intro Λ ν d ρ; have hαγ : -1 < α + γ := by linarith
  exact plateau_of_shifted_deadCoreBarrier hΩ (isProperModelCoeff_gradPower 0)
    (fun _ ↦ le_rfl) hβ0 hβ2 le_rfl (by linarith) hlam hγ
    (potentialCoeff_pos hlam hβγ hαγ) (potentialExp_pos hβγ hαγ) hR hball_Ω hv_nonneg
    (by simpa only [zero_mul, zero_add] using hv_sub) hN fun d' hd'_pos _ hd'_rad hρ_le_ρ' ↦ by
      simpa only [zero_mul, zero_add] using
        deadCoreBarrier_potential_shifted_isDirichletSupersolOn (E := E) (β := β) hlam hβγ hαγ
          hα hd'_pos.le hd'_rad hρ_le_ρ' x₀

/-- **Plateau-Point Theorem for Pure-Potential Viscosity Solutions (`\label{sec: 4}`)**:
specialization of `plateau_of_potential_subsolOn` to `IsFracInftySolOn`. -/
theorem plateau_of_potential_solOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {β lam γ α R : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hlam : 0 < lam) (hγ : 0 < γ)
    (hβγ : β + γ < 3) (hα : 0 ≤ α) (hR : 0 < R) {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω)
    {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sol : IsFracInftySolOn Ω β
      (fun x r _ ↦ lam * shiftedHardyHenonWeight x₀
        (R - (sSup (v '' sphere x₀ R) / potentialCoeff lam γ β α) ^
          (1 / potentialExp β γ α)) α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) < potentialCoeff lam γ β α * R ^ potentialExp β γ α) :
    let Λ := potentialCoeff lam γ β α; let ν := potentialExp β γ α
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 :=
  plateau_of_potential_subsolOn hΩ hβ0 hβ2 hlam hγ hβγ hα hR hball_Ω hv_nonneg
    (isFracInftySolOn_iff.mp hv_sol).1 hN

/-- **Plateau-Point Theorem for Combined Hardy–Hénon Subsolutions (`\label{sec: 4}`)**:
nonnegative subsolution `v` on `Ω` with `closedBall x₀ R ⊆ Ω` and `sSup (v '' ball x₀ R) <
combinedCoeff |c| lam β m q γ α * R ^ combinedExp β m q γ α` vanishes on `ball x₀ ρ`. -/
theorem plateau_of_combined_subsolOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {kind : HamiltonianKind} {β c m lam γ α R : ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c) (hc_ne : c ≠ 0)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hmqβ : m + modelValueExp kind + β < 3) (hlam : 0 < lam) (hγ : 0 < γ) (hβγ : β + γ < 3)
    (hα : 0 ≤ α) (hR : 0 < R) {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ}
    (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sub : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedHardyHenonWeight x₀
          (R - (sSup (v '' sphere x₀ R) /
            combinedCoeff |c| lam β m (modelValueExp kind) γ α) ^
            (1 / combinedExp β m (modelValueExp kind) γ α)) α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) <
      combinedCoeff |c| lam β m (modelValueExp kind) γ α *
        R ^ combinedExp β m (modelValueExp kind) γ α) :
    let q := modelValueExp kind
    let Λ := combinedCoeff |c| lam β m q γ α; let ν := combinedExp β m q γ α
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 := by
  intro q Λ ν d ρ
  have hαγ : -1 < α + γ := by linarith
  have hq : 0 ≤ q := modelValueExp_nonneg hc
  exact plateau_of_shifted_deadCoreBarrier hΩ hc hgrad hβ0 hβ2 hm0 hm_lt hlam hγ
    (combinedCoeff_pos (abs_pos.mpr hc_ne) hlam hq hmqβ hβγ hαγ)
    (combinedExp_pos hq hmqβ hβγ hαγ) hR hball_Ω hv_nonneg hv_sub hN
    fun d' hd'_pos _ hd'_rad hρ_le_ρ' ↦
      deadCoreBarrier_combined_shifted_isDirichletSupersolOn (E := E) (β := β) hc hgrad hc_ne
        hlam hmqβ hβγ hαγ hα hd'_pos.le hd'_rad hρ_le_ρ' x₀

/-- **Plateau-Point Theorem for Combined Hardy–Hénon Viscosity Solutions (`\label{sec: 4}`)**:
specialization of `plateau_of_combined_subsolOn` to `IsFracInftySolOn`. -/
theorem plateau_of_combined_solOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {kind : HamiltonianKind} {β c m lam γ α R : ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c) (hc_ne : c ≠ 0)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hmqβ : m + modelValueExp kind + β < 3) (hlam : 0 < lam) (hγ : 0 < γ) (hβγ : β + γ < 3)
    (hα : 0 ≤ α) (hR : 0 < R) {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ}
    (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sol : IsFracInftySolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedHardyHenonWeight x₀
          (R - (sSup (v '' sphere x₀ R) /
            combinedCoeff |c| lam β m (modelValueExp kind) γ α) ^
            (1 / combinedExp β m (modelValueExp kind) γ α)) α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) <
      combinedCoeff |c| lam β m (modelValueExp kind) γ α *
        R ^ combinedExp β m (modelValueExp kind) γ α) :
    let q := modelValueExp kind
    let Λ := combinedCoeff |c| lam β m q γ α; let ν := combinedExp β m q γ α
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 :=
  plateau_of_combined_subsolOn hΩ hc hgrad hc_ne hβ0 hβ2 hm0 hm_lt hmqβ hlam hγ hβγ hα hR
    hball_Ω hv_nonneg (isFracInftySolOn_iff.mp hv_sol).1 hN

private lemma plateau_of_lem_global_barrier [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {kind : HamiltonianKind} {β c m lam γ α Λ_R ν R ρ₀ : ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hlam : 0 < lam) (hγ : 0 < γ) (hΛ : 0 < Λ_R) (hν : 0 < ν) (hR : 0 < R)
    {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sub : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) < Λ_R * R ^ ν)
    (hsup_fn : ∀ d : ℝ, 0 ≤ d → 0 < R - (d / Λ_R) ^ (1 / ν) →
      IsDirichletSupersolOn (ball x₀ R) β
        (fun x r p ↦ c * modelHamiltonian kind m r p +
          lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ)
        (fun _ ↦ d) (deadCoreBarrier Λ_R ν R d x₀)) :
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ_R) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 := by
  intro d ρ
  have hv_sub0 : IsFracInftySubsolOn Ω β (fun _ _ _ ↦ 0) v :=
    hv_sub.mono_forcing fun x _ p ↦ add_nonneg (nonneg_mul_modelHamiltonian hc hgrad m (v x) p)
      (mul_nonneg (mul_nonneg hlam.le (shiftedLemWeight_pos x₀ ρ₀ α x).le)
        (Real.rpow_nonneg (le_max_right _ _) γ))
  have hv_cont : ContinuousOn v (closedBall x₀ R) :=
    (continuousOn_of_nonneg_subsol_zero hΩ hβ0 hβ2 hv_nonneg hv_sub0).mono hball_Ω
  obtain ⟨_, hsphere_bdd, hd0, hd_le_N⟩ :=
    sSup_sphere_bounds hR hv_cont (fun x hx ↦ hv_nonneg x (hball_Ω hx))
  have hsup := hsup_fn d hd0
    (sub_pos.mpr (rpow_div_lt_of_lt_mul_rpow hd0 hΛ hR.le hν (hd_le_N.trans_lt hN)))
  have hF₀_cont : Continuous (Function.uncurry
      fun (x : E) (r : ℝ) ↦ lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ) := by
    have hw_c : Continuous (fun q : E × ℝ ↦ shiftedLemWeight x₀ ρ₀ α q.1) := by
      simp only [shiftedLemWeight_def]
      exact (continuous_const.add
        (((continuous_norm.comp (continuous_fst.sub continuous_const)).sub
          continuous_const).pow 2)).rpow_const fun p ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + (‖p.1 - x₀‖ - ρ₀) ^ 2).ne'
    exact (continuous_const.mul hw_c).mul
      ((continuous_snd.max continuous_const).rpow_const fun _ ↦ Or.inr hγ.le)
  have hF₀_strict : ∀ x ∈ ball x₀ R, StrictMonoOn
      (fun r ↦ lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ) (Ici 0) :=
    fun x _ r₁ hr₁ r₂ hr₂ hlt ↦ by
      dsimp only; rw [max_eq_left hr₁, max_eq_left hr₂]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁ hlt hγ)
        (mul_pos hlam (shiftedLemWeight_pos x₀ ρ₀ α x))
  have hv_le_u : ∀ x ∈ closure (ball x₀ R), v x ≤ deadCoreBarrier Λ_R ν R d x₀ x :=
    comparison_of_strictMonoOn_nonneg isOpen_ball isBounded_ball hc hβ0 hβ2 hm0 hm_lt
      (h₁ := fun _ ↦ 0) (h₂ := fun _ ↦ 0) hF₀_cont.continuousOn hF₀_strict continuousOn_const
      continuousOn_const (fun _ _ ↦ le_rfl)
      (hv_cont.mono closure_ball_subset_closedBall).upperSemicontinuousOn
      (deadCoreBarrier_continuous Λ_R hν R d x₀).continuousOn.lowerSemicontinuousOn
      (by simpa only [add_zero] using
        hv_sub.mono isOpen_ball (ball_subset_closedBall.trans hball_Ω))
      (by simpa only [add_zero] using (isDirichletSupersolOn_iff.mp hsup).2.2)
      (fun x _ ↦ deadCoreBarrier_nonneg hΛ.le ν R d x₀ x)
      fun x hx ↦ (le_csSup hsphere_bdd
        ⟨x, frontier_ball_subset_sphere_normed x₀ R hx, rfl⟩).trans
        ((isDirichletSupersolOn_iff.mp hsup).2.1 x hx)
  exact plateau_of_sSup_ball_lt_finiteDimensional hΛ hν hR hv_cont
    (fun x hx ↦ hv_nonneg x (hball_Ω hx)) hN fun x hx ↦ hv_le_u x (subset_closure hx)

/-- **Plateau-Point Theorem for LEM Subsolutions (`\label{sec: 4}`)**:
for any `0 ≤ ρ₀ ≤ R` and nonnegative viscosity subsolution `v` on `Ω` with `closedBall x₀ R ⊆ Ω`,
`sSup (v '' ball x₀ R) < Λ_R * R ^ ν` implies `v ≡ 0` on `ball x₀ ρ`. -/
theorem plateau_of_lem_subsolOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {kind : HamiltonianKind} {β c m lam γ α R ρ₀ : ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c) (hc_ne : c ≠ 0)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hmqβ : m + modelValueExp kind + β < 3) (hlam : 0 < lam) (hγ : 0 < γ) (hβγ : β + γ < 3)
    (hα : 0 ≤ α) (hR : 0 < R) (hρ₀_0 : 0 ≤ ρ₀) (hρ₀_R : ρ₀ ≤ R)
    {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sub : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) <
      (lemChi β m (modelValueExp kind) γ α R * lemCoeff |c| lam β m (modelValueExp kind) γ) *
        R ^ lemExp β m (modelValueExp kind) γ) :
    let q := modelValueExp kind
    let Λ_R := lemChi β m q γ α R * lemCoeff |c| lam β m q γ; let ν := lemExp β m q γ
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ_R) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 := by
  intro q Λ_R ν d ρ; have hq : 0 ≤ q := modelValueExp_nonneg hc; have hγ_gt : -1 < γ := by linarith
  exact plateau_of_lem_global_barrier hΩ hc hgrad hβ0 hβ2 hm0 hm_lt hlam hγ
    (mul_pos (lemChi_pos β m q γ α R) (lemCoeff_pos (abs_pos.mpr hc_ne) hlam hq hmqβ hβγ hγ_gt))
    (zero_lt_one.trans (one_lt_lemExp hq hmqβ hβγ hγ_gt)) hR hball_Ω hv_nonneg hv_sub hN
    fun d' hd'0 hd'_bar ↦ deadCoreBarrier_lem_global_isDirichletSupersolOn (E := E) (β := β) hc
      hgrad hc_ne hlam hmqβ hβγ hγ_gt hα hρ₀_0 hρ₀_R hd'0 hd'_bar x₀

/-- **Plateau-Point Theorem for LEM Viscosity Solutions (`\label{sec: 4}`)**:
specialization of `plateau_of_lem_subsolOn` to `IsFracInftySolOn`. -/
theorem plateau_of_lem_solOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {kind : HamiltonianKind} {β c m lam γ α R ρ₀ : ℝ}
    (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c) (hc_ne : c ≠ 0)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hmqβ : m + modelValueExp kind + β < 3) (hlam : 0 < lam) (hγ : 0 < γ) (hβγ : β + γ < 3)
    (hα : 0 ≤ α) (hR : 0 < R) (hρ₀_0 : 0 ≤ ρ₀) (hρ₀_R : ρ₀ ≤ R)
    {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sol : IsFracInftySolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p +
        lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) <
      (lemChi β m (modelValueExp kind) γ α R * lemCoeff |c| lam β m (modelValueExp kind) γ) *
        R ^ lemExp β m (modelValueExp kind) γ) :
    let q := modelValueExp kind
    let Λ_R := lemChi β m q γ α R * lemCoeff |c| lam β m q γ; let ν := lemExp β m q γ
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ_R) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 :=
  plateau_of_lem_subsolOn hΩ hc hgrad hc_ne hβ0 hβ2 hm0 hm_lt hmqβ hlam hγ hβγ hα hR hρ₀_0 hρ₀_R
    hball_Ω hv_nonneg (isFracInftySolOn_iff.mp hv_sol).1 hN

/-- Pure-potential (`c = 0`) LEM plateau-point theorem for subsolutions (`\label{sec: 4}`). -/
theorem plateau_of_lem_pure_subsolOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {β lam γ α R ρ₀ : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hlam : 0 < lam) (hγ : 0 < γ)
    (hβγ : β + γ < 3) (hα : 0 ≤ α) (hR : 0 < R) (hρ₀_0 : 0 ≤ ρ₀) (hρ₀_R : ρ₀ ≤ R)
    {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sub : IsFracInftySubsolOn Ω β
      (fun x r _ ↦ lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) < lemCoeff2 lam R γ β α * R ^ lemExp2 β γ) :
    let Λ_R := lemCoeff2 lam R γ β α; let ν := lemExp2 β γ
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ_R) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 := by
  intro Λ_R ν d ρ; have hγ_gt : -1 < γ := by linarith
  exact plateau_of_lem_global_barrier hΩ (isProperModelCoeff_gradPower 0) (fun _ ↦ le_rfl) hβ0 hβ2
    le_rfl (by linarith) hlam hγ (lemCoeff2_pos hlam hβγ hγ_gt)
    (zero_lt_one.trans (one_lt_lemExp2 hβγ hγ_gt)) hR hball_Ω hv_nonneg
    (by simpa only [zero_mul, zero_add] using hv_sub) hN fun d' hd'0 hd'_bar ↦ by
      simpa only [zero_mul, zero_add] using deadCoreBarrier_lem_pure_global_isDirichletSupersolOn
        (E := E) (β := β) hlam hβγ hγ_gt hα hρ₀_0 hρ₀_R hd'0 hd'_bar x₀

/-- Pure-potential (`c = 0`) LEM plateau-point theorem for viscosity solutions
(`\label{sec: 4}`). -/
theorem plateau_of_lem_pure_solOn [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    {β lam γ α R ρ₀ : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hlam : 0 < lam) (hγ : 0 < γ)
    (hβγ : β + γ < 3) (hα : 0 ≤ α) (hR : 0 < R) (hρ₀_0 : 0 ≤ ρ₀) (hρ₀_R : ρ₀ ≤ R)
    {x₀ : E} (hball_Ω : closedBall x₀ R ⊆ Ω) {v : E → ℝ} (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x)
    (hv_sol : IsFracInftySolOn Ω β
      (fun x r _ ↦ lam * shiftedLemWeight x₀ ρ₀ α x * (max r 0) ^ γ) v)
    (hN : sSup (v '' ball x₀ R) < lemCoeff2 lam R γ β α * R ^ lemExp2 β γ) :
    let Λ_R := lemCoeff2 lam R γ β α; let ν := lemExp2 β γ
    let d := sSup (v '' sphere x₀ R); let ρ := R - (d / Λ_R) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ ball x₀ ρ, v x = 0 :=
  plateau_of_lem_pure_subsolOn hΩ hβ0 hβ2 hlam hγ hβγ hα hR hρ₀_0 hρ₀_R hball_Ω hv_nonneg
    (isFracInftySolOn_iff.mp hv_sol).1 hN

end PlateauTheorems

/-! ### Section 4: Non-Vacuity Witness on the Euclidean Plane -/

section Witnesses

/-- Non-trivial joint witness on `EuclideanSpace ℝ (Fin 2)` (`β = 1`, `λ = 48`, `γ = 1`, `α = 1`,
`R = 2`, `Ω = ball 0 3`): the non-constant profile $u(x) = \max(\|x\| - 1, 0)^4$ is an exact
Dirichlet viscosity solution on `ball 0 3`, attains height `1` on `sphere 0 2` (so `u ≠ 0` on
`ball 0 3`), satisfies `sSup (u '' ball 0 2) < potentialCoeff 48 1 1 1 * 2 ^ potentialExp 1 1 1`,
and instantiates `plateau_of_potential_solOn` to certify `∀ x ∈ ball 0 1, u x = 0`. -/
theorem witness_deadCore_and_plateau_R2 :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 3
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := deadCoreBarrier 1 4 2 1 0
    potentialExp 1 1 1 = 4 ∧ potentialCoeff 48 1 1 1 = 1 ∧
      IsDirichletSolOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) 1
        (fun x r _ ↦ 48 * shiftedHardyHenonWeight 0 1 1 x * (max r 0) ^ (1 : ℝ))
        (fun _ ↦ 1) u ∧
      IsFracInftySolOn Ω 1
        (fun x r _ ↦ 48 * shiftedHardyHenonWeight 0 1 1 x * (max r 0) ^ (1 : ℝ)) u ∧
      u ((2 : ℝ) • EuclideanSpace.single 0 1) = 1 ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u x = 0) := by
  intro Ω u
  have hexp : potentialExp 1 1 1 = 4 := by norm_num [potentialExp_def]
  have hcoeff : potentialCoeff 48 1 1 1 = 1 := by norm_num [potentialCoeff_def]
  have h1_4 : ((1 : ℝ) / 1) ^ (1 / (4 : ℝ)) = 1 := by norm_num
  have h16_4 : ((16 : ℝ) / 1) ^ (1 / (4 : ℝ)) = 2 := by
    rw [div_one, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    norm_num
  have hu_eq_3 : u = deadCoreBarrier 1 4 3 16 0 := by
    ext x; dsimp [u]; rw [deadCoreBarrier_def, deadCoreBarrier_def, h1_4, h16_4]
    congr 2; congr 1; ring
  have hsol2 := deadCoreBarrier_potential_isDirichletSolOn (E := EuclideanSpace ℝ (Fin 2))
    (lam := 48) (γ := 1) (β := 1) (α := 1) (R := 2) (d := 1) (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) zero_le_one (by rw [hcoeff, hexp, h1_4]; norm_num) 0
  dsimp only at hsol2; rw [hcoeff, hexp, h1_4, show (2 : ℝ) - 1 = 1 by norm_num] at hsol2
  have hsol3 := deadCoreBarrier_potential_isDirichletSolOn (E := EuclideanSpace ℝ (Fin 2))
    (lam := 48) (γ := 1) (β := 1) (α := 1) (R := 3) (d := 16) (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by rw [hcoeff, hexp, h16_4]; norm_num) 0
  dsimp only at hsol3
  rw [hcoeff, hexp, h16_4, show (3 : ℝ) - 2 = 1 by norm_num, ← hu_eq_3] at hsol3
  have hsol_Ω : IsFracInftySolOn Ω 1
      (fun x r _ ↦ 48 * shiftedHardyHenonWeight 0 1 1 x * (max r 0) ^ (1 : ℝ)) u :=
    isFracInftySolOn_iff.mpr
      ⟨(isDirichletSubsolOn_iff.mp (isDirichletSolOn_iff.mp hsol3).1).2.2,
        (isDirichletSupersolOn_iff.mp (isDirichletSolOn_iff.mp hsol3).2).2.2⟩
  set x₂ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
  have hx₂_sp : x₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg two_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  have hu_x₂ : u x₂ = 1 :=
    deadCoreBarrier_eq_on_sphere zero_lt_one (by norm_num) zero_le_one hx₂_sp
  have hsup_sp : sSup (u '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) = 1 :=
    le_antisymm (csSup_le ⟨u x₂, x₂, hx₂_sp, rfl⟩ fun _ ⟨_, hy, hyr⟩ ↦
      hyr ▸ (deadCoreBarrier_eq_on_sphere zero_lt_one (by norm_num) zero_le_one hy).le)
      (le_csSup ⟨1, fun _ ⟨_, hy, hyr⟩ ↦
        hyr ▸ (deadCoreBarrier_eq_on_sphere zero_lt_one (by norm_num) zero_le_one hy).le⟩
        ⟨x₂, hx₂_sp, hu_x₂⟩)
  have hsup_ball : sSup (u '' ball (0 : EuclideanSpace ℝ (Fin 2)) 2) <
      potentialCoeff 48 1 1 1 * (2 : ℝ) ^ potentialExp 1 1 1 := by
    rw [hcoeff, hexp]
    have hle1 : sSup (u '' ball (0 : EuclideanSpace ℝ (Fin 2)) 2) ≤ 1 := by
      refine csSup_le ⟨u 0, 0, mem_ball_self two_pos, rfl⟩ fun _ ⟨y, hy, hyr⟩ ↦ ?_
      rw [← hyr]; dsimp [u]; rw [deadCoreBarrier_def, h1_4, one_mul, sub_zero]
      have hy2 : ‖y‖ < 2 := by simpa [mem_ball_iff_norm] using hy
      exact (Real.rpow_le_rpow (le_max_right _ 0) (max_le (by linarith) zero_le_one)
        (by norm_num)).trans_eq (by norm_num)
    exact hle1.trans_lt (by norm_num)
  have hsol_Ω_plat : IsFracInftySolOn Ω 1
      (fun x r _ ↦ 48 * shiftedHardyHenonWeight 0
        (2 - (sSup (u '' sphere 0 2) / potentialCoeff 48 1 1 1) ^
          (1 / potentialExp 1 1 1)) 1 x * (max r 0) ^ (1 : ℝ)) u := by
    rwa [hsup_sp, hcoeff, hexp, h1_4, show (2 : ℝ) - 1 = 1 by norm_num]
  have hplat := plateau_of_potential_solOn isOpen_ball zero_le_one (by norm_num) (by norm_num)
    zero_lt_one (by norm_num) zero_le_one two_pos (closedBall_subset_ball (by norm_num))
    (fun x _ ↦ deadCoreBarrier_nonneg zero_le_one 4 2 1 0 x) hsol_Ω_plat hsup_ball
  dsimp only at hplat
  rw [hsup_sp, hcoeff, hexp, h1_4, show (2 : ℝ) - 1 = 1 by norm_num] at hplat
  exact ⟨hexp, hcoeff, hsol2, hsol_Ω, hu_x₂, hplat.2.2⟩

end Witnesses

end Papers.arxiv_2511_16116

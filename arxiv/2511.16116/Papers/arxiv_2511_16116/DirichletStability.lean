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

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_16116.PerronStability

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Dirichlet Viscosity Stability and Compactness (`\label{lem_Stab}`)

This module formalizes global equicontinuity, Arzelà–Ascoli compactness, and Dirichlet
viscosity stability from Section 3 (`\label{lem_Stab}`) of Khuu–Huynh–Vo (`arXiv:2511.16116v1`,
lines 1432–1452) under standard Lean axioms:

1. **Radial $1/2$-Hölder Barriers and Punctured-Ball Bounds**: singular-tip radial barriers
   $c_0 \pm \zeta \|x - z_0\|^{1/2}$ compared against any bounded solution sequence via
   `comparison_of_strict_forcing` with constant forcing bounds $\pm K$, yielding both a uniform
   global $L^\infty$ bound and $k$-uniform interior and boundary equicontinuity on
   `closure Ω`.
2. **Dirichlet Stability (`stability_dirichlet`, `stability_dirichlet_c1Domain`)**: any sequence
   of Dirichlet viscosity solutions $u_k$ of $\Delta_\infty^\beta u_k = c\|\nabla u_k\|^m + \xi_k$
   with $|\xi_k| \le K$ and $\xi_k \to \xi$ locally uniformly on $\Omega$ admits a subsequence
   converging uniformly on `closure Ω` (and locally uniformly on $\Omega$) to a Dirichlet
   viscosity solution $u$ of $\Delta_\infty^\beta u = c\|\nabla u\|^m + \xi$ with $u = g$ on
   `frontier Ω`. (Pointwise supersolution stability `stability_supersol_usc` requires
   `UpperSemicontinuousOn ξ Ω`, which holds automatically whenever $\xi$ is continuous.)
3. **Euclidean Plane Witness (`witness_perron_stability_euclideanPlane`)**: explicit radial
   quadratic sequence on `ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` with $\beta = 1$, $c = 1$,
   $m = 1$, $g \equiv 0$, and non-zero limiting forcing $\xi(x) = 2\|x\|$.
4. **Upper-Semicontinuity Counterexample (`stability_dirichlet_fails_of_not_usc`)**: explicit 1D
   Dirichlet solution sequence $u_k(x) = \frac{3}{4} \left(\frac{3}{k+1}\right)^{1/3}
   (1 - |x_0|^{4/3})$ on $\Omega = (-1, 1)$ with $\beta = c = g = 0$, $m = 1$, and
   lower-semicontinuous $\xi_k \to \xi$ showing that the literal statement of `\label{lem_Stab}`
   without `UpperSemicontinuousOn ξ Ω` fails for full Dirichlet viscosity solutions.

## Main declarations

* `stability_dirichlet`, `stability_dirichlet_c1Domain`
* `witness_perron_stability_euclideanPlane`, `stability_dirichlet_fails_of_not_usc`

## Source correspondence

* `\label{lem_Stab}` (`arXiv:2511.16116v1`, lines 1432–1452): `stability_dirichlet`,
  `stability_dirichlet_c1Domain`, `stability_dirichlet_fails_of_not_usc`.

## Formalization notes

In `\label{lem_Stab}` (`.tex:1432–1452`, `arXiv:2511.16116v1`), Lemma 6 assumes only that
$\xi_k \in \mathrm{LSC}(\Omega)$ with $|\xi_j| \le K$ and $\xi_k \to \xi$ locally uniformly in
$\Omega$ for some $\xi \in \mathrm{LSC}(\overline{\Omega})$, omitting upper semicontinuity of
$\xi$ on $\Omega$ (Formalization Note 5). While subsolution stability (`stability_subsol_lsc`)
requires only `LowerSemicontinuousOn ξ Ω`, supersolution and full Dirichlet stability require
`UpperSemicontinuousOn ξ Ω` (`stability_supersol_usc`, `stability_dirichlet`,
`stability_dirichlet_c1Domain`, which hold automatically when $\xi$ is continuous). Without
`UpperSemicontinuousOn ξ Ω`, `stability_dirichlet_fails_of_not_usc` constructs a bounded $C^1$
domain $\Omega = (-1, 1) \subseteq \mathbb{R}$, uniformly bounded LSC forcings
$\xi_k(x) = -1$ at $x_0 = 0$ and $-1/(k+1)$ elsewhere converging uniformly to the LSC (non-USC)
limit $\xi(x) = -1$ at $x_0 = 0$ and $0$ elsewhere, and Dirichlet viscosity solutions
$u_k(x) = \frac{3}{4}(3/(k+1))^{1/3}(1 - |x_0|^{4/3})$ of $\Delta_\infty^0 u_k = \xi_k$ with
$u_k = 0$ on $\partial\Omega$, whose unique limit $u \equiv 0$ fails to be a viscosity
supersolution for $\xi$ at $0$ (tested against $\psi(y) = -\|y\|^2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_16116

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

/-! ### Section 1: Singular-Tip Radial Barriers and Uniform Comparison Bounds -/

section RadialBarriers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma continuous_sqrtBarrier (z₀ : E) : Continuous (boundaryBarrier (1 / 2) 0 z₀) := by
  rw [show boundaryBarrier (1 / 2) 0 z₀ =
        fun x : E ↦ ‖x - z₀‖ ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)
      from funext (boundaryBarrier_def (1 / 2) 0 z₀)]
  exact ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr (by norm_num)).sub
    continuous_const

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma sqrtBarrier_eq_rpow (z₀ x : E) :
    boundaryBarrier (1 / 2) 0 z₀ x = ‖x - z₀‖ ^ (1 / 2 : ℝ) := by
  rw [boundaryBarrier_def, Real.zero_rpow (by norm_num), sub_zero]

private lemma affine_sqrtBarrier_calculus {β c₀ ζ : ℝ} (hζ : 0 < ζ) {z₀ x : E} (hne : x ≠ z₀) :
    let w : E → ℝ := fun y ↦ c₀ + ζ * boundaryBarrier (1 / 2) 0 z₀ y
    ContDiffAt ℝ 2 w x ∧
      ‖∇ w x‖ = ζ * (1 / 2 : ℝ) * ‖x - z₀‖ ^ (-1 / 2 : ℝ) ∧
      fracInftyLowerJet β (∇ w x) (TauCeti.hessianOperator w x) =
        -(1 / 2 : ℝ) ^ (4 - β) * ζ ^ (3 - β) * ‖x - z₀‖ ^ (-(5 - β) / 2) := by
  intro w; set χ : E → ℝ := boundaryBarrier (1 / 2) 0 z₀
  have hw_eq : w = fun y ↦ (ζ • χ) y + c₀ := by ext y; simp [w, χ, add_comm]
  have hgrad_w : ∇ w x = ζ • ∇ χ x := by
    rw [hw_eq, gradient, fderiv_add_const, ← gradient]
    simpa only [starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := χ) (x := x) ζ
  have hr_pos : 0 < ‖x - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgn : ‖∇ w x‖ = ζ * (1 / 2 : ℝ) * ‖x - z₀‖ ^ (-1 / 2 : ℝ) := by
    rw [hgrad_w, norm_smul, Real.norm_of_nonneg hζ.le,
      boundaryBarrier_norm_gradient (by norm_num : (0 : ℝ) ≤ 1 / 2) 0 hne]; ring_nf
  have hgrad_ne : ∇ w x ≠ 0 := norm_pos_iff.mp <| by
    rw [hgn]; exact mul_pos (mul_pos hζ (by norm_num)) (Real.rpow_pos_of_pos hr_pos _)
  refine ⟨contDiffAt_const.add ((boundaryBarrier_contDiffAt (1 / 2) 0 hne).const_smul ζ), hgn, ?_⟩
  rw [fracInftyLowerJet_eq_fracInftyJet_of_ne_zero β hgrad_ne, ← fracInftyLaplacian_def, hw_eq,
    fracInftyLaplacian_add_const, fracInftyLaplacian_const_smul_of_pos β hζ,
    fracInftyLaplacian_def, fracInftyJet_def, ← TauCeti.PDE.infinityLaplacian_def,
    boundaryBarrier_fracInftyLaplacian (by norm_num : (0 : ℝ) < 1 / 2) 0 β hne]
  have hhalf : (1 / 2 : ℝ) ^ (3 - β) * ((1 / 2 : ℝ) - 1) = -((1 / 2 : ℝ) ^ (4 - β)) := by
    have h1 : (1 / 2 : ℝ) ^ (3 - β) * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (4 - β) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 / 2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; congr 1; ring
    linarith
  rw [show (3 - β) * (1 / 2 : ℝ) - 4 + β = -(5 - β) / 2 by ring, hhalf]; ring

private lemma exists_radial_barrier_scale {U : Set E} (hU_open : IsOpen U) {z₀ : E} (hz₀ : z₀ ∉ U)
    {D β m C₁ K : ℝ} (hD : 0 < D) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hdist : ∀ x ∈ U, ‖x - z₀‖ ≤ D) :
    ∃ ζ₀ : ℝ, 1 ≤ ζ₀ ∧ ∀ ζ ≥ ζ₀, ∀ c₀ : ℝ,
      IsFracInftySupersolOn U β (fun _ _ p ↦ -(C₁ * ‖p‖ ^ m + K))
        (fun x ↦ c₀ + ζ * boundaryBarrier (1 / 2) 0 z₀ x) ∧
      IsFracInftySubsolOn U β (fun _ _ p ↦ C₁ * ‖p‖ ^ m + K)
        (fun x ↦ c₀ - ζ * boundaryBarrier (1 / 2) 0 z₀ x) := by
  set e₁ : ℝ := (5 - β) / 2; set δ : ℝ := 3 - β - m
  have he₁_pos : 0 < e₁ := by dsimp [e₁]; linarith
  have hδ_pos : 0 < δ := sub_pos.mpr hm_lt
  have he_diff : 0 ≤ e₁ - m / 2 := by dsimp [e₁]; linarith
  set A : ℝ := C₁ * (1 / 2 : ℝ) ^ m * D ^ (e₁ - m / 2) + K * D ^ e₁
  have hA_nn : 0 ≤ A := by positivity
  set c_half : ℝ := (1 / 2 : ℝ) ^ (4 - β)
  have hc_half : 0 < c_half := Real.rpow_pos_of_pos (by norm_num) _
  set ζ₀ : ℝ := Max.max 1 ((A / c_half) ^ (1 / δ))
  refine ⟨ζ₀, le_max_left _ _, fun ζ hζ c₀ ↦ ?_⟩
  have hζ1 : 1 ≤ ζ := (le_max_left _ _).trans hζ
  have hζ_pos : 0 < ζ := zero_lt_one.trans_le hζ1
  have hζ_δ : A ≤ c_half * ζ ^ δ := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hA_nn hc_half.le) _)
      ((le_max_right _ _).trans hζ) hδ_pos.le
    rw [← Real.rpow_mul (div_nonneg hA_nn hc_half.le), one_div_mul_cancel hδ_pos.ne',
      Real.rpow_one, div_le_iff₀ hc_half] at h2
    simpa [mul_comm] using h2
  have hsup : ∀ d₀ : ℝ, IsFracInftySupersolOn U β (fun _ _ p ↦ -(C₁ * ‖p‖ ^ m + K))
      (fun x ↦ d₀ + ζ * boundaryBarrier (1 / 2) 0 z₀ x) := fun d₀ ↦
    isFracInftySupersolOn_of_contDiffOn hU_open
      (fun x hx ↦ (affine_sqrtBarrier_calculus (β := β) (c₀ := d₀) hζ_pos
        (by rintro rfl; exact hz₀ hx)).1.contDiffWithinAt)
      fun x hx ↦ by
        have hne : x ≠ z₀ := by rintro rfl; exact hz₀ hx
        set r : ℝ := ‖x - z₀‖
        have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        obtain ⟨_, hgn, hlow⟩ := affine_sqrtBarrier_calculus (β := β) (c₀ := d₀) hζ_pos hne
        rw [hlow, hgn, Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _),
          Real.mul_rpow hζ_pos.le (by norm_num), ← Real.rpow_mul hr_pos.le]
        have hr1 : r ^ ((-1 / 2 : ℝ) * m) ≤ D ^ (e₁ - m / 2) * r ^ (-e₁) := by
          rw [show (-1 / 2 : ℝ) * m = (e₁ - m / 2) + (-e₁) by ring, Real.rpow_add hr_pos]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr_pos.le (hdist x hx) he_diff)
            (Real.rpow_nonneg hr_pos.le _)
        have hr2 : 1 ≤ D ^ e₁ * r ^ (-e₁) := by
          rw [show (1 : ℝ) = r ^ e₁ * r ^ (-e₁) by
            rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr_pos.le (hdist x hx) he₁_pos.le)
            (Real.rpow_nonneg hr_pos.le _)
        have ht1 := mul_le_mul_of_nonneg_left hr1
          (show 0 ≤ C₁ * (ζ ^ m * (1 / 2 : ℝ) ^ m) by positivity)
        have ht2 : K ≤ K * D ^ e₁ * (ζ ^ m * r ^ (-e₁)) := by
          calc K = K * 1 * 1 := by ring
            _ ≤ K * (D ^ e₁ * r ^ (-e₁)) * ζ ^ m := mul_le_mul (mul_le_mul_of_nonneg_left hr2 hK)
                (Real.one_le_rpow hζ1 hm0) zero_le_one (by positivity)
            _ = K * D ^ e₁ * (ζ ^ m * r ^ (-e₁)) := by ring
        have hζ3 : ζ ^ (3 - β) = ζ ^ δ * ζ ^ m := by
          rw [← Real.rpow_add hζ_pos]; congr 1; dsimp [δ]; ring
        have hmain := mul_le_mul_of_nonneg_right hζ_δ (show 0 ≤ ζ ^ m * r ^ (-e₁) by positivity)
        rw [show r ^ (-(5 - β) / 2) = r ^ (-e₁) by congr 1; dsimp [e₁]; ring, hζ3]
        dsimp [A, c_half] at hmain
        linarith [show C₁ * (ζ ^ m * (1 / 2 : ℝ) ^ m) * (D ^ (e₁ - m / 2) * r ^ (-e₁)) =
          C₁ * (1 / 2 : ℝ) ^ m * D ^ (e₁ - m / 2) * (ζ ^ m * r ^ (-e₁)) by ring,
          show C₁ * (ζ ^ m * (1 / 2 : ℝ) ^ m * r ^ ((-1 / 2 : ℝ) * m)) =
          C₁ * (ζ ^ m * (1 / 2 : ℝ) ^ m) * r ^ ((-1 / 2 : ℝ) * m) by ring,
          show -(1 / 2 : ℝ) ^ (4 - β) * (ζ ^ δ * ζ ^ m) * r ^ (-e₁) =
          -((1 / 2 : ℝ) ^ (4 - β) * ζ ^ δ * (ζ ^ m * r ^ (-e₁))) by ring]
  refine ⟨hsup c₀, ?_⟩
  rw [isFracInftySubsolOn_iff_neg,
    show -(fun x ↦ c₀ - ζ * boundaryBarrier (1 / 2) 0 z₀ x) =
      fun x ↦ (-c₀) + ζ * boundaryBarrier (1 / 2) 0 z₀ x by ext x; simp; ring]
  simpa only [norm_neg, neg_neg] using hsup (-c₀)

end RadialBarriers

section BarrierComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma barrier_upper_le_of_frontier {Ω U : Set E} (hU_open : IsOpen U)
    (hU_bdd : IsBounded U) (hU_sub : U ⊆ Ω) {β c m K : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hm0 : 0 ≤ m) (hm_lt : m < 3 - β) {ξ_k u_k : E → ℝ}
    (hu_cont : ContinuousOn u_k (closure Ω))
    (hu_sub : IsFracInftySubsolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_k x) u_k)
    (hξ_bdd : ∀ x ∈ Ω, |ξ_k x| ≤ K) {z₀ : E} {ζ c₀ : ℝ}
    (hb_sup : IsFracInftySupersolOn U β (fun _ _ p ↦ -(|c| * ‖p‖ ^ m + (K + 1)))
      (fun x ↦ c₀ + ζ * boundaryBarrier (1 / 2) 0 z₀ x))
    (hbdry : ∀ x ∈ frontier U, u_k x ≤ c₀ + ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ)) :
    ∀ x ∈ closure U, u_k x ≤ c₀ + ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ) := by
  let w : E → ℝ := fun x ↦ c₀ + ζ * boundaryBarrier (1 / 2) 0 z₀ x
  have hw_eq : ∀ x, w x = c₀ + ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ) := fun x ↦ by
    dsimp [w]; rw [sqrtBarrier_eq_rpow]
  have hw_cont : Continuous w :=
    continuous_const.add (continuous_const.mul (continuous_sqrtBarrier z₀))
  have hu_sub_U : IsFracInftySubsolOn U β
      (fun x r p ↦ c * modelHamiltonian .gradPower m r p + 1 * (0 : ℝ) + (-K)) u_k :=
    (hu_sub.mono hU_open hU_sub).mono_forcing fun x hx p ↦ by
      have hξ := (abs_le.mp (hξ_bdd x (hU_sub hx))).1
      rw [modelHamiltonian_gradPower, gradPowerHamiltonian_def, mul_zero, add_zero]
      linarith
  have hw_sup_U : IsFracInftySupersolOn U β
      (fun x r p ↦ c * modelHamiltonian .gradPower m r p + 1 * (0 : ℝ) + (-(K + 1))) w :=
    hb_sup.mono_forcing fun x _ p ↦ by
      have hp_nn : 0 ≤ ‖p‖ ^ m := Real.rpow_nonneg (norm_nonneg p) m
      have hc_mul : -|c| * ‖p‖ ^ m ≤ c * ‖p‖ ^ m :=
        mul_le_mul_of_nonneg_right (neg_abs_le c) hp_nn
      rw [modelHamiltonian_gradPower, gradPowerHamiltonian_def, mul_zero, add_zero]
      linarith
  have hcomp := comparison_of_strict_forcing hU_open hU_bdd
    (isProperModelCoeff_gradPower c) hβ0 hβ2
    hm0 hm_lt zero_lt_one (f := fun _ _ ↦ (0 : ℝ)) continuousOn_const (fun _ _ ↦ monotone_const)
    continuousOn_const continuousOn_const (fun _ _ ↦ by linarith)
    (hu_cont.mono (closure_mono hU_sub)).upperSemicontinuousOn
    hw_cont.continuousOn.lowerSemicontinuousOn hu_sub_U hw_sup_U
    (fun x hx ↦ (hbdry x hx).trans_eq (hw_eq x).symm)
  exact fun x hx ↦ (hcomp x hx).trans_eq (hw_eq x)

private lemma barrier_lower_le_of_frontier {Ω U : Set E} (hU_open : IsOpen U)
    (hU_bdd : IsBounded U) (hU_sub : U ⊆ Ω) {β c m K : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hm0 : 0 ≤ m) (hm_lt : m < 3 - β) {ξ_k u_k : E → ℝ}
    (hu_cont : ContinuousOn u_k (closure Ω))
    (hu_sup : IsFracInftySupersolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_k x) u_k)
    (hξ_bdd : ∀ x ∈ Ω, |ξ_k x| ≤ K) {z₀ : E} {ζ c₀ : ℝ}
    (hb_sub : IsFracInftySubsolOn U β (fun _ _ p ↦ |c| * ‖p‖ ^ m + (K + 1))
      (fun x ↦ c₀ - ζ * boundaryBarrier (1 / 2) 0 z₀ x))
    (hbdry : ∀ x ∈ frontier U, c₀ - ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ) ≤ u_k x) :
    ∀ x ∈ closure U, c₀ - ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ) ≤ u_k x := by
  let w : E → ℝ := fun x ↦ c₀ - ζ * boundaryBarrier (1 / 2) 0 z₀ x
  have hw_eq : ∀ x, w x = c₀ - ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ) := fun x ↦ by
    dsimp [w]; rw [sqrtBarrier_eq_rpow]
  have hw_cont : Continuous w :=
    continuous_const.sub (continuous_const.mul (continuous_sqrtBarrier z₀))
  have hw_sub_U : IsFracInftySubsolOn U β
      (fun x r p ↦ c * modelHamiltonian .gradPower m r p + 1 * (0 : ℝ) + (K + 1)) w :=
    hb_sub.mono_forcing fun x _ p ↦ by
      have hp_nn : 0 ≤ ‖p‖ ^ m := Real.rpow_nonneg (norm_nonneg p) m
      have hc_mul : c * ‖p‖ ^ m ≤ |c| * ‖p‖ ^ m :=
        mul_le_mul_of_nonneg_right (le_abs_self c) hp_nn
      rw [modelHamiltonian_gradPower, gradPowerHamiltonian_def, mul_zero, add_zero]
      linarith
  have hu_sup_U : IsFracInftySupersolOn U β
      (fun x r p ↦ c * modelHamiltonian .gradPower m r p + 1 * (0 : ℝ) + K) u_k :=
    (hu_sup.mono hU_open hU_sub).mono_forcing fun x hx p ↦ by
      have hξ := (abs_le.mp (hξ_bdd x (hU_sub hx))).2
      rw [modelHamiltonian_gradPower, gradPowerHamiltonian_def, mul_zero, add_zero]
      linarith
  have hcomp := comparison_of_strict_forcing hU_open hU_bdd
    (isProperModelCoeff_gradPower c) hβ0 hβ2
    hm0 hm_lt zero_lt_one (f := fun _ _ ↦ (0 : ℝ)) continuousOn_const (fun _ _ ↦ monotone_const)
    continuousOn_const continuousOn_const (fun _ _ ↦ by linarith)
    hw_cont.continuousOn.upperSemicontinuousOn
    (hu_cont.mono (closure_mono hU_sub)).lowerSemicontinuousOn hw_sub_U hu_sup_U
    (fun x hx ↦ (hw_eq x).symm ▸ hbdry x hx)
  exact fun x hx ↦ (hw_eq x) ▸ hcomp x hx

end BarrierComparison

/-! ### Section 2: Dirichlet Stability and Compactness (`\label{lem_Stab}`) -/

section DirichletStability

/-- **Dirichlet Viscosity Stability and Compactness (`\label{lem_Stab}`)**: on a nonempty bounded
open set `Ω ⊆ E` with `0 ≤ β ≤ 2`, `0 ≤ m < 3 - β`, and `0 ≤ K`, let `u_seq k` be Dirichlet
viscosity solutions of $\Delta_\infty^\beta u_k = c\|\nabla u_k\|^m + \xi_k$ in $\Omega$ with
common trace `u_k = g` on `frontier Ω`, where `|ξ_k| ≤ K` on $\Omega$ and `ξ_k → ξ` locally
uniformly on $\Omega$ with `LowerSemicontinuousOn ξ Ω` and `UpperSemicontinuousOn ξ Ω` (note
that pointwise supersolution stability `stability_supersol_usc` requires `ξ` to be upper
semicontinuous on $\Omega$, which holds automatically whenever `ξ` is continuous). Then a
subsequence `u_seq ∘ φ` converges uniformly on `closure Ω` (and locally uniformly on $\Omega$)
to a continuous Dirichlet viscosity solution `u` of
$\Delta_\infty^\beta u = c\|\nabla u\|^m + \xi$ in $\Omega$ with `u = g` on `frontier Ω`. -/
theorem stability_dirichlet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : IsBounded Ω) (hΩ_ne : Ω.Nonempty) {β c m K : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hm0 : 0 ≤ m) (hm_lt : m < 3 - β) (hK : 0 ≤ K) {ξ_seq u_seq : ℕ → E → ℝ} {ξ g : E → ℝ}
    (hξ_bdd : ∀ j : ℕ, ∀ x ∈ Ω, |ξ_seq j x| ≤ K)
    (hξ_conv : TendstoLocallyUniformlyOn ξ_seq ξ atTop Ω)
    (hξ_lsc : LowerSemicontinuousOn ξ Ω) (hξ_usc : UpperSemicontinuousOn ξ Ω)
    (hu_sol : ∀ k : ℕ,
      IsDirichletSolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_seq k x) g (u_seq k)) :
    ∃ u : E → ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = g z) ∧
      TendstoUniformlyOn (u_seq ∘ φ) u atTop (closure Ω) ∧
      TendstoLocallyUniformlyOn (u_seq ∘ φ) u atTop Ω ∧
      IsDirichletSolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ x) g u := by
  classical
  have hu_usc : ∀ k, UpperSemicontinuousOn (u_seq k) (closure Ω) :=
    fun k ↦ (isDirichletSubsolOn_iff.mp (isDirichletSolOn_iff.mp (hu_sol k)).1).1
  have hu_lsc : ∀ k, LowerSemicontinuousOn (u_seq k) (closure Ω) :=
    fun k ↦ (isDirichletSupersolOn_iff.mp (isDirichletSolOn_iff.mp (hu_sol k)).2).1
  have hu_cont : ∀ k, ContinuousOn (u_seq k) (closure Ω) :=
    fun k ↦ continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨hu_lsc k, hu_usc k⟩
  have hu_isub : ∀ k, IsFracInftySubsolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_seq k x) (u_seq k) :=
    fun k ↦ (isDirichletSubsolOn_iff.mp (isDirichletSolOn_iff.mp (hu_sol k)).1).2.2
  have hu_isup : ∀ k,
      IsFracInftySupersolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_seq k x) (u_seq k) :=
    fun k ↦ (isDirichletSupersolOn_iff.mp (isDirichletSolOn_iff.mp (hu_sol k)).2).2.2
  have hu_bdry : ∀ k, ∀ z ∈ frontier Ω, u_seq k z = g z := fun k z hz ↦ le_antisymm
    ((isDirichletSubsolOn_iff.mp (isDirichletSolOn_iff.mp (hu_sol k)).1).2.1 z hz)
    ((isDirichletSupersolOn_iff.mp (isDirichletSolOn_iff.mp (hu_sol k)).2).2.1 z hz)
  have hg_cont : ContinuousOn g (frontier Ω) :=
    ((hu_cont 0).mono frontier_subset_closure).congr fun z hz ↦ (hu_bdry 0 z hz).symm
  have hK_cl : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hK_fr : IsCompact (frontier Ω) :=
    hK_cl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
    have hcl_sub : closure Ω ⊆ Ω := fun x hx ↦ by
      by_contra hxΩ
      have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
      simp [h_empty] at hxfr
    have hΩ_univ : Ω = Set.univ :=
      IsClopen.eq_univ ⟨closure_subset_iff_isClosed.mp hcl_sub, hΩ_open⟩ hΩ_ne
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hΩ_univ ▸ hΩ_bdd)
    have hnorm := hR ((|R| + 1) • e₀) (mem_univ _)
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hnorm
    linarith [le_abs_self R]
  obtain ⟨M_g_raw, hM_g_raw⟩ := hK_fr.exists_bound_of_continuousOn hg_cont
  set M_g : ℝ := Max.max M_g_raw 0
  have hM_g_nn : 0 ≤ M_g := le_max_right _ _
  have hM_g_le : ∀ z ∈ frontier Ω, |g z| ≤ M_g := fun z hz ↦
    (Real.norm_eq_abs _ ▸ hM_g_raw z hz).trans (le_max_left _ _)
  obtain ⟨R_raw, hR_raw⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd.closure
  set R_b : ℝ := Max.max R_raw 0
  have hR_b_nn : 0 ≤ R_b := le_max_right _ _
  have hR_b_le : ∀ x ∈ closure Ω, ‖x‖ ≤ R_b := fun x hx ↦ (hR_raw x hx).trans (le_max_left _ _)
  set D_gl : ℝ := 2 * R_b + 1
  have hD_gl_pos : 0 < D_gl := by positivity
  set z_out : E := (R_b + 1) • e₀
  have hz_out_not_cl : z_out ∉ closure Ω := fun hmem ↦ by
    have h1 := hR_b_le z_out hmem
    have h2 : ‖z_out‖ = R_b + 1 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hz_out_not_Ω : z_out ∉ Ω := fun hmem ↦ hz_out_not_cl (subset_closure hmem)
  have hdist_gl : ∀ x ∈ closure Ω, ‖x - z_out‖ ≤ D_gl := fun x hx ↦ by
    have h2 : ‖z_out‖ = R_b + 1 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [norm_sub_le x z_out, hR_b_le x hx]
  obtain ⟨ζ_gl, hζ_gl_1, hζ_gl_spec⟩ := exists_radial_barrier_scale hΩ_open hz_out_not_Ω hD_gl_pos
    hβ2 hm0 hm_lt (abs_nonneg c) (by linarith : 0 ≤ K + 1)
    (fun x hx ↦ hdist_gl x (subset_closure hx))
  set M₀ : ℝ := M_g + ζ_gl * D_gl ^ (1 / 2 : ℝ)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hu_bdd : ∀ k : ℕ, ∀ x ∈ closure Ω, |u_seq k x| ≤ M₀ := fun k x hx ↦ by
    have hupper := barrier_upper_le_of_frontier hΩ_open hΩ_bdd Subset.rfl hβ0 hβ2 hm0 hm_lt
      (hu_cont k) (hu_isub k) (hξ_bdd k) (hζ_gl_spec ζ_gl le_rfl M_g).1
      (fun z hz ↦ by
        rw [hu_bdry k z hz]
        have h1 := (abs_le.mp (hM_g_le z hz)).2
        have h2 : 0 ≤ ζ_gl * ‖z - z_out‖ ^ (1 / 2 : ℝ) := by positivity
        linarith)
      x hx
    have hlower := barrier_lower_le_of_frontier hΩ_open hΩ_bdd Subset.rfl hβ0 hβ2 hm0 hm_lt
      (hu_cont k) (hu_isup k) (hξ_bdd k) (hζ_gl_spec ζ_gl le_rfl (-M_g)).2
      (fun z hz ↦ by
        rw [hu_bdry k z hz]
        have h1 := (abs_le.mp (hM_g_le z hz)).1
        have h2 : 0 ≤ ζ_gl * ‖z - z_out‖ ^ (1 / 2 : ℝ) := by positivity
        linarith)
      x hx
    have hpow : ‖x - z_out‖ ^ (1 / 2 : ℝ) ≤ D_gl ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (hdist_gl x hx) (by norm_num)
    have hmul : ζ_gl * ‖x - z_out‖ ^ (1 / 2 : ℝ) ≤ ζ_gl * D_gl ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hK_cl
  let F : ℕ → C(closure Ω, ℝ) := fun k ↦
    ⟨(closure Ω).domRestrict (u_seq k), continuousOn_iff_continuous_domRestrict.mp (hu_cont k)⟩
  have hF_eq : Equicontinuous (fun k ↦ ⇑(F k)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    by_cases hx₀_Ω : (x₀ : E) ∈ Ω
    · obtain ⟨r, hr, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open x₀.1 hx₀_Ω
      set r' : ℝ := r / 2
      have hr' : 0 < r' := half_pos hr
      set U : Set E := ball x₀.1 r' \ {x₀.1}
      have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_singleton
      have hU_bdd : IsBounded U := isBounded_ball.subset sdiff_subset
      have hU_sub : U ⊆ Ω :=
        sdiff_subset.trans ((ball_subset_ball (half_le_self hr.le)).trans hball_Ω)
      have hx₀_not_U : x₀.1 ∉ U := fun h ↦ h.2 rfl
      have hdist_U : ∀ x ∈ U, ‖x - x₀.1‖ ≤ r' := fun x hx ↦
        (dist_eq_norm x x₀.1 ▸ (mem_ball.mp hx.1).le)
      have hfr_U : frontier U ⊆ sphere x₀.1 r' ∪ {x₀.1} := fun y hy ↦ by
        have hy_cb : y ∈ closedBall x₀.1 r' :=
          closure_ball_subset_closedBall (closure_mono sdiff_subset hy.1)
        have hy_not_U : y ∉ U := fun h ↦ hy.2 (hU_open.interior_eq.symm ▸ h)
        by_cases hyx : y = x₀.1
        · exact Or.inr hyx
        · refine Or.inl (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy_cb) ?_))
          by_contra hlt; push Not at hlt
          exact hy_not_U ⟨mem_ball.mpr hlt, hyx⟩
      obtain ⟨ζ₀, hζ₀_1, hζ₀_spec⟩ := exists_radial_barrier_scale hU_open hx₀_not_U hr' hβ2 hm0
        hm_lt (abs_nonneg c) (by linarith : 0 ≤ K + 1) hdist_U
      set ζ : ℝ := Max.max ζ₀ ((2 * M₀) / r' ^ (1 / 2 : ℝ))
      have hζ_ge : ζ₀ ≤ ζ := le_max_left _ _
      have hζ_pos : 0 < ζ := (zero_lt_one.trans_le hζ₀_1).trans_le hζ_ge
      have hζ_far : 2 * M₀ ≤ ζ * r' ^ (1 / 2 : ℝ) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hr' _)).mp (le_max_right _ _)
      have hbd_U : ∀ k : ℕ, ∀ x ∈ ball x₀.1 r',
          |u_seq k x - u_seq k x₀.1| ≤ ζ * ‖x - x₀.1‖ ^ (1 / 2 : ℝ) := fun k x hx ↦ by
        by_cases hxx₀ : x = x₀.1
        · simp [hxx₀]
        · have hx_clU : x ∈ closure U := subset_closure ⟨hx, hxx₀⟩
          have hfr_bds : ∀ y ∈ frontier U, |u_seq k y - u_seq k x₀.1| ≤
              ζ * ‖y - x₀.1‖ ^ (1 / 2 : ℝ) := fun y hy ↦ by
            rcases hfr_U hy with hsp | rfl
            · have hy_clΩ : y ∈ closure Ω := closure_mono hU_sub (frontier_subset_closure hy)
              have hdiff : |u_seq k y - u_seq k x₀.1| ≤ 2 * M₀ := by
                have h1 := abs_le.mp (hu_bdd k y hy_clΩ)
                have h2 := abs_le.mp (hu_bdd k x₀.1 x₀.2)
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              have hyn : ‖y - x₀.1‖ = r' := mem_sphere_iff_norm.mp hsp
              exact hdiff.trans (by rwa [hyn])
            · simp
          have hup := barrier_upper_le_of_frontier hU_open hU_bdd hU_sub hβ0 hβ2 hm0 hm_lt
            (hu_cont k) (hu_isub k) (hξ_bdd k) (hζ₀_spec ζ hζ_ge (u_seq k x₀.1)).1
            (fun y hy ↦ by linarith [(abs_le.mp (hfr_bds y hy)).2]) x hx_clU
          have hlo := barrier_lower_le_of_frontier hU_open hU_bdd hU_sub hβ0 hβ2 hm0 hm_lt
            (hu_cont k) (hu_isup k) (hξ_bdd k) (hζ₀_spec ζ hζ_ge (u_seq k x₀.1)).2
            (fun y hy ↦ by linarith [(abs_le.mp (hfr_bds y hy)).1]) x hx_clU
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      set δ_b : ℝ := (ε / (2 * ζ)) ^ (2 : ℝ)
      have hδ_b : 0 < δ_b := Real.rpow_pos_of_pos (div_pos hε (by positivity)) 2
      refine ⟨Min.min r' δ_b, lt_min hr' hδ_b, fun x hdist k ↦ ?_⟩
      have hdx : dist x.1 x₀.1 < Min.min r' δ_b := by simpa [Subtype.dist_eq] using hdist
      have hball_x : x.1 ∈ ball x₀.1 r' := mem_ball.mpr (hdx.trans_le (min_le_left _ _))
      have hnorm_lt : ‖x.1 - x₀.1‖ < δ_b := by
        rw [← dist_eq_norm]; exact hdx.trans_le (min_le_right _ _)
      have hrpow_lt : ‖x.1 - x₀.1‖ ^ (1 / 2 : ℝ) < ε / (2 * ζ) := by
        have h := Real.rpow_lt_rpow (norm_nonneg _) hnorm_lt (by norm_num : (0 : ℝ) < 1 / 2)
        rwa [← Real.rpow_mul (div_pos hε (by positivity)).le,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have hζ_lt : ζ * ‖x.1 - x₀.1‖ ^ (1 / 2 : ℝ) < ε / 2 := by
        have hmul := mul_lt_mul_of_pos_left hrpow_lt hζ_pos
        rwa [show ζ * (ε / (2 * ζ)) = ε / 2 by field_simp [hζ_pos.ne']] at hmul
      change dist (u_seq k x₀.1) (u_seq k x.1) < ε
      rw [dist_comm, Real.dist_eq]
      exact ((hbd_U k x.1 hball_x).trans_lt hζ_lt).trans (half_lt_self hε)
    · have hx₀_fr : x₀.1 ∈ frontier Ω := ⟨x₀.2, by rwa [hΩ_open.interior_eq]⟩
      obtain ⟨δ_g, hδ_g, hg_near⟩ :=
        Metric.continuousWithinAt_iff.mp (hg_cont x₀.1 hx₀_fr) (ε / 2) (half_pos hε)
      obtain ⟨ζ₀, hζ₀_1, hζ₀_spec⟩ := exists_radial_barrier_scale hΩ_open hx₀_Ω hD_gl_pos
        hβ2 hm0 hm_lt (abs_nonneg c) (by linarith : 0 ≤ K + 1) fun x hx ↦ by
          have h1 := hR_b_le x (subset_closure hx)
          have h2 := hR_b_le x₀.1 x₀.2
          linarith [norm_sub_le x x₀.1]
      set ζ : ℝ := Max.max ζ₀ ((2 * M₀) / δ_g ^ (1 / 2 : ℝ))
      have hζ_ge : ζ₀ ≤ ζ := le_max_left _ _
      have hζ_pos : 0 < ζ := (zero_lt_one.trans_le hζ₀_1).trans_le hζ_ge
      have hζ_far : 2 * M₀ ≤ ζ * δ_g ^ (1 / 2 : ℝ) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hδ_g _)).mp (le_max_right _ _)
      have hbd_fr : ∀ k : ℕ, ∀ x ∈ closure Ω,
          |u_seq k x - u_seq k x₀.1| ≤ ε / 2 + ζ * ‖x - x₀.1‖ ^ (1 / 2 : ℝ) := fun k x hx ↦ by
        have hfr_up : ∀ z ∈ frontier Ω,
            u_seq k z ≤ (g x₀.1 + ε / 2) + ζ * ‖z - x₀.1‖ ^ (1 / 2 : ℝ) := fun z hz ↦ by
          rw [hu_bdry k z hz]
          by_cases hlt_δ : ‖z - x₀.1‖ < δ_g
          · have hd := hg_near hz (by rwa [dist_eq_norm])
            rw [Real.dist_eq] at hd
            have hnn : 0 ≤ ζ * ‖z - x₀.1‖ ^ (1 / 2 : ℝ) := by positivity
            linarith [(abs_lt.mp hd).2]
          · push Not at hlt_δ
            have hmul := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hδ_g.le hlt_δ (by norm_num : (0 : ℝ) ≤ 1 / 2)) hζ_pos.le
            have hz_le := (abs_le.mp (hu_bdd k z (frontier_subset_closure hz))).2
            have hx₀_le := (abs_le.mp (hu_bdd k x₀.1 x₀.2)).1
            rw [hu_bdry k z hz] at hz_le; rw [hu_bdry k x₀.1 hx₀_fr] at hx₀_le
            linarith
        have hfr_lo : ∀ z ∈ frontier Ω,
            (g x₀.1 - ε / 2) - ζ * ‖z - x₀.1‖ ^ (1 / 2 : ℝ) ≤ u_seq k z := fun z hz ↦ by
          rw [hu_bdry k z hz]
          by_cases hlt_δ : ‖z - x₀.1‖ < δ_g
          · have hd := hg_near hz (by rwa [dist_eq_norm])
            rw [Real.dist_eq] at hd
            have hnn : 0 ≤ ζ * ‖z - x₀.1‖ ^ (1 / 2 : ℝ) := by positivity
            linarith [(abs_lt.mp hd).1]
          · push Not at hlt_δ
            have hmul := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hδ_g.le hlt_δ (by norm_num : (0 : ℝ) ≤ 1 / 2)) hζ_pos.le
            have hz_le := (abs_le.mp (hu_bdd k z (frontier_subset_closure hz))).1
            have hx₀_le := (abs_le.mp (hu_bdd k x₀.1 x₀.2)).2
            rw [hu_bdry k z hz] at hz_le; rw [hu_bdry k x₀.1 hx₀_fr] at hx₀_le
            linarith
        have hup := barrier_upper_le_of_frontier hΩ_open hΩ_bdd Subset.rfl hβ0 hβ2 hm0 hm_lt
          (hu_cont k) (hu_isub k) (hξ_bdd k) (hζ₀_spec ζ hζ_ge (g x₀.1 + ε / 2)).1
          hfr_up x hx
        have hlo := barrier_lower_le_of_frontier hΩ_open hΩ_bdd Subset.rfl hβ0 hβ2 hm0 hm_lt
          (hu_cont k) (hu_isup k) (hξ_bdd k) (hζ₀_spec ζ hζ_ge (g x₀.1 - ε / 2)).2
          hfr_lo x hx
        rw [hu_bdry k x₀.1 hx₀_fr]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      set δ_b : ℝ := (ε / (4 * ζ)) ^ (2 : ℝ)
      have hδ_b : 0 < δ_b := Real.rpow_pos_of_pos (div_pos hε (by positivity)) 2
      refine ⟨δ_b, hδ_b, fun x hdist k ↦ ?_⟩
      have hnorm_lt : ‖x.1 - x₀.1‖ < δ_b := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hdist
      have hrpow_lt : ‖x.1 - x₀.1‖ ^ (1 / 2 : ℝ) < ε / (4 * ζ) := by
        have h := Real.rpow_lt_rpow (norm_nonneg _) hnorm_lt (by norm_num : (0 : ℝ) < 1 / 2)
        rwa [← Real.rpow_mul (div_pos hε (by positivity)).le,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have hζ_lt : ζ * ‖x.1 - x₀.1‖ ^ (1 / 2 : ℝ) < ε / 4 := by
        have hmul := mul_lt_mul_of_pos_left hrpow_lt hζ_pos
        rwa [show ζ * (ε / (4 * ζ)) = ε / 4 by field_simp [hζ_pos.ne']] at hmul
      change dist (u_seq k x₀.1) (u_seq k x.1) < ε
      rw [dist_comm, Real.dist_eq]
      linarith [hbd_fr k x.1 x.2, hζ_lt]
  have hF_pt : ∀ x : closure Ω, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ k, F k x ∈ Q := fun x ↦
    ⟨Icc (-M₀) M₀, isCompact_Icc, fun k ↦ abs_le.mp (hu_bdd k x.1 x.2)⟩
  obtain ⟨u_map, -, φ, hφ, hlim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_eq hF_pt).tendsto_subseq
      (fun k ↦ subset_closure (mem_range_self k))
  have hunif_coe : TendstoUniformly (fun k (x : closure Ω) ↦ u_seq (φ k) x) u_map atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim
  set u : E → ℝ := fun x ↦ if hx : x ∈ closure Ω then u_map ⟨x, hx⟩ else 0
  have hu_eq_map : ∀ x : closure Ω, u x = u_map x := fun x ↦ by
    dsimp [u]; rw [dite_eq_left_of_eq_true (eq_true x.2)]
  have hu_cont_u : ContinuousOn u (closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr <| by
      rw [show (closure Ω).domRestrict u = ⇑u_map from funext hu_eq_map]
      exact u_map.continuous
  have hu_unif : TendstoUniformlyOn (u_seq ∘ φ) u atTop (closure Ω) :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr <| by
      simpa only [Function.comp_def, hu_eq_map] using hunif_coe
  have hu_loc : TendstoLocallyUniformlyOn (u_seq ∘ φ) u atTop Ω :=
    (hu_unif.mono subset_closure).tendstoLocallyUniformlyOn
  have hu_bdry_u : ∀ z ∈ frontier Ω, u z = g z := fun z hz ↦ by
    have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
    have hpt : Tendsto (fun k ↦ u_seq (φ k) z) atTop (𝓝 (u z)) :=
      (hunif_coe.tendsto_at ⟨z, hz_cl⟩).trans_eq (by simp [hu_eq_map ⟨z, hz_cl⟩])
    have hconst : Tendsto (fun _ : ℕ ↦ g z) atTop (𝓝 (g z)) := tendsto_const_nhds
    have hpt' : Tendsto (fun _ : ℕ ↦ g z) atTop (𝓝 (u z)) :=
      hpt.congr fun k ↦ hu_bdry (φ k) z hz
    exact tendsto_nhds_unique hpt' hconst
  have hξ_sub_conv : TendstoLocallyUniformlyOn (ξ_seq ∘ φ) ξ atTop Ω :=
    fun v hv x hx ↦ let ⟨t, ht, H⟩ := hξ_conv v hv x hx; ⟨t, ht, hφ.tendsto_atTop.eventually H⟩
  have hsub_u : IsFracInftySubsolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ x) u :=
    stability_subsol_lsc hΩ_open hβ2 hm0 (fun k ↦ (hu_cont (φ k)).mono subset_closure) hu_loc
      hξ_sub_conv hξ_lsc (fun k ↦ hu_isub (φ k))
  have hsup_u : IsFracInftySupersolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ x) u :=
    stability_supersol_usc hΩ_open hβ2 hm0 (fun k ↦ (hu_cont (φ k)).mono subset_closure) hu_loc
      hξ_sub_conv hξ_usc (fun k ↦ hu_isup (φ k))
  refine ⟨u, φ, hφ, hu_cont_u, hu_bdry_u, hu_unif, hu_loc, isDirichletSolOn_iff.mpr
    ⟨isDirichletSubsolOn_iff.mpr ⟨hu_cont_u.upperSemicontinuousOn,
      fun z hz ↦ (hu_bdry_u z hz).le, hsub_u⟩,
     isDirichletSupersolOn_iff.mpr ⟨hu_cont_u.lowerSemicontinuousOn,
      fun z hz ↦ (hu_bdry_u z hz).ge, hsup_u⟩⟩⟩

/-- **Dirichlet Viscosity Stability on $C^1$ Domains (`\label{lem_Stab}`)**: specialization of
`stability_dirichlet` to any `TauCeti.PDE.IsC1Domain hn Ω` in `EuclideanSpace ℝ (Fin n)`. -/
theorem stability_dirichlet_c1Domain {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC1Domain hn Ω)
    {β c m K : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β) (hK : 0 ≤ K)
    {ξ_seq u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {ξ g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hξ_bdd : ∀ j : ℕ, ∀ x ∈ Ω, |ξ_seq j x| ≤ K)
    (hξ_conv : TendstoLocallyUniformlyOn ξ_seq ξ atTop Ω)
    (hξ_lsc : LowerSemicontinuousOn ξ Ω) (hξ_usc : UpperSemicontinuousOn ξ Ω)
    (hu_sol : ∀ k : ℕ,
      IsDirichletSolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_seq k x) g (u_seq k)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = g z) ∧
      TendstoUniformlyOn (u_seq ∘ φ) u atTop (closure Ω) ∧
      TendstoLocallyUniformlyOn (u_seq ∘ φ) u atTop Ω ∧
      IsDirichletSolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ x) g u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    nontrivial_of_ne (EuclideanSpace.single ⟨0, hn⟩ 1) 0 fun h ↦ by
      have := congrArg (fun f : EuclideanSpace ℝ (Fin n) ↦ f ⟨0, hn⟩) h
      simp at this
  exact stability_dirichlet hΩ.isOpen hΩ.isBounded hΩ.nonempty hβ0 hβ2 hm0 hm_lt hK
    hξ_bdd hξ_conv hξ_lsc hξ_usc hu_sol

end DirichletStability

/-! ### Section 3: Non-Vacuity Witness on the Euclidean Plane -/

section Witnesses

/-- Non-vacuity witness on `ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` instantiating
`stability_dirichlet_c1Domain` with radial quadratic Dirichlet solutions
$u_k(x) = (1 + 1/(k + 1))(\|x\|^2 - 1)$ of
$\Delta_\infty^1 u_k = \|\nabla u_k\|^1 + \xi_k(x)$, $u_k = 0$ on $\partial B_1(0)$,
converging uniformly on $\overline{B_1(0)}$ to the non-constant solution $u(x) = \|x\|^2 - 1$
with $u(0) = -1 \ne u(\frac{1}{2} e_0)$. -/
theorem witness_perron_stability_euclideanPlane :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let ξ_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k x ↦ ((2 * (1 + 1 / ((k : ℝ) + 1))) ^ 2 - 2 * (1 + 1 / ((k : ℝ) + 1))) * ‖x‖
    let ξ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * ‖x‖
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let u_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun k x ↦ (1 + 1 / ((k : ℝ) + 1)) * (‖x‖ ^ 2 - 1)
    TauCeti.PDE.IsC1Domain (by omega : 0 < 2) Ω ∧
      (∀ k : ℕ, IsDirichletSolOn Ω 1 (fun x _ p ↦ 1 * ‖p‖ ^ (1 : ℝ) + ξ_seq k x) g (u_seq k)) ∧
      ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
        ContinuousOn u (closure Ω) ∧
        (∀ z ∈ frontier Ω, u z = g z) ∧
        TendstoUniformlyOn (u_seq ∘ φ) u atTop (closure Ω) ∧
        TendstoLocallyUniformlyOn (u_seq ∘ φ) u atTop Ω ∧
        IsDirichletSolOn Ω 1 (fun x _ p ↦ 1 * ‖p‖ ^ (1 : ℝ) + ξ x) g u ∧
        u 0 = -1 ∧
        u 0 ≠ u (EuclideanSpace.single 0 (1 / 2)) := by
  intro Ω ξ_seq ξ g u_seq
  have hΩ : TauCeti.PDE.IsC1Domain (by omega : 0 < 2) Ω :=
    TauCeti.PDE.isC1Domain_ball (by omega : 0 < 2) 0 zero_lt_one
  set a : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have ha_ge : ∀ k : ℕ, 1 ≤ a k := fun k ↦ by
    dsimp [a]; linarith [one_div_nonneg.mpr (by positivity : 0 ≤ (k : ℝ) + 1)]
  have ha_le : ∀ k : ℕ, a k ≤ 2 := fun k ↦ by
    dsimp [a]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  set φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hφ₀_eq : φ₀ = fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by ext x; simp [φ₀]
  have hφ₀_cd : ContDiff ℝ ⊤ φ₀ := by
    rw [hφ₀_eq]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have hφ₀_grad : ∀ x, ∇ φ₀ x = x := fun x ↦ by
    have hfd : HasFDerivAt φ₀ (innerSL ℝ x) x := by
      rw [hφ₀_eq]
      exact (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by
          simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq,
            smul_eq_mul, real_inner_comm y x]; ring)
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (hfd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp))).gradient
  have hu_sol : ∀ k : ℕ,
      IsDirichletSolOn Ω 1 (fun x _ p ↦ 1 * ‖p‖ ^ (1 : ℝ) + ξ_seq k x) g (u_seq k) := fun k ↦ by
    have ha_pos : 0 < a k := zero_lt_one.trans_le (ha_ge k)
    have hu_eq : u_seq k = fun x ↦ ((2 * a k) • φ₀) x + (-a k) := by
      ext x; dsimp [u_seq, a, φ₀]; ring
    have hu_cd : ContDiff ℝ ⊤ (u_seq k) := by
      rw [hu_eq]; exact (hφ₀_cd.const_smul (2 * a k)).add contDiff_const
    have hu_grad : ∀ x, ∇ (u_seq k) x = (2 * a k) • x := fun x ↦ by
      rw [hu_eq, gradient, fderiv_add_const, ← gradient]
      simpa only [starRingEnd_apply, star_trivial, hφ₀_grad x] using
        TauCeti.gradient_const_smul (f := φ₀) (x := x) (2 * a k)
    have hu_hess : ∀ x,
        TauCeti.hessianOperator (u_seq k) x =
          (2 * a k) • ContinuousLinearMap.id ℝ _ := fun x ↦ by
      rw [← TauCeti.fderiv_gradient,
        show ∇ (u_seq k) = fun y ↦ (2 * a k) • y from funext hu_grad]
      exact ((hasFDerivAt_id x).const_smul (2 * a k)).fderiv
    have hu_jet : ∀ x,
        fracInftyUpperJet 1 (∇ (u_seq k) x) (TauCeti.hessianOperator (u_seq k) x) =
          1 * ‖∇ (u_seq k) x‖ ^ (1 : ℝ) + ξ_seq k x ∧
        fracInftyLowerJet 1 (∇ (u_seq k) x) (TauCeti.hessianOperator (u_seq k) x) =
          1 * ‖∇ (u_seq k) x‖ ^ (1 : ℝ) + ξ_seq k x := fun x ↦ by
      have hjet_eq : fracInftyJet 1 ((2 * a k) • x)
          ((2 * a k) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
          (2 * a k) ^ 2 * ‖x‖ := by
        rw [fracInftyJet_def]
        by_cases hx0 : x = 0
        · simp [hx0, Real.zero_rpow]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg_one,
            smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
            real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [ha_pos.ne', hx_pos.ne']
      have hrhs : 1 * ‖(2 * a k) • x‖ ^ (1 : ℝ) + ξ_seq k x = (2 * a k) ^ 2 * ‖x‖ := by
        rw [Real.rpow_one, norm_smul, Real.norm_of_nonneg (by positivity)]
        dsimp [ξ_seq, a]; ring
      rw [fracInftyUpperJet_eq_fracInftyJet_of_ne (by norm_num),
        fracInftyLowerJet_eq_fracInftyJet_of_ne (by norm_num), hu_grad x, hu_hess x,
        hjet_eq, hrhs]
      exact ⟨rfl, rfl⟩
    have hbdry : ∀ z ∈ frontier Ω, u_seq k z = g z := fun z hz ↦ by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at hz
      have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      dsimp [u_seq, g]; rw [hzn]; ring
    exact isDirichletSolOn_iff.mpr
      ⟨isDirichletSubsolOn_iff.mpr ⟨hu_cd.continuous.continuousOn.upperSemicontinuousOn,
        fun z hz ↦ (hbdry z hz).le,
        isFracInftySubsolOn_of_contDiffOn isOpen_ball (hu_cd.contDiffOn.of_le (by simp))
          fun x _ ↦ (hu_jet x).1.ge⟩,
       isDirichletSupersolOn_iff.mpr ⟨hu_cd.continuous.continuousOn.lowerSemicontinuousOn,
        fun z hz ↦ (hbdry z hz).ge,
        isFracInftySupersolOn_of_contDiffOn isOpen_ball (hu_cd.contDiffOn.of_le (by simp))
          fun x _ ↦ (hu_jet x).2.le⟩⟩
  have hξ_bdd : ∀ j : ℕ, ∀ x ∈ Ω, |ξ_seq j x| ≤ 12 := fun j x hx ↦ by
    have ha1 := ha_ge j; have ha2 := ha_le j
    have hx1 : ‖x‖ ≤ 1 := by simpa [Ω, mem_ball, dist_zero_right] using (mem_ball.mp hx).le
    have hcoeff_nn : 0 ≤ (2 * a j) ^ 2 - 2 * a j := by nlinarith
    have hcoeff_le : (2 * a j) ^ 2 - 2 * a j ≤ 12 := by nlinarith
    dsimp [ξ_seq]; change |((2 * a j) ^ 2 - 2 * a j) * ‖x‖| ≤ 12
    rw [abs_of_nonneg (mul_nonneg hcoeff_nn (norm_nonneg x))]
    exact (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg x)).trans (by linarith)
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    simpa [a, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hξ_conv : TendstoLocallyUniformlyOn ξ_seq ξ atTop Ω := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.mpr ?_)
    intro ε hε
    have hb_lim : Tendsto (fun j ↦ (2 * a j) ^ 2 - 2 * a j) atTop (𝓝 2) := by
      convert ((ha_lim.const_mul 2).pow 2).sub (ha_lim.const_mul 2) using 1
      norm_num
    filter_upwards [hb_lim.eventually (Metric.ball_mem_nhds 2 hε)] with j hj x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa [Ω, mem_ball, dist_zero_right] using (mem_ball.mp hx).le
    have hdist2 : |2 - ((2 * a j) ^ 2 - 2 * a j)| < ε := by
      rw [← Real.dist_eq, dist_comm]; exact hj
    change dist (ξ x) (ξ_seq j x) < ε
    rw [Real.dist_eq]
    dsimp [ξ, ξ_seq]
    rw [show 2 * ‖x‖ - ((2 * a j) ^ 2 - 2 * a j) * ‖x‖ =
        (2 - ((2 * a j) ^ 2 - 2 * a j)) * ‖x‖ by ring, abs_mul, abs_of_nonneg (norm_nonneg x)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx1).trans_lt hdist2
  have hξ_cont : Continuous ξ := continuous_const.mul continuous_norm
  obtain ⟨u, φ, hφ, hu_cont, hu_bdry, hu_unif, hu_loc, hu_sol_lim⟩ :=
    stability_dirichlet_c1Domain hΩ zero_le_one (by norm_num) zero_le_one (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 12) hξ_bdd hξ_conv hξ_cont.continuousOn.lowerSemicontinuousOn
      hξ_cont.continuousOn.upperSemicontinuousOn hu_sol
  have hu_val : ∀ x ∈ closure Ω, u x = ‖x‖ ^ 2 - 1 := fun x hx ↦ by
    have h1 : Tendsto (fun k ↦ u_seq (φ k) x) atTop (𝓝 (u x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu_unif ε hε)
      exact ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk x hx⟩
    have h2 : Tendsto (fun k ↦ u_seq (φ k) x) atTop (𝓝 (‖x‖ ^ 2 - 1)) := by
      have ha_sub : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 1) := ha_lim.comp hφ.tendsto_atTop
      simpa [u_seq, a] using ha_sub.mul_const (‖x‖ ^ 2 - 1)
    exact tendsto_nhds_unique h1 h2
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure Ω :=
    subset_closure (mem_ball_self zero_lt_one)
  set x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  have hx₁_norm : ‖x₁‖ = 1 / 2 := by
    simp [x₁, PiLp.norm_single]
  have hx₁_cl : x₁ ∈ closure Ω :=
    subset_closure (mem_ball_zero_iff.mpr (by rw [hx₁_norm]; norm_num))
  have hu0 : u 0 = -1 := by rw [hu_val 0 h0_cl]; norm_num
  have hu1 : u x₁ = -3 / 4 := by rw [hu_val x₁ hx₁_cl, hx₁_norm]; norm_num
  exact ⟨hΩ, hu_sol, u, φ, hφ, hu_cont, hu_bdry, hu_unif, hu_loc, hu_sol_lim, hu0,
    by rw [hu0, hu1]; norm_num⟩

private lemma euclideanSpace_fin1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma euclideanSpace_fin1_eq_zero_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x = 0 ↔ x 0 = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i; exact h⟩

private lemma lowerSemicontinuous_ite_coord_zero {a b : ℝ} (hab : a ≤ b) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ if x 0 = 0 then a else b) := by
  intro x y hy
  by_cases hx : x 0 = 0
  · simp only [hx, ite_true] at hy
    exact .of_forall fun z ↦ by dsimp; split_ifs <;> linarith
  · simp only [hx, ite_false] at hy
    have hmem : {z : EuclideanSpace ℝ (Fin 1) | z 0 ≠ 0} ∈ 𝓝 x :=
      (isOpen_ne.preimage (PiLp.continuous_apply 2 _ 0)).mem_nhds hx
    filter_upwards [hmem] with z hz
    simpa [hz] using hy

private lemma deriv_eq_zero_of_eventually_neg_rpow_le {f : ℝ → ℝ} {d C : ℝ}
    (hfd : HasDerivAt f d 0) (hle : ∀ᶠ t in 𝓝 0, -C * |t| ^ (4 / 3 : ℝ) ≤ f t - f 0) :
    d = 0 := by
  have htend_r : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [smul_eq_mul] using hfd.tendsto_slope_zero_right
  have htend_l : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (0 + t) - f 0)) (𝓝[<] 0) (𝓝 d) := by
    simpa only [smul_eq_mul] using hfd.tendsto_slope_zero_left
  have hlim_r : Tendsto (fun t : ℝ ↦ -C * t ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 3 : ℝ)) 0 :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))).continuousAt
    simpa [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul (-C)
  have hlim_l : Tendsto (fun t : ℝ ↦ C * (-t) ^ (1 / 3 : ℝ)) (𝓝[<] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (-t) ^ (1 / 3 : ℝ)) 0 :=
      (continuous_id.neg.rpow_const
        (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))).continuousAt
    simpa [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul C
  have hev_r : ∀ᶠ t in 𝓝[>] 0, -C * t ^ (1 / 3 : ℝ) ≤ t⁻¹ * (f (0 + t) - f 0) := by
    filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with t ht hgt
    have ht_pos : 0 < t := hgt
    rw [abs_of_pos ht_pos] at ht
    have hmul := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ht_pos.le)
    have hrpow : t⁻¹ * (-C * t ^ (4 / 3 : ℝ)) = -C * t ^ (1 / 3 : ℝ) := by
      rw [show t⁻¹ * (-C * t ^ (4 / 3 : ℝ)) = -C * (t⁻¹ * t ^ (4 / 3 : ℝ)) by ring,
        ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
      norm_num
    calc -C * t ^ (1 / 3 : ℝ) = t⁻¹ * (-C * t ^ (4 / 3 : ℝ)) := hrpow.symm
      _ ≤ t⁻¹ * (f (0 + t) - f 0) := by rw [zero_add]; exact hmul
  have hev_l : ∀ᶠ t in 𝓝[<] 0, t⁻¹ * (f (0 + t) - f 0) ≤ C * (-t) ^ (1 / 3 : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with t ht hlt
    have ht_neg : t < 0 := hlt
    have hneg_pos : 0 < -t := neg_pos.mpr ht_neg
    rw [abs_of_neg ht_neg] at ht
    have hmul := mul_le_mul_of_nonpos_left ht (inv_nonpos.mpr ht_neg.le)
    have hrpow : t⁻¹ * (-C * (-t) ^ (4 / 3 : ℝ)) = C * (-t) ^ (1 / 3 : ℝ) := by
      have hinv : t⁻¹ = -(-t)⁻¹ := by rw [inv_neg, neg_neg]
      calc t⁻¹ * (-C * (-t) ^ (4 / 3 : ℝ))
          = C * ((-t)⁻¹ * (-t) ^ (4 / 3 : ℝ)) := by rw [hinv]; ring
        _ = C * (-t) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_neg_one (-t), ← Real.rpow_add hneg_pos]; norm_num
    calc t⁻¹ * (f (0 + t) - f 0) ≤ t⁻¹ * (-C * (-t) ^ (4 / 3 : ℝ)) := by
          rw [zero_add]; exact hmul
      _ = C * (-t) ^ (1 / 3 : ℝ) := hrpow
  exact le_antisymm (le_of_tendsto_of_tendsto htend_l hlim_l hev_l)
    (le_of_tendsto_of_tendsto hlim_r htend_r hev_r)

private lemma not_strictTouchesFromBelowOn_cusp {C : ℝ} (hC : 0 < C)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (ht : TauCeti.PDE.StrictTouchesFromBelowOn
      {x : EuclideanSpace ℝ (Fin 1) | -1 < x 0 ∧ x 0 < 1}
      (fun x ↦ C * (1 - |x 0| ^ (4 / 3 : ℝ))) φ 0) : False := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 < x 0 ∧ x 0 < 1}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e₀] at h0
  have he₀_coord : ∀ t : ℝ, (t • e₀) 0 = t := fun t ↦ by simp [e₀]
  let ψ : ℝ → ℝ := fun t ↦ φ (t • e₀)
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ t • e₀) := contDiff_id.smul contDiff_const
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := by
    change ContDiffAt ℝ 2 (φ ∘ fun t : ℝ ↦ t • e₀) 0
    exact (by simpa using hφ : ContDiffAt ℝ 2 φ ((0 : ℝ) • e₀)).comp 0
      (hlin.contDiffAt.of_le (by simp))
  have hψ_diff : DifferentiableAt ℝ ψ 0 := hψ_cd.differentiableAt (by norm_num)
  rw [TauCeti.PDE.strictTouchesFromBelowOn_iff, hΩ_open.nhdsWithin_eq h0_mem] at ht
  have hψ0 : ψ 0 = C := by simpa [ψ] using ht.2.1.symm
  have hcont_lin : Continuous (fun t : ℝ ↦ t • e₀) := continuous_id.smul continuous_const
  have htend_lin : Tendsto (fun t : ℝ ↦ t • e₀) (𝓝 0) (𝓝 0) := by
    simpa using hcont_lin.tendsto 0
  have hev_touch : ∀ᶠ t in 𝓝 0, t ≠ 0 → ψ t < C * (1 - |t| ^ (4 / 3 : ℝ)) := by
    filter_upwards [htend_lin.eventually ht.2.2] with t hlt ht0
    simpa [ψ, he₀_coord t] using hlt (smul_ne_zero ht0 he₀_ne)
  have hneg_rpow : ∀ᶠ t in 𝓝 0, -C * |t| ^ (4 / 3 : ℝ) ≤ (-ψ) t - (-ψ) 0 := by
    filter_upwards [hev_touch] with t ht_imp
    by_cases ht0 : t = 0
    · simp [ht0]
    · have h1 := ht_imp ht0
      have h2 : 0 ≤ C * |t| ^ (4 / 3 : ℝ) := mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg t) _)
      dsimp only [Pi.neg_apply]
      rw [hψ0]
      linarith
  have hneg_deriv0 : -deriv ψ 0 = 0 :=
    deriv_eq_zero_of_eventually_neg_rpow_le hψ_diff.hasDerivAt.neg hneg_rpow
  have hderiv0 : deriv ψ 0 = 0 := neg_eq_zero.mp hneg_deriv0
  have hev_cd : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 ψ t := hψ_cd.eventually (by simp)
  obtain ⟨r, hr, hr_spec⟩ := Metric.eventually_nhds_iff.mp (hev_cd.and hev_touch)
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hψ_ball : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) ψ (ball 0 r) :=
    fun t ht ↦ (hr_spec ht).1.contDiffWithinAt
  obtain ⟨hψ_diff_on, _, hdψ_cd1⟩ :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).mp hψ_ball
  have hdψ_cd1' : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (deriv ψ) (ball 0 r) := hdψ_cd1
  obtain ⟨hdψ_diff_on, _, hd2ψ_cd0⟩ :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).mp hdψ_cd1'
  have hd2ψ_cont : ContinuousOn (deriv (deriv ψ)) (ball 0 r) :=
    contDiffOn_zero.mp hd2ψ_cd0
  have hIcc_sub : Icc 0 δ ⊆ ball 0 r := fun t ht ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hr)
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hδ.le⟩ (hd2ψ_cont.mono hIcc_sub).abs
  set M_d2 : ℝ := |deriv (deriv ψ) t_max|
  set M : ℝ := M_d2 / 2
  have hdψ_lower : ∀ s ∈ Icc 0 δ, -M_d2 * s ≤ deriv ψ s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [hderiv0]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv ψ) (deriv (deriv ψ)) hs_pos
        (hdψ_diff_on.continuousOn.mono ((Icc_subset_Icc_right hs.2).trans hIcc_sub))
        fun y hy ↦ ((hdψ_diff_on y (hIcc_sub ⟨hy.1.le, hy.2.le.trans hs.2⟩)).differentiableAt
          (isOpen_ball.mem_nhds (hIcc_sub ⟨hy.1.le, hy.2.le.trans hs.2⟩))).hasDerivAt
      rw [hderiv0, sub_zero, sub_zero] at hslope
      have hc_le : |deriv (deriv ψ) c| ≤ M_d2 :=
        ht_max ⟨hc.1.le, hc.2.le.trans hs.2⟩
      have hmul : deriv ψ s = deriv (deriv ψ) c * s := ((eq_div_iff hs_pos.ne').mp hslope).symm
      rw [hmul]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hc_le).1]) hs_pos.le
  have hev_ineq : ∀ᶠ t in 𝓝[>] 0, C ≤ M * t ^ (2 / 3 : ℝ) := by
    have hIoo_mem : Ioo 0 δ ∈ 𝓝[>] 0 := by
      rw [← Ioi_inter_Iio]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
    filter_upwards [hIoo_mem] with t ht
    have ht_pos : 0 < t := ht.1
    have hdist : dist t 0 < r := hIcc_sub ⟨ht_pos.le, ht.2.le⟩
    let g : ℝ → ℝ := fun s ↦ ψ s - C + M * s ^ 2
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((hψ_diff_on.continuousOn.mono ((Icc_subset_Icc_right ht.2.le).trans hIcc_sub)).sub
        continuousOn_const).add (continuousOn_const.mul (continuousOn_pow 2))
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (deriv ψ s + M_d2 * s) s := fun s hs ↦ by
      have hs_ball : s ∈ ball 0 r := hIcc_sub ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      have h1 : HasDerivAt ψ (deriv ψ s) s :=
        ((hψ_diff_on s hs_ball).differentiableAt (isOpen_ball.mem_nhds hs_ball)).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ ↦ M * x ^ 2) (M_d2 * s) s := by
        simpa [M] using ((hasDerivAt_pow 2 s).const_mul M).congr_deriv (by
          dsimp [M]; simp; ring)
      exact (h1.sub_const C).add h2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ deriv ψ s + M_d2 * s)
      ht_pos hg_cont hg_deriv
    have hc_nonneg : 0 ≤ deriv ψ c + M_d2 * c := by
      linarith [hdψ_lower c ⟨hc.1.le, hc.2.le.trans ht.2.le⟩]
    have hg0 : g 0 = 0 := by simp [g, hψ0]
    have hdiv : 0 ≤ (g t - g 0) / (t - 0) := hslope ▸ hc_nonneg
    have hgt_nonneg : 0 ≤ g t := by
      have hsub : 0 ≤ g t - g 0 := (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
      rwa [hg0, sub_zero] at hsub
    have htouch := (hr_spec hdist).2 ht_pos.ne'
    rw [abs_of_pos ht_pos] at htouch
    have hpow_le : C * t ^ (4 / 3 : ℝ) ≤ M * t ^ 2 := by dsimp [g] at hgt_nonneg; linarith
    have hrpow_pos : 0 < t ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos ht_pos _
    have hsq_split : t ^ (2 : ℕ) = t ^ (2 / 3 : ℝ) * t ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; norm_num
    rw [hsq_split, ← mul_assoc] at hpow_le
    exact le_of_mul_le_mul_right hpow_le hrpow_pos
  have hlim_M : Tendsto (fun t : ℝ ↦ M * t ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) 0 :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))).continuousAt
    simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul M
  have hC_le : C ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_M hev_ineq
  linarith

private lemma cusp_isDirichletSolOn (k : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 < x 0 ∧ x 0 < 1}
    let ξ_seq : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ if x 0 = 0 then -1 else -(1 / ((k : ℝ) + 1))
    let u_seq : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ (3 / 4 : ℝ) * (3 / ((k : ℝ) + 1)) ^ (1 / 3 : ℝ) * (1 - |x 0| ^ (4 / 3 : ℝ))
    IsDirichletSolOn Ω 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ_seq x) (fun _ ↦ 0) u_seq := by
  intro Ω ξ_seq u_seq
  have hΩ_c1 : TauCeti.PDE.IsC1Domain zero_lt_one Ω :=
    (TauCeti.PDE.isC2AlphaDomain_Ioo_oneDim (by norm_num : (-1 : ℝ) < 1)
      zero_le_one).isC11Domain.isC1Domain
  have hΩ_open : IsOpen Ω := hΩ_c1.isOpen
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 _ 0
  have hcl_sub : closure Ω ⊆ {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 1} := by
    refine closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩) ?_
    exact (isClosed_le continuous_const hcoord).inter (isClosed_le hcoord continuous_const)
  have hfr_sub : frontier Ω ⊆ {x : EuclideanSpace ℝ (Fin 1) | x 0 = -1 ∨ x 0 = 1} := fun z hz ↦ by
    have hcl := hcl_sub (frontier_subset_closure hz)
    have hnot : z ∉ Ω := fun h ↦ hz.2 (hΩ_open.interior_eq.symm ▸ h)
    rcases lt_or_eq_of_le hcl.1 with hgt | h1
    · right; by_contra hne; exact hnot ⟨hgt, lt_of_le_of_ne hcl.2 hne⟩
    · left; exact h1.symm
  have hu_cont : Continuous u_seq :=
    continuous_const.mul
      (continuous_const.sub (hcoord.abs.rpow_const fun _ ↦ Or.inr (by norm_num)))
  have hu_bdry : ∀ z ∈ frontier Ω, u_seq z = 0 := fun z hz ↦ by
    rcases hfr_sub hz with hm | hp
    · simp [u_seq, hm]
    · simp [u_seq, hp]
  set C : ℝ := (3 / 4 : ℝ) * (3 / ((k : ℝ) + 1)) ^ (1 / 3 : ℝ)
  have hC_pos : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrpow3 : ((3 / ((k : ℝ) + 1)) ^ (1 / 3 : ℝ)) ^ 3 = 3 / ((k : ℝ) + 1) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hC_cube : -(4 / 9 : ℝ) * (16 / 9 : ℝ) * C ^ 3 = -(1 / ((k : ℝ) + 1)) := by
    dsimp [C]; rw [mul_pow, hrpow3]; ring
  set U : Set (EuclideanSpace ℝ (Fin 1)) := Ω ∩ {x : EuclideanSpace ℝ (Fin 1) | x 0 ≠ 0}
  have hU_open : IsOpen U := hΩ_open.inter (isOpen_ne.preimage hcoord)
  set h_rad : ℝ → ℝ := fun s ↦ C - powerProfile C (4 / 3 : ℝ) s
  have hu_rad : u_seq = fun y : EuclideanSpace ℝ (Fin 1) ↦ h_rad ‖y - 0‖ := funext fun y ↦ by
    dsimp [u_seq, C, h_rad]
    rw [powerProfile_def, sub_zero, euclideanSpace_fin1_norm y]
    ring
  have hU_calc : ∀ x ∈ U, ContDiffAt ℝ 2 u_seq x ∧
      fracInftyJet 0 (∇ u_seq x) (TauCeti.hessianOperator u_seq x) = -(1 / ((k : ℝ) + 1)) :=
    fun x hx ↦ by
      have hx_ne : x ≠ 0 := (euclideanSpace_fin1_eq_zero_iff x).not.mpr hx.2
      have hs_pos : 0 < ‖x - 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
      have hh_cd : ContDiffAt ℝ 2 h_rad ‖x - 0‖ :=
        contDiffAt_const.sub (powerProfile_contDiffAt C (4 / 3 : ℝ) hs_pos)
      have hd1 : deriv h_rad ‖x - 0‖ = -(C * (4 / 3 : ℝ) * ‖x - 0‖ ^ (1 / 3 : ℝ)) := by
        dsimp [h_rad]
        rw [deriv_const_sub, powerProfile_deriv C (4 / 3 : ℝ) hs_pos,
          show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]
      have hd2 : iteratedDeriv 2 h_rad ‖x - 0‖ =
          -(C * (4 / 3 : ℝ) * (1 / 3 : ℝ) * ‖x - 0‖ ^ (-2 / 3 : ℝ)) := by
        dsimp [h_rad]
        rw [iteratedDeriv_const_sub (by omega : 0 < 2), iteratedDeriv_neg,
          powerProfile_iteratedDeriv_two C (4 / 3 : ℝ) hs_pos,
          show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num,
          show (4 / 3 : ℝ) - 2 = -2 / 3 by norm_num]
      obtain ⟨hcd_x, _, _, hlap_x⟩ := radial_gradient_and_fracInftyLaplacian
        (E := EuclideanSpace ℝ (Fin 1)) (x₀ := 0) hx_ne hh_cd (Or.inl (by norm_num : (0 : ℝ) < 2))
      rw [← hu_rad] at hcd_x hlap_x
      have hderiv_abs : |deriv h_rad ‖x - 0‖| = C * (4 / 3 : ℝ) * ‖x - 0‖ ^ (1 / 3 : ℝ) := by
        rw [hd1, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hC_pos.le (by norm_num))
          (Real.rpow_nonneg hs_pos.le _))]
      have hs_pow_cancel : (‖x - 0‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖x - 0‖ ^ (-2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]
        norm_num
      have hval : |deriv h_rad ‖x - 0‖| ^ (2 - (0 : ℝ)) * iteratedDeriv 2 h_rad ‖x - 0‖ =
          -(1 / ((k : ℝ) + 1)) := by
        rw [hderiv_abs, hd2, show (2 : ℝ) - 0 = 2 by norm_num, Real.rpow_two]
        calc (C * (4 / 3 : ℝ) * ‖x - 0‖ ^ (1 / 3 : ℝ)) ^ 2 *
              -(C * (4 / 3 : ℝ) * (1 / 3 : ℝ) * ‖x - 0‖ ^ (-2 / 3 : ℝ))
            = -(4 / 9 : ℝ) * (16 / 9 : ℝ) * C ^ 3 *
                ((‖x - 0‖ ^ (1 / 3 : ℝ)) ^ 2 * ‖x - 0‖ ^ (-2 / 3 : ℝ)) := by ring
          _ = -(1 / ((k : ℝ) + 1)) := by rw [hs_pow_cancel, mul_one, hC_cube]
      refine ⟨hcd_x, ?_⟩
      rw [fracInftyJet_def, ← TauCeti.PDE.infinityLaplacian_def, hlap_x, hval]
  have hsol_U : IsFracInftySolOn U 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ_seq x) u_seq := by
    refine isFracInftySolOn_of_contDiffOn hU_open (fun x hx ↦ (hU_calc x hx).1.contDiffWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [fracInftyUpperJet_eq_fracInftyJet_of_ne (by norm_num), (hU_calc x hx).2]
      dsimp only [ξ_seq]
      split_ifs with h0
      · exact absurd h0 hx.2
      · norm_num
    · rw [fracInftyLowerJet_eq_fracInftyJet_of_ne (by norm_num), (hU_calc x hx).2]
      dsimp only [ξ_seq]
      split_ifs with h0
      · exact absurd h0 hx.2
      · norm_num
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_coord : ∀ t : ℝ, (t • e₀) 0 = t := fun t ↦ by simp [e₀]
  have he₀_inner : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪v, e₀⟫_ℝ = v 0 := fun v ↦ by
    rw [real_inner_comm]; simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
  have hu_sub : IsFracInftySubsolOn Ω 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ_seq x) u_seq := by
    refine isFracInftySubsolOn_iff.mpr
      ⟨hu_cont.continuousOn.upperSemicontinuousOn, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
    by_cases hx0 : x₀ 0 = 0
    · have hx0_zero : x₀ = 0 := (euclideanSpace_fin1_eq_zero_iff x₀).mpr hx0
      subst hx0_zero
      let ψ : ℝ → ℝ := fun t ↦ φ (t • e₀)
      have hφ_diff : DifferentiableAt ℝ φ 0 := hφ.differentiableAt (by norm_num)
      have hφ_fderiv :
          HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (∇ φ 0)) 0 :=
        hasGradientAt_iff_hasFDerivAt.mp hφ_diff.hasGradientAt
      have hlin_deriv : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
      have hψ_deriv : HasDerivAt ψ ⟪∇ φ 0, e₀⟫_ℝ 0 := by
        have h1 := hφ_fderiv.comp_hasDerivAt_of_eq 0 hlin_deriv (by simp)
        rw [InnerProductSpace.toDual_apply_apply] at h1
        exact h1
      rw [TauCeti.PDE.strictTouchesFromAboveOn_iff, hΩ_open.nhdsWithin_eq h0_mem] at ht
      have hψ0 : ψ 0 = C := by simpa [ψ, u_seq, C] using ht.2.1.symm
      have hcont_lin : Continuous (fun t : ℝ ↦ t • e₀) := continuous_id.smul continuous_const
      have htend_lin : Tendsto (fun t : ℝ ↦ t • e₀) (𝓝 0) (𝓝 0) := by
        simpa using hcont_lin.tendsto 0
      have he₀_ne : e₀ ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp [e₀] at h0
      have hneg_rpow : ∀ᶠ t in 𝓝 0, -C * |t| ^ (4 / 3 : ℝ) ≤ ψ t - ψ 0 := by
        filter_upwards [htend_lin.eventually ht.2.2] with t hlt
        by_cases ht0 : t = 0
        · simp [ht0]
        · have h1 := hlt (smul_ne_zero ht0 he₀_ne)
          simp only [u_seq, he₀_coord t] at h1
          rw [hψ0]
          change C * (1 - |t| ^ (4 / 3 : ℝ)) < ψ t at h1
          linarith
      have hinner0 : ⟪∇ φ 0, e₀⟫_ℝ = 0 :=
        deriv_eq_zero_of_eventually_neg_rpow_le hψ_deriv hneg_rpow
      have hgrad0 : ∇ φ 0 = 0 :=
        (euclideanSpace_fin1_eq_zero_iff (∇ φ 0)).mpr (by simpa [he₀_inner] using hinner0)
      rw [hgrad0, fracInftyUpperJet_eq_fracInftyJet_of_ne (by norm_num), fracInftyJet_zero_left]
      simp [ξ_seq]
    · rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht
      have ht_U : TauCeti.PDE.StrictTouchesFromAboveOn U u_seq φ x₀ :=
        TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
          ⟨⟨hx₀, hx0⟩, ht.2.1, ht.2.2.filter_mono (nhdsWithin_mono x₀ inter_subset_left)⟩
      exact (isFracInftySubsolOn_iff.mp (isFracInftySolOn_iff.mp hsol_U).1).2
        x₀ ⟨hx₀, hx0⟩ φ hφ ht_U
  have hu_sup : IsFracInftySupersolOn Ω 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ_seq x) u_seq := by
    refine isFracInftySupersolOn_iff.mpr
      ⟨hu_cont.continuousOn.lowerSemicontinuousOn, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
    by_cases hx0 : x₀ 0 = 0
    · have hx0_zero : x₀ = 0 := (euclideanSpace_fin1_eq_zero_iff x₀).mpr hx0
      subst hx0_zero
      exact (not_strictTouchesFromBelowOn_cusp hC_pos hφ (by simpa [Ω, u_seq, C] using ht)).elim
    · rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at ht
      have ht_U : TauCeti.PDE.StrictTouchesFromBelowOn U u_seq φ x₀ :=
        TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr
          ⟨⟨hx₀, hx0⟩, ht.2.1, ht.2.2.filter_mono (nhdsWithin_mono x₀ inter_subset_left)⟩
      exact (isFracInftySupersolOn_iff.mp (isFracInftySolOn_iff.mp hsol_U).2).2
        x₀ ⟨hx₀, hx0⟩ φ hφ ht_U
  exact isDirichletSolOn_iff.mpr
    ⟨isDirichletSubsolOn_iff.mpr
      ⟨hu_cont.continuousOn.upperSemicontinuousOn, fun z hz ↦ (hu_bdry z hz).le, hu_sub⟩,
     isDirichletSupersolOn_iff.mpr
      ⟨hu_cont.continuousOn.lowerSemicontinuousOn, fun z hz ↦ (hu_bdry z hz).ge, hu_sup⟩⟩

/-- **Formalization Note 5 Counterexample (Non-USC Limit Breaks `\label{lem_Stab}`)**:
without `UpperSemicontinuousOn ξ Ω`, the literal statement of Lemma 6 (`\label{lem_Stab}`,
`.tex:1432–1452`) fails for full Dirichlet viscosity solutions. On the bounded $C^1$ domain
`Ω = (-1, 1) ⊆ EuclideanSpace ℝ (Fin 1)` with `β = 0`, `c = 0`, `m = 1`, `K = 1`, and `g ≡ 0`,
the lower-semicontinuous forcings `ξ_seq k x = if x 0 = 0 then -1 else -(1 / (k + 1))` satisfy
`|ξ_seq k| ≤ 1` and converge uniformly on `Ω` to the lower-semicontinuous (non-USC) limit
`ξ x = if x 0 = 0 then -1 else 0`, while
`u_seq k x = (3 / 4) * (3 / (k + 1)) ^ (1 / 3) * (1 - |x 0| ^ (4 / 3))` are Dirichlet viscosity
solutions that converge uniformly to `u ≡ 0`, yet `u` fails to be a Dirichlet viscosity solution
with forcing `ξ` (failing the supersolution test at `0` against `ψ y = -‖y‖ ^ 2`). -/
theorem stability_dirichlet_fails_of_not_usc :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 < x 0 ∧ x 0 < 1}
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let ξ_seq : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k x ↦ if x 0 = 0 then -1 else -(1 / ((k : ℝ) + 1))
    let ξ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 = 0 then -1 else 0
    let u_seq : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k x ↦ (3 / 4 : ℝ) * (3 / ((k : ℝ) + 1)) ^ (1 / 3 : ℝ) * (1 - |x 0| ^ (4 / 3 : ℝ))
    TauCeti.PDE.IsC1Domain zero_lt_one Ω ∧
      (∀ k : ℕ, LowerSemicontinuousOn (ξ_seq k) Ω) ∧
      (∀ j : ℕ, ∀ x ∈ Ω, |ξ_seq j x| ≤ 1) ∧
      TendstoLocallyUniformlyOn ξ_seq ξ atTop Ω ∧
      LowerSemicontinuousOn ξ (closure Ω) ∧
      (∀ k : ℕ, IsDirichletSolOn Ω 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ_seq k x) g (u_seq k)) ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
        TendstoLocallyUniformlyOn (u_seq ∘ φ) u atTop Ω ∧
        IsDirichletSolOn Ω 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ x) g u := by
  intro Ω g ξ_seq ξ u_seq
  have hΩ : TauCeti.PDE.IsC1Domain zero_lt_one Ω :=
    (TauCeti.PDE.isC2AlphaDomain_Ioo_oneDim (by norm_num : (-1 : ℝ) < 1)
      zero_le_one).isC11Domain.isC1Domain
  have hξ_seq_lsc : ∀ k : ℕ, LowerSemicontinuousOn (ξ_seq k) Ω := fun k ↦ by
    have hk_le : (-1 : ℝ) ≤ -(1 / ((k : ℝ) + 1)) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
      linarith
    exact (lowerSemicontinuous_ite_coord_zero hk_le).lowerSemicontinuousOn Ω
  have hξ_bdd : ∀ j : ℕ, ∀ x ∈ Ω, |ξ_seq j x| ≤ 1 := fun j x _ ↦ by
    dsimp [ξ_seq]
    split_ifs
    · norm_num
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hj1 (by positivity)
  have hξ_conv : TendstoLocallyUniformlyOn ξ_seq ξ atTop Ω := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.mpr ?_)
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)]
      with j hj x _
    rw [Real.dist_eq]
    dsimp [ξ, ξ_seq]
    split_ifs
    · simpa using hε
    · rw [zero_sub, neg_neg, abs_of_nonneg (by positivity)]; exact hj
  have hξ_lsc : LowerSemicontinuousOn ξ (closure Ω) :=
    (lowerSemicontinuous_ite_coord_zero (by norm_num : (-1 : ℝ) ≤ 0)).lowerSemicontinuousOn
      (closure Ω)
  have hu_sol : ∀ k : ℕ,
      IsDirichletSolOn Ω 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ_seq k x) g (u_seq k) :=
    fun k ↦ cusp_isDirichletSolOn k
  refine ⟨hΩ, hξ_seq_lsc, hξ_bdd, hξ_conv, hξ_lsc, hu_sol, ?_⟩
  rintro ⟨u, φ, hφ, hu_loc, hu_sol_lim⟩
  have hc_lim : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) * (3 / ((k : ℝ) + 1)) ^ (1 / 3 : ℝ))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 3 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (3 : ℝ)
    have hrpow : ContinuousAt (fun r : ℝ ↦ r ^ (1 / 3 : ℝ)) 0 :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))).continuousAt
    have hlim1 : Tendsto (fun k : ℕ ↦ (3 / ((k : ℝ) + 1)) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
        hrpow.tendsto.comp hdiv
    simpa using hlim1.const_mul (3 / 4 : ℝ)
  have hu_zero : ∀ x ∈ Ω, u x = 0 := fun x hx ↦ by
    have h1 : Tendsto (fun k ↦ u_seq (φ k) x) atTop (𝓝 (u x)) := hu_loc.tendsto_at hx
    have h2 : Tendsto (fun k ↦ u_seq (φ k) x) atTop (𝓝 0) := by
      simpa [u_seq] using (hc_lim.comp hφ.tendsto_atTop).mul_const (1 - |x 0| ^ (4 / 3 : ℝ))
    exact tendsto_nhds_unique h1 h2
  have hu_isup : IsFracInftySupersolOn Ω 0 (fun x _ p ↦ 0 * ‖p‖ ^ (1 : ℝ) + ξ x) u :=
    (isDirichletSupersolOn_iff.mp (isDirichletSolOn_iff.mp hu_sol_lim).2).2.2
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω := by simp [Ω]
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -‖y‖ ^ 2
  have hψ_eq : ψ = fun y ↦ -⟪y, y⟫_ℝ := funext fun y ↦ by simp [ψ]
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := by
    rw [hψ_eq]
    exact (contDiff_id.inner ℝ contDiff_id).neg.contDiffAt
  have hψ_touch : TauCeti.PDE.StrictTouchesFromBelowOn Ω u ψ 0 := by
    rw [TauCeti.PDE.strictTouchesFromBelowOn_iff]
    refine ⟨h0_mem, by simp [ψ, hu_zero 0 h0_mem], ?_⟩
    rw [eventually_nhdsWithin_iff]
    refine .of_forall fun y hy hne ↦ ?_
    rw [hu_zero y hy]
    have hsq : 0 < ‖y‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne)
    dsimp only [ψ]
    linarith
  have hmax : IsLocalMax ψ 0 := .of_forall fun y ↦ by simp [ψ]
  have hψ_grad : ∇ ψ 0 = 0 := by rw [gradient, hmax.fderiv_eq_zero, map_zero]
  have hineq := (isFracInftySupersolOn_iff.mp hu_isup).2 0 h0_mem ψ hψ_cd hψ_touch
  rw [hψ_grad, fracInftyLowerJet_eq_fracInftyJet_of_ne (by norm_num), fracInftyJet_zero_left]
    at hineq
  simp [ξ] at hineq
  linarith

end Witnesses

end Papers.arxiv_2511_16116

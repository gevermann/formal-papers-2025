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

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Fractional Infinity Laplacian, Nonlinearities, Viscosity Solutions, and Symmetry

This module formalizes Section 2 (`\label{sec: 2}`) and the model operators and nonlinearities
`\label{main}`–`\label{Hf}` of Khuu–Huynh–Vo (`arXiv:2511.16116`) on real inner product spaces in
Lean with standard axioms:

1. **Extremal Rayleigh eigenvalues** (`maxRayleigh`, `minRayleigh`): variational supremum and
   infimum of $\langle x, A x \rangle$ on the unit sphere, with duality, quadratic bounds, Loewner
   monotonicity, sign rules, identity-shift laws, operator-norm Lipschitz continuity, finite-
   dimensional attainment, and linear-isometry conjugation invariance.
2. **Fractional $\infty$-Laplacian** (`fracInftyJet`, `fracInftyUpperJet`, `fracInftyLowerJet`,
   `fracInftyLaplacian`): $\Delta_\infty^\beta \varphi = \|\nabla \varphi\|^{-\beta}
   \Delta_\infty \varphi$ with $\beta = 2$ critical-point extensions via `maxRayleigh` and
   `minRayleigh`, algebraic symmetries, joint continuity for $\beta < 2$, and $\beta = 2$ bounds.
3. **Hamiltonians and nonlinearities**: the three gradient models (`gradPowerHamiltonian`,
   `negValueGradHamiltonian`, `posValueGradHamiltonian`, `HamiltonianKind`, `modelHamiltonian`),
   `IsAdmissibleHamiltonian`, and the Hardy–Hénon, Lane–Emden–Matukuma (LEM), and exponential
   nonlinearities (`hardyHenonNonlinearity`, `shiftedHardyHenonWeight`, `lemNonlinearity`,
   `shiftedLemWeight`, `expNonlinearity`).
4. **Viscosity framework and semijet / classical bridges**: `IsFracInftySubsolOn`,
   `IsFracInftySupersolOn`, `IsFracInftySolOn`, `IsDirichletSubsolOn`, `IsDirichletSupersolOn`,
   `IsDirichletSolOn`, strict/non-strict touching, semijet, closed-semijet, and classical $C^2$
   equivalences.
5. **$\mathcal{O}(n)$ and affine-isometry invariance**: invariance of gradients
   (`gradient_comp_add_right`, `gradient_comp_linearIsometryEquiv`,
   `gradient_comp_affineIsometryEquiv`, `norm_gradient_comp_affineIsometryEquiv`), Hessians,
   $\Delta_\infty$, $\Delta_\infty^\beta$, and viscosity solutions under linear/affine isometries
   and `Matrix.orthogonalGroup (Fin n) ℝ` (`Matrix.UnitaryGroup.toLinearIsometryEquiv`,
   `fracInftyLaplacian_comp_orthogonalGroup`).

## Main declarations

* `maxRayleigh`, `minRayleigh`, `abs_maxRayleigh_sub_le`, `abs_minRayleigh_sub_le`,
  `continuous_maxRayleigh`, `continuous_minRayleigh`.
* `fracInftyJet`, `fracInftyUpperJet`, `fracInftyLowerJet`, `fracInftyLaplacian`,
  `continuous_fracInftyJet_of_lt`.
* `HamiltonianKind`, `modelHamiltonian`, `IsAdmissibleHamiltonian`, `hardyHenonNonlinearity`,
  `shiftedHardyHenonWeight`, `lemNonlinearity`, `shiftedLemWeight`, `expNonlinearity`.
* `IsFracInftySubsolOn`, `IsFracInftySupersolOn`, `IsFracInftySolOn`, `IsDirichletSubsolOn`,
  `IsDirichletSupersolOn`, `IsDirichletSolOn`, `isFracInftySubsolOn_tfae`,
  `isFracInftySupersolOn_tfae`, `isFracInftySubsolOn_iff_closedUpperSemijet`,
  `isFracInftySupersolOn_iff_closedLowerSemijet`, `isFracInftySubsolOn_iff_classical`,
  `isFracInftySupersolOn_iff_classical`.
* `fracInftyLaplacian_comp_linearIsometryEquiv`, `fracInftyLaplacian_comp_affineIsometryEquiv`,
  `IsFracInftySubsolOn.comp_affineIsometryEquiv`, `IsFracInftySupersolOn.comp_affineIsometryEquiv`,
  `Matrix.UnitaryGroup.toLinearIsometryEquiv`, `fracInftyLaplacian_comp_orthogonalGroup`.

## Source correspondence

* `\label{main}`, `\label{Hf}`: `gradPowerHamiltonian`, `negValueGradHamiltonian`,
  `posValueGradHamiltonian`, `HamiltonianKind`, `modelHamiltonian`, `hardyHenonNonlinearity`,
  `lemNonlinearity`, `expNonlinearity`.
* `\label{sec: 2}` (`IsAdmissibleHamiltonian`): lines 936–940.
* `\label{matrix_A}`, `\label{Cond_M}`: `maxRayleigh`, `minRayleigh`,
  `maxRayleigh_nonpos_of_inner_nonpos`, `minRayleigh_nonneg_of_inner_nonneg`.
* `\label{Vis_sol}`: `IsFracInftySubsolOn`, `IsFracInftySupersolOn`, `IsFracInftySolOn`,
  `IsDirichletSubsolOn`, `IsDirichletSupersolOn`, `IsDirichletSolOn`.
* `\label{subjet}`: `isFracInftySubsolOn_tfae`, `isFracInftySupersolOn_tfae`,
  `isFracInftySubsolOn_iff_closedUpperSemijet`, `isFracInftySupersolOn_iff_closedLowerSemijet`.
* `\label{lem:rotation}`, `\label{lemma2.1}`, `\label{lemma2.2}`:
  `norm_gradient_comp_linearIsometryEquiv`, `infinityLaplacian_comp_linearIsometryEquiv`,
  `fracInftyLaplacian_comp_linearIsometryEquiv`, `fracInftyLaplacian_comp_orthogonalGroup`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix

namespace Papers.arxiv_2511_16116

/-! ### Section 1: Extremal Rayleigh Eigenvalues -/

section Rayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximal Rayleigh quotient $M(A) = \sup_{\|x\| = 1} \langle x, A x \rangle$. -/
def maxRayleigh (A : E →L[ℝ] E) : ℝ :=
  sSup ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1)

/-- Minimal Rayleigh quotient $m(A) = \inf_{\|x\| = 1} \langle x, A x \rangle$. -/
def minRayleigh (A : E →L[ℝ] E) : ℝ :=
  sInf ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1)

theorem maxRayleigh_def (A : E →L[ℝ] E) :
    maxRayleigh A = sSup ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1) := by
  rw [maxRayleigh]
theorem minRayleigh_def (A : E →L[ℝ] E) :
    minRayleigh A = sInf ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1) := by
  rw [minRayleigh]

private lemma abs_inner_apply_le_opNorm (A : E →L[ℝ] E) (x : E) :
    |⟪x, A x⟫_ℝ| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc |⟪x, A x⟫_ℝ| ≤ ‖x‖ * ‖A x‖ := abs_real_inner_le_norm x (A x)
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

private lemma abs_inner_apply_le_opNorm_of_mem_sphere (A : E →L[ℝ] E) {x : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) : |⟪x, A x⟫_ℝ| ≤ ‖A‖ := by
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  simpa [hx1] using abs_inner_apply_le_opNorm A x

theorem sphere_zero_one_nonempty [Nontrivial E] : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.mpr hv]⟩
theorem bddAbove_rayleighImage (A : E →L[ℝ] E) :
    BddAbove ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1) :=
  ⟨‖A‖, fun _ ⟨_, hx, hrx⟩ ↦ hrx ▸ (abs_le.mp (abs_inner_apply_le_opNorm_of_mem_sphere A hx)).2⟩
theorem bddBelow_rayleighImage (A : E →L[ℝ] E) :
    BddBelow ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1) :=
  ⟨-‖A‖, fun _ ⟨_, hx, hrx⟩ ↦ hrx ▸ (abs_le.mp (abs_inner_apply_le_opNorm_of_mem_sphere A hx)).1⟩
theorem inner_le_maxRayleigh_of_mem_sphere (A : E →L[ℝ] E) {x : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) : ⟪x, A x⟫_ℝ ≤ maxRayleigh A :=
  le_csSup (bddAbove_rayleighImage A) ⟨x, hx, rfl⟩
theorem minRayleigh_le_inner_of_mem_sphere (A : E →L[ℝ] E) {x : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) : minRayleigh A ≤ ⟪x, A x⟫_ℝ :=
  csInf_le (bddBelow_rayleighImage A) ⟨x, hx, rfl⟩

open scoped Pointwise in
@[simp] theorem minRayleigh_neg (A : E →L[ℝ] E) : minRayleigh (-A) = -maxRayleigh A := by
  rw [minRayleigh_def, maxRayleigh_def]
  have himg : (fun x : E ↦ ⟪x, (-A) x⟫_ℝ) '' Metric.sphere (0 : E) 1 =
      -((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1) := by
    ext r; simp only [mem_image, Set.mem_neg, neg_apply, inner_neg_right]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩
  rw [himg, Real.sInf_neg]

@[simp] theorem maxRayleigh_neg (A : E →L[ℝ] E) : maxRayleigh (-A) = -minRayleigh A := by
  have h := minRayleigh_neg (-A); rw [neg_neg] at h; linarith
theorem minRayleigh_le_maxRayleigh [Nontrivial E] (A : E →L[ℝ] E) :
    minRayleigh A ≤ maxRayleigh A := by
  obtain ⟨x, hx⟩ := sphere_zero_one_nonempty (E := E)
  exact (minRayleigh_le_inner_of_mem_sphere A hx).trans (inner_le_maxRayleigh_of_mem_sphere A hx)

theorem inner_le_maxRayleigh_mul_norm_sq (A : E →L[ℝ] E) (v : E) :
    ⟪v, A v⟫_ℝ ≤ maxRayleigh A * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : E) 1 := by simp [u, norm_smul, hv_pos.ne']
    have hle := inner_le_maxRayleigh_of_mem_sphere A hu
    have heq : ⟪u, A u⟫_ℝ = (‖v‖ ^ 2)⁻¹ * ⟪v, A v⟫_ℝ := by
      simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [heq, inv_mul_le_iff₀ (sq_pos_of_pos hv_pos)] at hle; simpa [mul_comm] using hle

theorem minRayleigh_mul_norm_sq_le_inner (A : E →L[ℝ] E) (v : E) :
    minRayleigh A * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ := by
  have h := inner_le_maxRayleigh_mul_norm_sq (-A) v
  rw [maxRayleigh_neg, neg_apply, inner_neg_right] at h; linarith

theorem maxRayleigh_mono {A B : E →L[ℝ] E} (h : ∀ v : E, ⟪v, A v⟫_ℝ ≤ ⟪v, B v⟫_ℝ) :
    maxRayleigh A ≤ maxRayleigh B := by
  by_cases hE : Nontrivial E
  · rw [maxRayleigh_def]
    exact csSup_le ((sphere_zero_one_nonempty (E := E)).image _) fun _ ⟨x, hx, hrx⟩ ↦
      hrx ▸ (h x).trans (inner_le_maxRayleigh_of_mem_sphere B hx)
  · rw [not_nontrivial_iff_subsingleton] at hE
    rw [show A = B from ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _]

theorem minRayleigh_mono {A B : E →L[ℝ] E} (h : ∀ v : E, ⟪v, A v⟫_ℝ ≤ ⟪v, B v⟫_ℝ) :
    minRayleigh A ≤ minRayleigh B := by
  have hm := maxRayleigh_mono (A := -B) (B := -A) fun v ↦ by
    simpa [neg_apply, inner_neg_right] using neg_le_neg (h v)
  rw [maxRayleigh_neg, maxRayleigh_neg] at hm; linarith

@[simp] theorem maxRayleigh_zero : maxRayleigh (0 : E →L[ℝ] E) = 0 := by
  by_cases hE : Nontrivial E
  · rw [maxRayleigh_def]
    refine le_antisymm (csSup_le ((sphere_zero_one_nonempty (E := E)).image _) ?_) ?_
    · rintro _ ⟨x, _, rfl⟩; simp
    · obtain ⟨x, hx⟩ := sphere_zero_one_nonempty (E := E)
      exact le_csSup (bddAbove_rayleighImage (0 : E →L[ℝ] E)) ⟨x, hx, by simp⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hemp : Metric.sphere (0 : E) 1 = ∅ := by
      ext x; simp only [Metric.mem_sphere, dist_zero_right, mem_empty_iff_false, iff_false]
      rw [Subsingleton.elim x 0, norm_zero]; norm_num
    simp [maxRayleigh_def, hemp]

@[simp] theorem minRayleigh_zero : minRayleigh (0 : E →L[ℝ] E) = 0 := by
  have h := minRayleigh_neg (0 : E →L[ℝ] E); rw [neg_zero, maxRayleigh_zero, neg_zero] at h; exact h
theorem maxRayleigh_nonpos_of_inner_nonpos {A : E →L[ℝ] E} (h : ∀ v : E, ⟪v, A v⟫_ℝ ≤ 0) :
    maxRayleigh A ≤ 0 := by simpa using maxRayleigh_mono (B := 0) (fun v ↦ by simpa using h v)
theorem minRayleigh_nonneg_of_inner_nonneg {A : E →L[ℝ] E} (h : ∀ v : E, 0 ≤ ⟪v, A v⟫_ℝ) :
    0 ≤ minRayleigh A := by simpa using minRayleigh_mono (A := 0) (fun v ↦ by simpa using h v)

theorem maxRayleigh_add_smul_id [Nontrivial E] (A : E →L[ℝ] E) (δ : ℝ) :
    maxRayleigh (A + δ • ContinuousLinearMap.id ℝ E) = maxRayleigh A + δ := by
  rw [maxRayleigh_def, maxRayleigh_def]
  have hne : ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1).Nonempty :=
    (sphere_zero_one_nonempty (E := E)).image _
  have himg : (fun x : E ↦ ⟪x, (A + δ • ContinuousLinearMap.id ℝ E) x⟫_ℝ) ''
      Metric.sphere (0 : E) 1 =
      (fun r : ℝ ↦ r + δ) '' ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1) := by
    ext r; simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      exact ⟨⟪x, A x⟫_ℝ, ⟨x, hx, rfl⟩, by simp [inner_add_right, real_inner_smul_right, hx1]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      exact ⟨x, hx, by simp [inner_add_right, real_inner_smul_right, hx1]⟩
  rw [himg]
  have hbdd : BddAbove ((fun r : ℝ ↦ r + δ) ''
      ((fun x : E ↦ ⟪x, A x⟫_ℝ) '' Metric.sphere (0 : E) 1)) :=
    ⟨maxRayleigh A + δ, fun _ ⟨_, ⟨y, hy, rfl⟩, hry⟩ ↦
      hry ▸ add_le_add_left (inner_le_maxRayleigh_of_mem_sphere A hy) δ⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) (le_sub_iff_add_le.mp (csSup_le hne ?_))
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact add_le_add_left (le_csSup (bddAbove_rayleighImage A) ⟨x, hx, rfl⟩) δ
  · rintro _ ⟨x, hx, rfl⟩
    exact le_sub_iff_add_le.mpr (le_csSup hbdd ⟨⟪x, A x⟫_ℝ, ⟨x, hx, rfl⟩, rfl⟩)

theorem minRayleigh_add_smul_id [Nontrivial E] (A : E →L[ℝ] E) (δ : ℝ) :
    minRayleigh (A + δ • ContinuousLinearMap.id ℝ E) = minRayleigh A + δ := by
  have h := maxRayleigh_add_smul_id (-A) (-δ)
  rw [show -A + (-δ) • ContinuousLinearMap.id ℝ E = -(A + δ • ContinuousLinearMap.id ℝ E) by
    ext v; simp; abel, maxRayleigh_neg, maxRayleigh_neg] at h
  linarith

@[simp] theorem maxRayleigh_smul_id [Nontrivial E] (δ : ℝ) :
    maxRayleigh (δ • ContinuousLinearMap.id ℝ E) = δ := by
  simpa using maxRayleigh_add_smul_id (0 : E →L[ℝ] E) δ

@[simp] theorem minRayleigh_smul_id [Nontrivial E] (δ : ℝ) :
    minRayleigh (δ • ContinuousLinearMap.id ℝ E) = δ := by
  simpa using minRayleigh_add_smul_id (0 : E →L[ℝ] E) δ

theorem maxRayleigh_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : E →L[ℝ] E) :
    maxRayleigh (c • A) = c * maxRayleigh A := by
  by_cases hE : Nontrivial E
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · refine le_antisymm (csSup_le ((sphere_zero_one_nonempty (E := E)).image _) ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [smul_apply, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (inner_le_maxRayleigh_of_mem_sphere A hx) hc_pos.le
      · have hle : maxRayleigh A ≤ c⁻¹ * maxRayleigh (c • A) := by
          refine csSup_le ((sphere_zero_one_nonempty (E := E)).image _) ?_
          rintro _ ⟨x, hx, rfl⟩; dsimp only
          calc ⟪x, A x⟫_ℝ = c⁻¹ * ⟪x, (c • A) x⟫_ℝ := by simp [real_inner_smul_right, hc_pos.ne']
            _ ≤ c⁻¹ * maxRayleigh (c • A) := mul_le_mul_of_nonneg_left
                (inner_le_maxRayleigh_of_mem_sphere (c • A) hx) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hzero : ∀ B : E →L[ℝ] E, B = 0 := fun B ↦ by ext v; exact Subsingleton.elim _ _
    rw [hzero (c • A), hzero A, maxRayleigh_zero, mul_zero]

theorem minRayleigh_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : E →L[ℝ] E) :
    minRayleigh (c • A) = c * minRayleigh A := by
  have h := maxRayleigh_smul_of_nonneg hc (-A)
  rw [smul_neg, maxRayleigh_neg, maxRayleigh_neg] at h; linarith

theorem abs_maxRayleigh_sub_le (A B : E →L[ℝ] E) : |maxRayleigh A - maxRayleigh B| ≤ ‖A - B‖ := by
  by_cases hE : Nontrivial E
  · have hstep : ∀ P Q : E →L[ℝ] E, maxRayleigh P ≤ maxRayleigh Q + ‖P - Q‖ := fun P Q ↦ by
      refine csSup_le ((sphere_zero_one_nonempty (E := E)).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : ⟪x, P x⟫_ℝ - ⟪x, Q x⟫_ℝ ≤ ‖P - Q‖ := by
        simpa [sub_apply, inner_sub_right] using
          (abs_le.mp (abs_inner_apply_le_opNorm_of_mem_sphere (P - Q) hx)).2
      linarith [inner_le_maxRayleigh_of_mem_sphere Q hx]
    rw [abs_sub_le_iff]; exact ⟨by linarith [hstep A B], by rw [norm_sub_rev]; linarith [hstep B A]⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    simp [show A = B from ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _]

theorem abs_minRayleigh_sub_le (A B : E →L[ℝ] E) : |minRayleigh A - minRayleigh B| ≤ ‖A - B‖ := by
  have h := abs_maxRayleigh_sub_le (-A) (-B)
  rw [maxRayleigh_neg, maxRayleigh_neg,
    show -minRayleigh A - -minRayleigh B = -(minRayleigh A - minRayleigh B) by ring, abs_neg,
    show -A - -B = -(A - B) by abel, norm_neg] at h; exact h

theorem lipschitzWith_maxRayleigh : LipschitzWith 1 (maxRayleigh : (E →L[ℝ] E) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simp only [dist_eq_norm, NNReal.coe_one, one_mul]; exact abs_maxRayleigh_sub_le A B

theorem lipschitzWith_minRayleigh : LipschitzWith 1 (minRayleigh : (E →L[ℝ] E) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simp only [dist_eq_norm, NNReal.coe_one, one_mul]; exact abs_minRayleigh_sub_le A B

@[fun_prop] theorem continuous_maxRayleigh : Continuous (maxRayleigh : (E →L[ℝ] E) → ℝ) :=
  lipschitzWith_maxRayleigh.continuous

@[fun_prop] theorem continuous_minRayleigh : Continuous (minRayleigh : (E →L[ℝ] E) → ℝ) :=
  lipschitzWith_minRayleigh.continuous

theorem maxRayleigh_le_opNorm (A : E →L[ℝ] E) : maxRayleigh A ≤ ‖A‖ := by
  have h := abs_maxRayleigh_sub_le A 0; rw [maxRayleigh_zero, sub_zero, sub_zero] at h
  exact (abs_le.mp h).2

theorem neg_opNorm_le_minRayleigh (A : E →L[ℝ] E) : -‖A‖ ≤ minRayleigh A := by
  have h := maxRayleigh_le_opNorm (-A); rw [maxRayleigh_neg, norm_neg] at h; linarith

theorem exists_mem_sphere_inner_eq_maxRayleigh [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →L[ℝ] E) : ∃ x ∈ Metric.sphere (0 : E) 1, ⟪x, A x⟫_ℝ = maxRayleigh A := by
  obtain ⟨x, hx, hxmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn sphere_zero_one_nonempty
    (continuous_id.inner (𝕜 := ℝ) A.continuous).continuousOn
  refine ⟨x, hx, le_antisymm (inner_le_maxRayleigh_of_mem_sphere A hx) ?_⟩
  rw [maxRayleigh_def]
  exact csSup_le ((sphere_zero_one_nonempty (E := E)).image _) fun _ ⟨_, hy, hry⟩ ↦
    hry ▸ hxmax hy

theorem exists_mem_sphere_inner_eq_minRayleigh [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →L[ℝ] E) : ∃ x ∈ Metric.sphere (0 : E) 1, ⟪x, A x⟫_ℝ = minRayleigh A := by
  obtain ⟨x, hx, hxmax⟩ := exists_mem_sphere_inner_eq_maxRayleigh (-A)
  rw [maxRayleigh_neg, neg_apply, inner_neg_right] at hxmax; exact ⟨x, hx, by linarith⟩

theorem maxRayleigh_conj_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) :
    maxRayleigh ((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      (A.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) = maxRayleigh A := by
  rw [maxRayleigh_def, maxRayleigh_def]
  have himg : (fun x : E ↦ ⟪x, ((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      (A.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) x⟫_ℝ) '' Metric.sphere (0 : E) 1 =
      (fun y : E ↦ ⟪y, A y⟫_ℝ) '' Metric.sphere (0 : E) 1 := by
    ext r; simp only [mem_image, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨O x, by simpa [LinearIsometryEquiv.norm_map] using hx,
        LinearIsometryEquiv.inner_map_eq_flip O x (A (O x))⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨O.symm y, by simpa [LinearIsometryEquiv.norm_map] using hy, ?_⟩
      simp [LinearIsometryEquiv.apply_symm_apply]
  rw [himg]

theorem minRayleigh_conj_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) :
    minRayleigh ((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      (A.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) = minRayleigh A := by
  have h := maxRayleigh_conj_linearIsometryEquiv O (-A)
  have hneg : (O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      ((-A).comp (O.toContinuousLinearEquiv : E →L[ℝ] E)) =
      -((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
        (A.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) := by ext x; simp
  rw [hneg, maxRayleigh_neg, maxRayleigh_neg] at h; linarith

end Rayleigh

/-! ### Section 2: Fractional $\infty$-Laplacian Operator -/

section FractionalInftyLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Jet-level fractional $\infty$-Laplacian $\|p\|^{-\beta} \langle X p, p \rangle$. -/
def fracInftyJet (β : ℝ) (p : E) (X : E →L[ℝ] E) : ℝ :=
  ‖p‖ ^ (-β) * ⟪X p, p⟫_ℝ

/-- Upper extension of `fracInftyJet` (`maxRayleigh X` when `β = 2 ∧ p = 0`). -/
def fracInftyUpperJet (β : ℝ) (p : E) (X : E →L[ℝ] E) : ℝ := by
  classical
  exact if β = 2 ∧ p = 0 then maxRayleigh X else fracInftyJet β p X

/-- Lower extension of `fracInftyJet` (`minRayleigh X` when `β = 2 ∧ p = 0`). -/
def fracInftyLowerJet (β : ℝ) (p : E) (X : E →L[ℝ] E) : ℝ := by
  classical
  exact if β = 2 ∧ p = 0 then minRayleigh X else fracInftyJet β p X

theorem fracInftyJet_def (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyJet β p X = ‖p‖ ^ (-β) * ⟪X p, p⟫_ℝ := by rw [fracInftyJet]

theorem fracInftyUpperJet_def (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    (β = 2 ∧ p = 0 → fracInftyUpperJet β p X = maxRayleigh X) ∧
      (¬ (β = 2 ∧ p = 0) → fracInftyUpperJet β p X = fracInftyJet β p X) := by
  classical
  constructor <;> intro h <;> simp [fracInftyUpperJet, h]

theorem fracInftyLowerJet_def (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    (β = 2 ∧ p = 0 → fracInftyLowerJet β p X = minRayleigh X) ∧
      (¬ (β = 2 ∧ p = 0) → fracInftyLowerJet β p X = fracInftyJet β p X) := by
  classical
  constructor <;> intro h <;> simp [fracInftyLowerJet, h]

theorem fracInftyJet_eq_div (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyJet β p X = ⟪X p, p⟫_ℝ / ‖p‖ ^ β := by
  rw [fracInftyJet_def, Real.rpow_neg (norm_nonneg p), inv_mul_eq_div]

@[simp] theorem fracInftyJet_zero_left (β : ℝ) (X : E →L[ℝ] E) : fracInftyJet β (0 : E) X = 0 := by
  simp [fracInftyJet_def]
@[simp] theorem fracInftyJet_zero_exp (p : E) (X : E →L[ℝ] E) :
    fracInftyJet 0 p X = ⟪X p, p⟫_ℝ := by simp [fracInftyJet_def]
@[simp] theorem fracInftyJet_neg_right (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyJet β p (-X) = -fracInftyJet β p X := by simp [fracInftyJet_def]
@[simp] theorem fracInftyJet_neg_left (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyJet β (-p) X = fracInftyJet β p X := by simp [fracInftyJet_def]
theorem fracInftyJet_neg_neg (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyJet β (-p) (-X) = -fracInftyJet β p X := by simp [fracInftyJet_def]
@[simp] theorem fracInftyUpperJet_eq_fracInftyJet_of_ne {β : ℝ} (hβ : β ≠ 2) (p : E)
    (X : E →L[ℝ] E) : fracInftyUpperJet β p X = fracInftyJet β p X :=
  (fracInftyUpperJet_def β p X).2 fun h ↦ hβ h.1
@[simp] theorem fracInftyLowerJet_eq_fracInftyJet_of_ne {β : ℝ} (hβ : β ≠ 2) (p : E)
    (X : E →L[ℝ] E) : fracInftyLowerJet β p X = fracInftyJet β p X :=
  (fracInftyLowerJet_def β p X).2 fun h ↦ hβ h.1
@[simp] theorem fracInftyUpperJet_eq_fracInftyJet_of_ne_zero (β : ℝ) {p : E} (hp : p ≠ 0)
    (X : E →L[ℝ] E) : fracInftyUpperJet β p X = fracInftyJet β p X :=
  (fracInftyUpperJet_def β p X).2 fun h ↦ hp h.2
@[simp] theorem fracInftyLowerJet_eq_fracInftyJet_of_ne_zero (β : ℝ) {p : E} (hp : p ≠ 0)
    (X : E →L[ℝ] E) : fracInftyLowerJet β p X = fracInftyJet β p X :=
  (fracInftyLowerJet_def β p X).2 fun h ↦ hp h.2
@[simp] theorem fracInftyUpperJet_two_zero (X : E →L[ℝ] E) :
    fracInftyUpperJet 2 (0 : E) X = maxRayleigh X :=
  (fracInftyUpperJet_def 2 (0 : E) X).1 ⟨rfl, rfl⟩
@[simp] theorem fracInftyLowerJet_two_zero (X : E →L[ℝ] E) :
    fracInftyLowerJet 2 (0 : E) X = minRayleigh X :=
  (fracInftyLowerJet_def 2 (0 : E) X).1 ⟨rfl, rfl⟩

@[simp] theorem fracInftyUpperJet_neg_neg (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyUpperJet β (-p) (-X) = -fracInftyLowerJet β p X := by
  classical
  rw [fracInftyUpperJet, fracInftyLowerJet]
  split_ifs with h1 h2 h2
  · simp [maxRayleigh_neg]
  · exact absurd ⟨h1.1, neg_eq_zero.mp h1.2⟩ h2
  · exact absurd ⟨h2.1, neg_eq_zero.mpr h2.2⟩ h1
  · simp

@[simp] theorem fracInftyLowerJet_neg_neg (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyLowerJet β (-p) (-X) = -fracInftyUpperJet β p X := by
  have h := fracInftyUpperJet_neg_neg β (-p) (-X); rw [neg_neg, neg_neg] at h; linarith

theorem fracInftyJet_smul_of_pos (β : ℝ) {c : ℝ} (hc : 0 < c) (p : E) (X : E →L[ℝ] E) :
    fracInftyJet β (c • p) (c • X) = c ^ (3 - β) * fracInftyJet β p X := by
  rw [fracInftyJet_def, fracInftyJet_def, norm_smul, Real.norm_of_nonneg hc.le,
    Real.mul_rpow hc.le (norm_nonneg p), smul_apply, map_smul, smul_smul,
    real_inner_smul_left, real_inner_smul_right]
  have hpow : c ^ (-β) * (c * c * c) = c ^ (3 - β) := by
    calc c ^ (-β) * (c * c * c) = c ^ (-β) * c ^ (3 : ℝ) := by norm_cast; ring
      _ = c ^ (-β + 3) := (Real.rpow_add hc (-β) 3).symm
      _ = c ^ (3 - β) := by ring_nf
  calc c ^ (-β) * ‖p‖ ^ (-β) * (c * c * (c * ⟪X p, p⟫_ℝ))
      = (c ^ (-β) * (c * c * c)) * (‖p‖ ^ (-β) * ⟪X p, p⟫_ℝ) := by ring
    _ = c ^ (3 - β) * (‖p‖ ^ (-β) * ⟪X p, p⟫_ℝ) := by rw [hpow]

theorem fracInftyJet_mono (β : ℝ) (p : E) {X Y : E →L[ℝ] E} (h : ⟪X p, p⟫_ℝ ≤ ⟪Y p, p⟫_ℝ) :
    fracInftyJet β p X ≤ fracInftyJet β p Y := by
  rw [fracInftyJet_def, fracInftyJet_def]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (norm_nonneg p) _)

theorem fracInftyUpperJet_mono (β : ℝ) (p : E) {X Y : E →L[ℝ] E}
    (h : ∀ v : E, ⟪v, X v⟫_ℝ ≤ ⟪v, Y v⟫_ℝ) :
    fracInftyUpperJet β p X ≤ fracInftyUpperJet β p Y := by
  classical
  rw [fracInftyUpperJet, fracInftyUpperJet]
  split_ifs
  · exact maxRayleigh_mono h
  · exact fracInftyJet_mono β p (by simpa [real_inner_comm] using h p)

theorem fracInftyLowerJet_mono (β : ℝ) (p : E) {X Y : E →L[ℝ] E}
    (h : ∀ v : E, ⟪v, X v⟫_ℝ ≤ ⟪v, Y v⟫_ℝ) :
    fracInftyLowerJet β p X ≤ fracInftyLowerJet β p Y := by
  classical
  rw [fracInftyLowerJet, fracInftyLowerJet]
  split_ifs
  · exact minRayleigh_mono h
  · exact fracInftyJet_mono β p (by simpa [real_inner_comm] using h p)

theorem abs_fracInftyJet_le_of_lt {β : ℝ} (hβ : β < 2) (p : E) (X : E →L[ℝ] E) :
    |fracInftyJet β p X| ≤ ‖X‖ * ‖p‖ ^ (2 - β) := by
  by_cases hp : p = 0
  · simp [hp, Real.zero_rpow (sub_ne_zero.mpr hβ.ne')]
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    rw [fracInftyJet_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _)]
    have hinner : |⟪X p, p⟫_ℝ| ≤ ‖X‖ * ‖p‖ ^ (2 : ℝ) := by
      rw [real_inner_comm, show (‖p‖ ^ (2 : ℝ)) = ‖p‖ ^ 2 by norm_cast]
      exact abs_inner_apply_le_opNorm X p
    calc ‖p‖ ^ (-β) * |⟪X p, p⟫_ℝ|
        ≤ ‖p‖ ^ (-β) * (‖X‖ * ‖p‖ ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (norm_nonneg p) _)
      _ = ‖X‖ * (‖p‖ ^ (-β) * ‖p‖ ^ (2 : ℝ)) := by ring
      _ = ‖X‖ * ‖p‖ ^ (2 - β) := by rw [← Real.rpow_add hp_pos]; congr 2; ring

theorem continuous_fracInftyJet_of_lt {β : ℝ} (hβ : β < 2) :
    Continuous (fun q : E × (E →L[ℝ] E) ↦ fracInftyJet β q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, X₀⟩
  by_cases hp₀ : p₀ = 0
  · subst hp₀; rw [Metric.continuousAt_iff]; intro ε hε
    have hexp : 0 < 2 - β := sub_pos.mpr hβ
    set M : ℝ := ‖X₀‖ + 1; have hM : 0 < M := by positivity
    set r : ℝ := min 1 ((ε / M) ^ (1 / (2 - β)))
    refine ⟨r, lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε hM) _), fun {q} hq ↦ ?_⟩
    have hq1 : ‖q.1‖ < r := by simpa [dist_zero_right] using (max_lt_iff.mp hq).1
    have hq2 : ‖q.2 - X₀‖ < 1 := by
      have h2 := (max_lt_iff.mp hq).2; rw [dist_eq_norm] at h2
      exact lt_of_lt_of_le h2 (min_le_left _ _)
    have hX : ‖q.2‖ ≤ M := by
      rw [show q.2 = (q.2 - X₀) + X₀ by abel]; exact (norm_add_le _ _).trans (by linarith)
    have hpow : ‖q.1‖ ^ (2 - β) < ε / M := by
      have h2 := Real.rpow_lt_rpow (norm_nonneg q.1) (lt_of_lt_of_le hq1 (min_le_right _ _)) hexp
      rwa [← Real.rpow_mul (div_pos hε hM).le, one_div_mul_cancel hexp.ne', Real.rpow_one] at h2
    rw [fracInftyJet_zero_left, Real.dist_eq, sub_zero]
    calc |fracInftyJet β q.1 q.2| ≤ ‖q.2‖ * ‖q.1‖ ^ (2 - β) := abs_fracInftyJet_le_of_lt hβ q.1 q.2
      _ ≤ M * ‖q.1‖ ^ (2 - β) := mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg (norm_nonneg _) _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hpow hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · have h1 : ContinuousAt (fun q : E × (E →L[ℝ] E) ↦ ‖q.1‖ ^ (-β)) (p₀, X₀) :=
      (continuous_norm.comp continuous_fst).continuousAt.rpow continuousAt_const
        (Or.inl (norm_ne_zero_iff.mpr hp₀))
    have h2 : ContinuousAt (fun q : E × (E →L[ℝ] E) ↦ ⟪q.2 q.1, q.1⟫_ℝ) (p₀, X₀) :=
      ((continuous_snd.clm_apply continuous_fst).inner continuous_fst).continuousAt
    simp only [fracInftyJet_def]; exact h1.mul h2

theorem continuousOn_fracInftyJet_ne_zero (β : ℝ) :
    ContinuousOn (fun q : E × (E →L[ℝ] E) ↦ fracInftyJet β q.1 q.2) {q | q.1 ≠ 0} := by
  intro ⟨p₀, X₀⟩ hp₀
  have h1 : ContinuousAt (fun q : E × (E →L[ℝ] E) ↦ ‖q.1‖ ^ (-β)) (p₀, X₀) :=
    (continuous_norm.comp continuous_fst).continuousAt.rpow continuousAt_const
      (Or.inl (norm_ne_zero_iff.mpr hp₀))
  have h2 : ContinuousAt (fun q : E × (E →L[ℝ] E) ↦ ⟪q.2 q.1, q.1⟫_ℝ) (p₀, X₀) :=
    ((continuous_snd.clm_apply continuous_fst).inner continuous_fst).continuousAt
  simp only [fracInftyJet_def]; exact (h1.mul h2).continuousWithinAt

theorem fracInftyJet_two_le_maxRayleigh {p : E} (hp : p ≠ 0) (X : E →L[ℝ] E) :
    fracInftyJet 2 p X ≤ maxRayleigh X := by
  rw [fracInftyJet_eq_div, show (‖p‖ ^ (2 : ℝ)) = ‖p‖ ^ 2 by norm_cast,
    div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hp)), real_inner_comm]
  exact inner_le_maxRayleigh_mul_norm_sq X p

theorem minRayleigh_le_fracInftyJet_two {p : E} (hp : p ≠ 0) (X : E →L[ℝ] E) :
    minRayleigh X ≤ fracInftyJet 2 p X := by
  rw [fracInftyJet_eq_div, show (‖p‖ ^ (2 : ℝ)) = ‖p‖ ^ 2 by norm_cast,
    le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hp)), real_inner_comm]
  exact minRayleigh_mul_norm_sq_le_inner X p

theorem fracInftyUpperJet_two_le_maxRayleigh (p : E) (X : E →L[ℝ] E) :
    fracInftyUpperJet 2 p X ≤ maxRayleigh X := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero 2 hp]
    exact fracInftyJet_two_le_maxRayleigh hp X

theorem minRayleigh_le_fracInftyLowerJet_two (p : E) (X : E →L[ℝ] E) :
    minRayleigh X ≤ fracInftyLowerJet 2 p X := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [fracInftyLowerJet_eq_fracInftyJet_of_ne_zero 2 hp]
    exact minRayleigh_le_fracInftyJet_two hp X

theorem fracInftyJet_conj_linearIsometryEquiv (β : ℝ) (O : E ≃ₗᵢ[ℝ] E) (p : E) (X : E →L[ℝ] E) :
    fracInftyJet β (O.symm p) ((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      (X.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) = fracInftyJet β p X := by
  simp [fracInftyJet_def, LinearIsometryEquiv.inner_map_eq_flip]

theorem fracInftyUpperJet_conj_linearIsometryEquiv (β : ℝ) (O : E ≃ₗᵢ[ℝ] E) (p : E)
    (X : E →L[ℝ] E) :
    fracInftyUpperJet β (O.symm p) ((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      (X.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) = fracInftyUpperJet β p X := by
  classical
  rw [fracInftyUpperJet, fracInftyUpperJet]
  have hzero : O.symm p = 0 ↔ p = 0 := map_eq_zero_iff O.symm O.symm.injective
  split_ifs with h1 h2 h2
  · exact maxRayleigh_conj_linearIsometryEquiv O X
  · exact absurd (hzero.mp h1.2) fun hp ↦ h2 ⟨h1.1, hp⟩
  · exact absurd (hzero.mpr h2.2) fun hp ↦ h1 ⟨h2.1, hp⟩
  · exact fracInftyJet_conj_linearIsometryEquiv β O p X

theorem fracInftyLowerJet_conj_linearIsometryEquiv (β : ℝ) (O : E ≃ₗᵢ[ℝ] E) (p : E)
    (X : E →L[ℝ] E) :
    fracInftyLowerJet β (O.symm p) ((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      (X.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) = fracInftyLowerJet β p X := by
  have h := fracInftyUpperJet_conj_linearIsometryEquiv β O (-p) (-X)
  have hneg : (O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
      ((-X).comp (O.toContinuousLinearEquiv : E →L[ℝ] E)) =
      -((O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
        (X.comp (O.toContinuousLinearEquiv : E →L[ℝ] E))) := by ext v; simp
  rw [map_neg, hneg, fracInftyUpperJet_neg_neg, fracInftyUpperJet_neg_neg] at h; linarith

section ClassicalOperator

variable [CompleteSpace E]

/-- Classical **fractional $\infty$-Laplacian**
$\Delta_\infty^\beta \varphi(x) = \|\nabla \varphi(x)\|^{-\beta}
\langle D^2 \varphi(x) \nabla \varphi(x), \nabla \varphi(x) \rangle$. -/
def fracInftyLaplacian (β : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  fracInftyJet β (∇ φ x) (TauCeti.hessianOperator φ x)

theorem fracInftyLaplacian_def (β : ℝ) (φ : E → ℝ) (x : E) :
    fracInftyLaplacian β φ x = fracInftyJet β (∇ φ x) (TauCeti.hessianOperator φ x) := by
  rw [fracInftyLaplacian]

@[simp] theorem fracInftyLaplacian_zero (φ : E → ℝ) (x : E) :
    fracInftyLaplacian 0 φ x = TauCeti.PDE.infinityLaplacian φ x := by
  rw [fracInftyLaplacian_def, fracInftyJet_zero_exp, TauCeti.PDE.infinityLaplacian_def]
@[simp] theorem fracInftyLaplacian_const (β c : ℝ) (x : E) :
    fracInftyLaplacian β (fun _ : E ↦ c) x = 0 := by
  have hgrad : ∇ (fun _ : E ↦ c) x = 0 := by simp [gradient]
  rw [fracInftyLaplacian_def, hgrad, fracInftyJet_zero_left]
private lemma gradient_add_const (φ : E → ℝ) (c : ℝ) : ∇ (fun y ↦ φ y + c) = ∇ φ := by
  funext y; simp [gradient, fderiv_add_const]
private lemma hessianOperator_add_const (φ : E → ℝ) (c : ℝ) (x : E) :
    TauCeti.hessianOperator (fun y ↦ φ y + c) x = TauCeti.hessianOperator φ x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, gradient_add_const]
private lemma hessianOperator_neg (φ : E → ℝ) (x : E) :
    TauCeti.hessianOperator (-φ) x = -TauCeti.hessianOperator φ x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]
private lemma hessianOperator_const_smul (c : ℝ) (φ : E → ℝ) (x : E) :
    TauCeti.hessianOperator (c • φ) x = c • TauCeti.hessianOperator φ x := by
  have hgrad : ∇ (c • φ) = c • ∇ φ := by
    funext y; simpa only [Pi.smul_apply, starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := φ) (x := y) c
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := ∇ φ) c) x
@[simp] theorem fracInftyLaplacian_add_const (β : ℝ) (φ : E → ℝ) (c : ℝ) (x : E) :
    fracInftyLaplacian β (fun y ↦ φ y + c) x = fracInftyLaplacian β φ x := by
  rw [fracInftyLaplacian_def, fracInftyLaplacian_def, gradient_add_const, hessianOperator_add_const]
@[simp] theorem fracInftyLaplacian_neg (β : ℝ) (φ : E → ℝ) (x : E) :
    fracInftyLaplacian β (-φ) x = -fracInftyLaplacian β φ x := by
  rw [fracInftyLaplacian_def, fracInftyLaplacian_def, TauCeti.gradient_neg, hessianOperator_neg,
    fracInftyJet_neg_neg]
theorem fracInftyLaplacian_const_smul_of_pos (β : ℝ) {c : ℝ} (hc : 0 < c) (φ : E → ℝ) (x : E) :
    fracInftyLaplacian β (c • φ) x = c ^ (3 - β) * fracInftyLaplacian β φ x := by
  have hgrad : ∇ (c • φ) x = c • ∇ φ x := by
    simpa only [starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := φ) (x := x) c
  rw [fracInftyLaplacian_def, fracInftyLaplacian_def, hgrad, hessianOperator_const_smul,
    fracInftyJet_smul_of_pos β hc]

end ClassicalOperator

end FractionalInftyLaplacian

/-! ### Section 3: Model Hamiltonians and Hardy–Hénon / LEM / Exponential Nonlinearities -/

section HamiltoniansAndNonlinearities

variable {E : Type*} [NormedAddCommGroup E]

/-- Pure gradient-power Hamiltonian $H(u, p) = \|p\|^m$ (`\label{Hf}`). -/
def gradPowerHamiltonian (m : ℝ) (_ : ℝ) (p : E) : ℝ := ‖p‖ ^ m
/-- Negative value-gradient Hamiltonian $H(u, p) = -\max(u, 0)^q \|p\|^m$ (`\label{Hf}`). -/
def negValueGradHamiltonian (q m : ℝ) (r : ℝ) (p : E) : ℝ := -(max r 0) ^ q * ‖p‖ ^ m
/-- Positive value-gradient Hamiltonian $H(u, p) = \max(u, 0)^q \|p\|^m$ (`\label{Hf}`). -/
def posValueGradHamiltonian (q m : ℝ) (r : ℝ) (p : E) : ℝ := (max r 0) ^ q * ‖p‖ ^ m
theorem gradPowerHamiltonian_def (m r : ℝ) (p : E) :
    gradPowerHamiltonian m r p = ‖p‖ ^ m := by rw [gradPowerHamiltonian]
theorem negValueGradHamiltonian_def (q m r : ℝ) (p : E) :
    negValueGradHamiltonian q m r p = -(max r 0) ^ q * ‖p‖ ^ m := by rw [negValueGradHamiltonian]
theorem posValueGradHamiltonian_def (q m r : ℝ) (p : E) :
    posValueGradHamiltonian q m r p = (max r 0) ^ q * ‖p‖ ^ m := by rw [posValueGradHamiltonian]
@[simp] theorem negValueGradHamiltonian_of_nonneg (q m : ℝ) {r : ℝ} (hr : 0 ≤ r) (p : E) :
    negValueGradHamiltonian q m r p = -r ^ q * ‖p‖ ^ m := by
  simp [negValueGradHamiltonian_def, max_eq_left hr]
@[simp] theorem posValueGradHamiltonian_of_nonneg (q m : ℝ) {r : ℝ} (hr : 0 ≤ r) (p : E) :
    posValueGradHamiltonian q m r p = r ^ q * ‖p‖ ^ m := by
  simp [posValueGradHamiltonian_def, max_eq_left hr]

/-- Enumeration of the three model Hamiltonians in `\label{Hf}`. -/
inductive HamiltonianKind : Type
  | gradPower
  | negValueGrad (q : ℝ)
  | posValueGrad (q : ℝ)

/-- Unified evaluation of the three model Hamiltonians in `\label{Hf}`. -/
def modelHamiltonian (kind : HamiltonianKind) (m : ℝ) (r : ℝ) (p : E) : ℝ :=
  match kind with
  | .gradPower => gradPowerHamiltonian m r p
  | .negValueGrad q => negValueGradHamiltonian q m r p
  | .posValueGrad q => posValueGradHamiltonian q m r p
@[simp] theorem modelHamiltonian_gradPower (m r : ℝ) (p : E) :
    modelHamiltonian .gradPower m r p = gradPowerHamiltonian m r p := by rw [modelHamiltonian]
@[simp] theorem modelHamiltonian_negValueGrad (q m r : ℝ) (p : E) :
    modelHamiltonian (.negValueGrad q) m r p = negValueGradHamiltonian q m r p := by
  rw [modelHamiltonian]
@[simp] theorem modelHamiltonian_posValueGrad (q m r : ℝ) (p : E) :
    modelHamiltonian (.posValueGrad q) m r p = posValueGradHamiltonian q m r p := by
  rw [modelHamiltonian]

/-- Section 2 admissibility conditions on `H : E → E → ℝ` over `closure Ω` for order
`m ∈ [0, 3 - β)`. -/
def IsAdmissibleHamiltonian (Ω : Set E) (β m : ℝ) (H : E → E → ℝ) : Prop :=
  ContinuousOn (Function.uncurry H) (closure Ω ×ˢ Set.univ) ∧
    (0 ≤ m ∧ m < 3 - β) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, ∀ p : E, |H x p| ≤ C * (1 + ‖p‖ ^ m)) ∧
    (∃ ω : ℝ → ℝ, Continuous ω ∧ (∀ t : ℝ, 0 ≤ ω t) ∧ ω 0 = 0 ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ p : E,
        |H x p - H y p| ≤ ω ‖x - y‖ * (1 + ‖p‖ ^ m))

theorem isAdmissibleHamiltonian_def (Ω : Set E) (β m : ℝ) (H : E → E → ℝ) :
    IsAdmissibleHamiltonian Ω β m H =
      (ContinuousOn (Function.uncurry H) (closure Ω ×ˢ Set.univ) ∧
        (0 ≤ m ∧ m < 3 - β) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, ∀ p : E, |H x p| ≤ C * (1 + ‖p‖ ^ m)) ∧
        (∃ ω : ℝ → ℝ, Continuous ω ∧ (∀ t : ℝ, 0 ≤ ω t) ∧ ω 0 = 0 ∧
          ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ p : E,
            |H x p - H y p| ≤ ω ‖x - y‖ * (1 + ‖p‖ ^ m))) := by rw [IsAdmissibleHamiltonian]
theorem isAdmissibleHamiltonian_iff {Ω : Set E} {β m : ℝ} {H : E → E → ℝ} :
    IsAdmissibleHamiltonian Ω β m H ↔
      ContinuousOn (Function.uncurry H) (closure Ω ×ˢ Set.univ) ∧
        (0 ≤ m ∧ m < 3 - β) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, ∀ p : E, |H x p| ≤ C * (1 + ‖p‖ ^ m)) ∧
        (∃ ω : ℝ → ℝ, Continuous ω ∧ (∀ t : ℝ, 0 ≤ ω t) ∧ ω 0 = 0 ∧
          ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ p : E,
            |H x p - H y p| ≤ ω ‖x - y‖ * (1 + ‖p‖ ^ m)) := by rw [isAdmissibleHamiltonian_def]

theorem isAdmissibleHamiltonian_const_mul_norm_rpow (Ω : Set E) {β m : ℝ} (hm0 : 0 ≤ m)
    (hm_lt : m < 3 - β) (c : ℝ) :
    IsAdmissibleHamiltonian Ω β m (fun _ p ↦ c * ‖p‖ ^ m) := by
  refine ⟨?_, ⟨hm0, hm_lt⟩, ⟨|c|, abs_nonneg c, fun _ _ p ↦ ?_⟩,
    ⟨fun _ ↦ 0, continuous_const, fun _ ↦ le_rfl, rfl, fun _ _ _ _ p ↦ by simp⟩⟩
  · exact (continuous_const.mul ((continuous_norm.comp continuous_snd).rpow_const
      fun _ ↦ Or.inr hm0)).continuousOn
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) m)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg c)

/-- Hardy–Hénon nonlinearity $f(r, u) = r^\alpha \max(u, 0)^\gamma$ (`\label{Hf}`). -/
def hardyHenonNonlinearity (α γ : ℝ) (r u : ℝ) : ℝ := r ^ α * (max u 0) ^ γ
/-- Shifted Hardy–Hénon spatial weight $(\|x - x_0\| - \rho)_+^\alpha$ (Theorems 7 and 11). -/
def shiftedHardyHenonWeight (x₀ : E) (ρ α : ℝ) (x : E) : ℝ := (max (‖x - x₀‖ - ρ) 0) ^ α
/-- Generalized Lane–Emden–Matukuma nonlinearity $(1 + r^2)^{-\alpha} \max(u, 0)^\gamma$. -/
def lemNonlinearity (α γ : ℝ) (r u : ℝ) : ℝ := (1 + r ^ 2) ^ (-α) * (max u 0) ^ γ
/-- Shifted Lane–Emden–Matukuma spatial weight $(1 + (\|x - x_0\| - \rho)^2)^{-\alpha}$. -/
def shiftedLemWeight (x₀ : E) (ρ α : ℝ) (x : E) : ℝ := (1 + (‖x - x₀‖ - ρ) ^ 2) ^ (-α)
/-- Exponential nonlinearity $|u|^\gamma e^u$ (`\label{Hf}`, Theorem 15). -/
def expNonlinearity (γ : ℝ) (u : ℝ) : ℝ := |u| ^ γ * Real.exp u
theorem hardyHenonNonlinearity_def (α γ r u : ℝ) :
    hardyHenonNonlinearity α γ r u = r ^ α * (max u 0) ^ γ := by rw [hardyHenonNonlinearity]
theorem shiftedHardyHenonWeight_def (x₀ : E) (ρ α : ℝ) (x : E) :
    shiftedHardyHenonWeight x₀ ρ α x = (max (‖x - x₀‖ - ρ) 0) ^ α := by
  rw [shiftedHardyHenonWeight]
theorem lemNonlinearity_def (α γ r u : ℝ) :
    lemNonlinearity α γ r u = (1 + r ^ 2) ^ (-α) * (max u 0) ^ γ := by rw [lemNonlinearity]
theorem shiftedLemWeight_def (x₀ : E) (ρ α : ℝ) (x : E) :
    shiftedLemWeight x₀ ρ α x = (1 + (‖x - x₀‖ - ρ) ^ 2) ^ (-α) := by rw [shiftedLemWeight]
theorem expNonlinearity_def (γ u : ℝ) :
    expNonlinearity γ u = |u| ^ γ * Real.exp u := by rw [expNonlinearity]
@[simp] theorem hardyHenonNonlinearity_of_nonneg (α γ r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    hardyHenonNonlinearity α γ r u = r ^ α * u ^ γ := by
  simp [hardyHenonNonlinearity_def, max_eq_left hu]
@[simp] theorem lemNonlinearity_of_nonneg (α γ r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    lemNonlinearity α γ r u = (1 + r ^ 2) ^ (-α) * u ^ γ := by
  simp [lemNonlinearity_def, max_eq_left hu]
theorem hardyHenonNonlinearity_nonneg (α γ : ℝ) {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    0 ≤ hardyHenonNonlinearity α γ r u :=
  mul_nonneg (Real.rpow_nonneg hr α) (Real.rpow_nonneg (le_max_right u 0) γ)
theorem shiftedHardyHenonWeight_nonneg (x₀ : E) (ρ α : ℝ) (x : E) :
    0 ≤ shiftedHardyHenonWeight x₀ ρ α x := Real.rpow_nonneg (le_max_right _ 0) α
theorem lemNonlinearity_nonneg (α γ r u : ℝ) : 0 ≤ lemNonlinearity α γ r u :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (le_max_right u 0) γ)
theorem shiftedLemWeight_pos (x₀ : E) (ρ α : ℝ) (x : E) : 0 < shiftedLemWeight x₀ ρ α x :=
  Real.rpow_pos_of_pos (by positivity) _
theorem expNonlinearity_nonneg (γ u : ℝ) : 0 ≤ expNonlinearity γ u :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg u) γ) (Real.exp_pos u).le

theorem hardyHenonNonlinearity_mono_right (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (hardyHenonNonlinearity α γ r) := fun u v huv ↦ by
  rw [hardyHenonNonlinearity_def, hardyHenonNonlinearity_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right u 0) (max_le_max_right 0 huv) hγ) (Real.rpow_nonneg hr α)

theorem lemNonlinearity_mono_right (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (r : ℝ) :
    Monotone (lemNonlinearity α γ r) := fun u v huv ↦ by
  rw [lemNonlinearity_def, lemNonlinearity_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right u 0) (max_le_max_right 0 huv) hγ)
    (Real.rpow_nonneg (by positivity) _)

theorem expNonlinearity_monotoneOn_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    MonotoneOn (expNonlinearity γ) (Set.Ici 0) := fun u hu v hv huv ↦ by
  rw [expNonlinearity_def, expNonlinearity_def, abs_of_nonneg hu, abs_of_nonneg hv]
  exact mul_le_mul (Real.rpow_le_rpow hu huv hγ) (Real.exp_le_exp.mpr huv)
    (Real.exp_pos u).le (Real.rpow_nonneg hv γ)

theorem continuous_lemNonlinearity (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (fun q : ℝ × ℝ ↦ lemNonlinearity α γ q.1 q.2) := by
  have h1 : Continuous (fun r : ℝ ↦ (1 + r ^ 2) ^ (-α)) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun r ↦
      Or.inl (by positivity : 0 < 1 + r ^ 2).ne'
  have h2 : Continuous (fun u : ℝ ↦ (max u 0) ^ γ) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hγ
  exact (h1.comp continuous_fst).mul (h2.comp continuous_snd)

theorem continuous_expNonlinearity {γ : ℝ} (hγ : 0 ≤ γ) : Continuous (expNonlinearity γ) :=
  (continuous_abs.rpow_const fun _ ↦ Or.inr hγ).mul Real.continuous_exp

end HamiltoniansAndNonlinearities

/-! ### Section 4: Viscosity Subsolutions, Supersolutions, and Semijet Bridges -/

section ViscositySolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Interior viscosity subsolution of $\Delta_\infty^\beta u \ge F$ (`\label{Vis_sol}`). -/
def IsFracInftySubsolOn (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
      F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀)

/-- Interior viscosity supersolution of $\Delta_\infty^\beta u \le F$ (`\label{Vis_sol}`). -/
def IsFracInftySupersolOn (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
      fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ F x₀ (u x₀) (∇ φ x₀)

/-- Interior viscosity solution of $\Delta_\infty^\beta u = F$ (`\label{Vis_sol}`). -/
def IsFracInftySolOn (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) : Prop :=
  IsFracInftySubsolOn Ω β F u ∧ IsFracInftySupersolOn Ω β F u
/-- Dirichlet viscosity subsolution with boundary upper bound $u \le g$ on $\partial\Omega$. -/
def IsDirichletSubsolOn (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (g u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u (closure Ω) ∧ (∀ x ∈ frontier Ω, u x ≤ g x) ∧
    IsFracInftySubsolOn Ω β F u
/-- Dirichlet viscosity supersolution with boundary lower bound $g \le u$ on $\partial\Omega$. -/
def IsDirichletSupersolOn (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (g u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u (closure Ω) ∧ (∀ x ∈ frontier Ω, g x ≤ u x) ∧
    IsFracInftySupersolOn Ω β F u
/-- Dirichlet viscosity solution on $\Omega$ with boundary trace $g$ on $\partial\Omega$. -/
def IsDirichletSolOn (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (g u : E → ℝ) : Prop :=
  IsDirichletSubsolOn Ω β F g u ∧ IsDirichletSupersolOn Ω β F g u
theorem isFracInftySubsolOn_def (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) :
    IsFracInftySubsolOn Ω β F u = (UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
      F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀)) := by
  rw [IsFracInftySubsolOn]
theorem isFracInftySupersolOn_def (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) :
    IsFracInftySupersolOn Ω β F u = (LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
      fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ F x₀ (u x₀) (∇ φ x₀)) := by
  rw [IsFracInftySupersolOn]

theorem isFracInftySolOn_def (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) :
    IsFracInftySolOn Ω β F u =
      (IsFracInftySubsolOn Ω β F u ∧ IsFracInftySupersolOn Ω β F u) := by
  rw [IsFracInftySolOn]

theorem isDirichletSubsolOn_def (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (g u : E → ℝ) :
    IsDirichletSubsolOn Ω β F g u = (UpperSemicontinuousOn u (closure Ω) ∧
      (∀ x ∈ frontier Ω, u x ≤ g x) ∧ IsFracInftySubsolOn Ω β F u) := by rw [IsDirichletSubsolOn]

theorem isDirichletSupersolOn_def (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (g u : E → ℝ) :
    IsDirichletSupersolOn Ω β F g u = (LowerSemicontinuousOn u (closure Ω) ∧
      (∀ x ∈ frontier Ω, g x ≤ u x) ∧ IsFracInftySupersolOn Ω β F u) := by
  rw [IsDirichletSupersolOn]

theorem isDirichletSolOn_def (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (g u : E → ℝ) :
    IsDirichletSolOn Ω β F g u =
      (IsDirichletSubsolOn Ω β F g u ∧ IsDirichletSupersolOn Ω β F g u) := by
  rw [IsDirichletSolOn]

@[simp, grind =] theorem isFracInftySubsolOn_iff {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ}
    {u : E → ℝ} :
    IsFracInftySubsolOn Ω β F u ↔ UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
      F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
  rw [isFracInftySubsolOn_def]

@[simp, grind =] theorem isFracInftySupersolOn_iff {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ}
    {u : E → ℝ} :
    IsFracInftySupersolOn Ω β F u ↔ LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
      fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ F x₀ (u x₀) (∇ φ x₀) := by
  rw [isFracInftySupersolOn_def]

@[simp, grind =] theorem isFracInftySolOn_iff {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ}
    {u : E → ℝ} :
    IsFracInftySolOn Ω β F u ↔ IsFracInftySubsolOn Ω β F u ∧ IsFracInftySupersolOn Ω β F u := by
  rw [isFracInftySolOn_def]

@[simp, grind =] theorem isDirichletSubsolOn_iff {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ}
    {g u : E → ℝ} :
    IsDirichletSubsolOn Ω β F g u ↔ UpperSemicontinuousOn u (closure Ω) ∧
      (∀ x ∈ frontier Ω, u x ≤ g x) ∧ IsFracInftySubsolOn Ω β F u := by
  rw [isDirichletSubsolOn_def]

@[simp, grind =] theorem isDirichletSupersolOn_iff {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ}
    {g u : E → ℝ} :
    IsDirichletSupersolOn Ω β F g u ↔ LowerSemicontinuousOn u (closure Ω) ∧
      (∀ x ∈ frontier Ω, g x ≤ u x) ∧ IsFracInftySupersolOn Ω β F u := by
  rw [isDirichletSupersolOn_def]

@[simp, grind =] theorem isDirichletSolOn_iff {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ}
    {g u : E → ℝ} :
    IsDirichletSolOn Ω β F g u ↔
      IsDirichletSubsolOn Ω β F g u ∧ IsDirichletSupersolOn Ω β F g u := by
  rw [isDirichletSolOn_def]

theorem isFracInftySupersolOn_iff_neg {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ} :
    IsFracInftySupersolOn Ω β F u ↔
      IsFracInftySubsolOn Ω β (fun x r p ↦ -F x (-r) (-p)) (-u) := by
  rw [isFracInftySupersolOn_iff, isFracInftySubsolOn_iff, upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ φ hφ ht ↦ ?_, fun h x₀ hx₀ φ hφ ht ↦ ?_⟩
  · have ht' : TauCeti.PDE.StrictTouchesFromBelowOn Ω u (-φ) x₀ := by
      rw [TauCeti.PDE.strictTouchesFromBelowOn_iff_neg, neg_neg]; exact ht
    have hres := h x₀ hx₀ (-φ) hφ.neg ht'
    rw [TauCeti.gradient_neg, hessianOperator_neg, fracInftyLowerJet_neg_neg] at hres
    simp only [Pi.neg_apply, neg_neg]; linarith
  · have hres := h x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp ht)
    rw [TauCeti.gradient_neg, hessianOperator_neg, fracInftyUpperJet_neg_neg] at hres
    simp only [Pi.neg_apply, neg_neg] at hres; linarith

theorem isFracInftySubsolOn_iff_neg {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ} :
    IsFracInftySubsolOn Ω β F u ↔
      IsFracInftySupersolOn Ω β (fun x r p ↦ -F x (-r) (-p)) (-u) := by
  rw [isFracInftySupersolOn_iff_neg, neg_neg]; simp only [neg_neg]

theorem isFracInftySubsolOn_iff_clauses {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ} :
    IsFracInftySubsolOn Ω β F u ↔
      UpperSemicontinuousOn u Ω ∧
        (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
          (∇ φ x₀ ≠ 0 ∨ β ≠ 2) → F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyLaplacian β φ x₀) ∧
        (β = 2 → ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
          ∇ φ x₀ = 0 → F x₀ (u x₀) 0 ≤ maxRayleigh (TauCeti.hessianOperator φ x₀)) := by
  rw [isFracInftySubsolOn_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun x₀ hx₀ φ hφ ht hne ↦ ?_, fun hβ x₀ hx₀ φ hφ ht h0 ↦ ?_⟩,
     fun ⟨h1, h2⟩ x₀ hx₀ φ hφ ht ↦ ?_⟩
  · have hres := h x₀ hx₀ φ hφ ht
    rcases hne with hp | hβ
    · rwa [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero β hp, ← fracInftyLaplacian_def] at hres
    · rwa [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ, ← fracInftyLaplacian_def] at hres
  · subst hβ; have hres := h x₀ hx₀ φ hφ ht; rwa [h0, fracInftyUpperJet_two_zero] at hres
  · by_cases hcase : β = 2 ∧ ∇ φ x₀ = 0
    · rw [hcase.1, hcase.2, fracInftyUpperJet_two_zero]; exact h2 hcase.1 x₀ hx₀ φ hφ ht hcase.2
    · rw [(fracInftyUpperJet_def β (∇ φ x₀) _).2 hcase, ← fracInftyLaplacian_def]
      exact h1 x₀ hx₀ φ hφ ht (by tauto)

theorem isFracInftySupersolOn_iff_clauses {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ} :
    IsFracInftySupersolOn Ω β F u ↔
      LowerSemicontinuousOn u Ω ∧
        (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
          (∇ φ x₀ ≠ 0 ∨ β ≠ 2) → fracInftyLaplacian β φ x₀ ≤ F x₀ (u x₀) (∇ φ x₀)) ∧
        (β = 2 → ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
          ∇ φ x₀ = 0 → minRayleigh (TauCeti.hessianOperator φ x₀) ≤ F x₀ (u x₀) 0) := by
  rw [isFracInftySupersolOn_iff_neg, isFracInftySubsolOn_iff_clauses, upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h x₀ hx₀ φ hφ ht hne ↦ ?_, fun h x₀ hx₀ φ hφ ht hne ↦ ?_⟩
    · have hres := h x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp ht)
        (by simpa [TauCeti.gradient_neg] using hne)
      rw [fracInftyLaplacian_neg, TauCeti.gradient_neg] at hres
      simp only [Pi.neg_apply, neg_neg] at hres; linarith
    · have ht' : TauCeti.PDE.StrictTouchesFromBelowOn Ω u (-φ) x₀ := by
        rw [TauCeti.PDE.strictTouchesFromBelowOn_iff_neg, neg_neg]; exact ht
      have hres := h x₀ hx₀ (-φ) hφ.neg ht' (by simpa [TauCeti.gradient_neg] using hne)
      rw [fracInftyLaplacian_neg, TauCeti.gradient_neg] at hres
      simp only [Pi.neg_apply, neg_neg]; linarith
  · refine ⟨fun h hβ x₀ hx₀ φ hφ ht h0 ↦ ?_, fun h hβ x₀ hx₀ φ hφ ht h0 ↦ ?_⟩
    · have hres := h hβ x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp ht)
        (by simp [TauCeti.gradient_neg, h0])
      rw [hessianOperator_neg, maxRayleigh_neg] at hres
      simp only [Pi.neg_apply, neg_neg, neg_zero] at hres; linarith
    · have ht' : TauCeti.PDE.StrictTouchesFromBelowOn Ω u (-φ) x₀ := by
        rw [TauCeti.PDE.strictTouchesFromBelowOn_iff_neg, neg_neg]; exact ht
      have hres := h hβ x₀ hx₀ (-φ) hφ.neg ht' (by simp [TauCeti.gradient_neg, h0])
      rw [hessianOperator_neg, minRayleigh_neg] at hres
      simp only [Pi.neg_apply, neg_neg, neg_zero]; linarith

theorem IsFracInftySubsolOn.mono {Ω U : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ}
    (hu : IsFracInftySubsolOn Ω β F u) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsFracInftySubsolOn U β F u := by
  rw [isFracInftySubsolOn_iff] at hu ⊢
  refine ⟨hu.1.mono hsub, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff, hU.nhdsWithin_eq hx₀] at ht
  exact hu.2 x₀ (hsub hx₀) φ hφ (TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
    ⟨hsub hx₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

theorem IsFracInftySupersolOn.mono {Ω U : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ}
    (hu : IsFracInftySupersolOn Ω β F u) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsFracInftySupersolOn U β F u := by
  rw [isFracInftySupersolOn_iff_neg] at hu ⊢; exact hu.mono hU hsub

theorem IsFracInftySolOn.mono {Ω U : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ}
    (hu : IsFracInftySolOn Ω β F u) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsFracInftySolOn U β F u := ⟨hu.1.mono hU hsub, hu.2.mono hU hsub⟩

theorem IsFracInftySubsolOn.mono_forcing {Ω : Set E} {β : ℝ} {F F' : E → ℝ → E → ℝ} {u : E → ℝ}
    (hu : IsFracInftySubsolOn Ω β F u) (hle : ∀ x ∈ Ω, ∀ p : E, F' x (u x) p ≤ F x (u x) p) :
    IsFracInftySubsolOn Ω β F' u := by
  rw [isFracInftySubsolOn_iff] at hu ⊢
  exact ⟨hu.1, fun x₀ hx₀ φ hφ ht ↦ (hle x₀ hx₀ (∇ φ x₀)).trans (hu.2 x₀ hx₀ φ hφ ht)⟩

theorem IsFracInftySupersolOn.mono_forcing {Ω : Set E} {β : ℝ} {F F' : E → ℝ → E → ℝ} {u : E → ℝ}
    (hu : IsFracInftySupersolOn Ω β F u) (hle : ∀ x ∈ Ω, ∀ p : E, F x (u x) p ≤ F' x (u x) p) :
    IsFracInftySupersolOn Ω β F' u := by
  rw [isFracInftySupersolOn_iff] at hu ⊢
  exact ⟨hu.1, fun x₀ hx₀ φ hφ ht ↦ (hu.2 x₀ hx₀ φ hφ ht).trans (hle x₀ hx₀ (∇ φ x₀))⟩

omit [CompleteSpace E] in
private lemma tendsto_fracInftyUpperJet_add_inv_smul_id (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    Tendsto (fun n : ℕ ↦ fracInftyUpperJet β p (X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E))
      atTop (𝓝 (fracInftyUpperJet β p X)) := by
  have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_X : Tendsto (fun n : ℕ ↦ X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
      atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.add (hlim_δ.smul_const (ContinuousLinearMap.id ℝ E))
  by_cases hcase : β = 2 ∧ p = 0
  · rw [hcase.1, hcase.2]; simp only [fracInftyUpperJet_two_zero]
    exact continuous_maxRayleigh.continuousAt.tendsto.comp hlim_X
  · simp only [(fracInftyUpperJet_def β p _).2 hcase, fracInftyJet_def]
    have hcont : Continuous (fun Y : E →L[ℝ] E ↦ ‖p‖ ^ (-β) * ⟪Y p, p⟫_ℝ) :=
      continuous_const.mul ((ContinuousLinearMap.apply ℝ E p).continuous.inner continuous_const)
    exact hcont.continuousAt.tendsto.comp hlim_X

theorem isFracInftySubsolOn_tfae (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) :
    List.TFAE
      [ IsFracInftySubsolOn Ω β F u,
        UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
          TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
          F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀),
        UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ →
          TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
          F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀),
        UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
          (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x₀ →
          F x₀ (u x₀) p ≤ fracInftyUpperJet β p X ] := by
  tfae_have 1 → 3 := fun ⟨husc, hsub⟩ ↦
    ⟨husc, fun x₀ hx₀ φ hφ ht ↦ hsub x₀ hx₀ φ (hφ.contDiffAt.of_le (by simp)) ht⟩
  tfae_have 3 → 4 := fun ⟨husc, hsub⟩ ↦ ⟨husc, fun x₀ hx₀ p X hq ↦ by
    have hseq : ∀ n : ℕ, F x₀ (u x₀) p ≤
        fracInftyUpperJet β p (X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) := fun n ↦ by
      obtain ⟨hcd, hst, hgrad, hhess⟩ :=
        TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq
          (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have hres := hsub x₀ hx₀ _ hcd hst; rwa [hgrad, hhess] at hres
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_fracInftyUpperJet_add_inv_smul_id β p X) (.of_forall hseq)⟩
  tfae_have 4 → 2 := fun ⟨husc, hsub⟩ ↦ ⟨husc, fun x₀ hx₀ φ hφ ht ↦
    hsub x₀ hx₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht)⟩
  tfae_have 2 → 1 := fun ⟨husc, hsub⟩ ↦ isFracInftySubsolOn_iff.mpr
    ⟨husc, fun x₀ hx₀ φ hφ ht ↦ hsub x₀ hx₀ φ hφ ht.touchesFromAboveOn⟩
  tfae_finish

theorem isFracInftySupersolOn_tfae (Ω : Set E) (β : ℝ) (F : E → ℝ → E → ℝ) (u : E → ℝ) :
    List.TFAE
      [ IsFracInftySupersolOn Ω β F u,
        LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
          TauCeti.PDE.TouchesFromBelowOn Ω u φ x₀ →
          fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ F x₀ (u x₀) (∇ φ x₀),
        LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ →
          TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
          fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ F x₀ (u x₀) (∇ φ x₀),
        LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
          (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x₀ →
          fracInftyLowerJet β p X ≤ F x₀ (u x₀) p ] := by
  have htfae := isFracInftySubsolOn_tfae Ω β (fun x r p ↦ -F x (-r) (-p)) (-u)
  tfae_have 1 → 3 := fun h ↦ by
    have h' : UpperSemicontinuousOn (-u) Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ →
        TauCeti.PDE.StrictTouchesFromAboveOn Ω (-u) φ x₀ →
        -F x₀ (-((-u) x₀)) (-∇ φ x₀) ≤
          fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) :=
      (htfae.out 1 3).mp (isFracInftySupersolOn_iff_neg.mp h)
    refine ⟨upperSemicontinuousOn_neg_iff.mp h'.1, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
    have hres := h'.2 x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp ht)
    rw [TauCeti.gradient_neg, hessianOperator_neg, fracInftyUpperJet_neg_neg] at hres
    simp only [Pi.neg_apply, neg_neg] at hres; linarith
  tfae_have 3 → 4 := fun ⟨hlsc, hsup⟩ ↦ by
    have hsub : UpperSemicontinuousOn (-u) Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ →
        TauCeti.PDE.StrictTouchesFromAboveOn Ω (-u) φ x₀ →
        -F x₀ (-((-u) x₀)) (-∇ φ x₀) ≤
          fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
      refine ⟨upperSemicontinuousOn_neg_iff.mpr hlsc, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
      have ht' : TauCeti.PDE.StrictTouchesFromBelowOn Ω u (-φ) x₀ := by
        rw [TauCeti.PDE.strictTouchesFromBelowOn_iff_neg, neg_neg]; exact ht
      have hres := hsup x₀ hx₀ (-φ) hφ.neg ht'
      rw [TauCeti.gradient_neg, hessianOperator_neg, fracInftyLowerJet_neg_neg] at hres
      simp only [Pi.neg_apply, neg_neg]; linarith
    have h4 : UpperSemicontinuousOn (-u) Ω ∧ ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
        (p, X) ∈ TauCeti.PDE.upperSemijet Ω (-u) x₀ →
        -F x₀ (-((-u) x₀)) (-p) ≤ fracInftyUpperJet β p X := (htfae.out 3 4).mp hsub
    refine ⟨hlsc, fun x₀ hx₀ p X hq ↦ ?_⟩
    have hres := h4.2 x₀ hx₀ (-p) (-X) (TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hq)
    rw [fracInftyUpperJet_neg_neg] at hres; simp only [Pi.neg_apply, neg_neg] at hres; linarith
  tfae_have 4 → 2 := fun ⟨hlsc, hsup⟩ ↦ ⟨hlsc, fun x₀ hx₀ φ hφ ht ↦
    hsup x₀ hx₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)
      (TauCeti.PDE.mem_lowerSemijet_of_touchesFromBelowOn hφ ht)⟩
  tfae_have 2 → 1 := fun ⟨hlsc, hsup⟩ ↦ isFracInftySupersolOn_iff.mpr
    ⟨hlsc, fun x₀ hx₀ φ hφ ht ↦ hsup x₀ hx₀ φ hφ ht.touchesFromBelowOn⟩
  tfae_finish

theorem isFracInftySubsolOn_iff_upperSemijet {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} :
    IsFracInftySubsolOn Ω β F u ↔
      UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
        (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x₀ → F x₀ (u x₀) p ≤ fracInftyUpperJet β p X :=
  (isFracInftySubsolOn_tfae Ω β F u).out 1 4

theorem isFracInftySupersolOn_iff_lowerSemijet {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} :
    IsFracInftySupersolOn Ω β F u ↔
      LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
        (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x₀ → fracInftyLowerJet β p X ≤ F x₀ (u x₀) p :=
  (isFracInftySupersolOn_tfae Ω β F u).out 1 4

theorem isFracInftySubsolOn_iff_closedUpperSemijet {Ω : Set E} {β : ℝ} (hβ : β ≤ 2)
    {F : E → ℝ → E → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : E → ℝ} :
    IsFracInftySubsolOn Ω β F u ↔
      UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
        (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x₀ →
        F x₀ (u x₀) p ≤ fracInftyUpperJet β p X := by
  rw [isFracInftySubsolOn_iff_upperSemijet]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ p X hq ↦ ?_, fun h x₀ hx₀ p X hq ↦
    h x₀ hx₀ p X (TauCeti.PDE.upperSemijet_subset_closedUpperSemijet Ω u x₀ hq)⟩
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at hq
  rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
  have hxs_Ω : ∀ k, xs k ∈ Ω := fun k ↦ (TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)).1
  have hlim_F : Tendsto (fun k ↦ F (xs k) (u (xs k)) (ps k)) atTop (𝓝 (F x₀ (u x₀) p)) :=
    (hF (x₀, u x₀, p) ⟨hx₀, mem_univ _, mem_univ _⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hxs.prodMk_nhds (hus.prodMk_nhds hps))
        (.of_forall fun k ↦ ⟨hxs_Ω k, mem_univ _, mem_univ _⟩))
  rcases eq_or_lt_of_le hβ with rfl | hβ_lt
  · by_cases hp : p = 0
    · subst hp
      have hseq : ∀ k : ℕ, F (xs k) (u (xs k)) (ps k) ≤ maxRayleigh (Xs k) := fun k ↦
        (h (xs k) (hxs_Ω k) (ps k) (Xs k) (hmem k)).trans
          (fracInftyUpperJet_two_le_maxRayleigh (ps k) (Xs k))
      simpa using le_of_tendsto_of_tendsto hlim_F
        (continuous_maxRayleigh.continuousAt.tendsto.comp hXs) (.of_forall hseq)
    · have hev_ne : ∀ᶠ k in atTop, ps k ≠ 0 := hps.eventually (isOpen_ne.mem_nhds hp)
      have hseq : ∀ᶠ k in atTop, F (xs k) (u (xs k)) (ps k) ≤ fracInftyJet 2 (ps k) (Xs k) :=
        hev_ne.mono fun k hk ↦ by
          simpa [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero 2 hk] using
            h (xs k) (hxs_Ω k) (ps k) (Xs k) (hmem k)
      have hlim_J : Tendsto (fun k ↦ fracInftyJet 2 (ps k) (Xs k)) atTop
          (𝓝 (fracInftyJet 2 p X)) :=
        (continuousOn_fracInftyJet_ne_zero 2 (p, X) hp).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hps.prodMk_nhds hXs) hev_ne)
      rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero 2 hp]
      exact le_of_tendsto_of_tendsto hlim_F hlim_J hseq
  · have hseq : ∀ k : ℕ, F (xs k) (u (xs k)) (ps k) ≤ fracInftyJet β (ps k) (Xs k) := fun k ↦ by
      simpa [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ_lt.ne] using
        h (xs k) (hxs_Ω k) (ps k) (Xs k) (hmem k)
    rw [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ_lt.ne]
    exact le_of_tendsto_of_tendsto hlim_F
      ((continuous_fracInftyJet_of_lt hβ_lt).continuousAt.tendsto.comp (hps.prodMk_nhds hXs))
      (.of_forall hseq)

theorem isFracInftySupersolOn_iff_closedLowerSemijet {Ω : Set E} {β : ℝ}
    (hβ : β ≤ 2) {F : E → ℝ → E → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : E → ℝ} :
    IsFracInftySupersolOn Ω β F u ↔
      LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E),
        (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x₀ →
        fracInftyLowerJet β p X ≤ F x₀ (u x₀) p := by
  have hF_neg : ContinuousOn (fun q : E × ℝ × E ↦ -F q.1 (-q.2.1) (-q.2.2))
      (Ω ×ˢ Set.univ ×ˢ Set.univ) := by
    have hcont : Continuous (fun q : E × ℝ × E ↦ (q.1, -q.2.1, -q.2.2)) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).neg.prodMk (continuous_snd.comp continuous_snd).neg)
    exact (hF.comp hcont.continuousOn fun ⟨_, _, _⟩ hq ↦ ⟨hq.1, mem_univ _, mem_univ _⟩).neg
  rw [isFracInftySupersolOn_iff_neg, isFracInftySubsolOn_iff_closedUpperSemijet hβ hF_neg,
    upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ p X hq ↦ ?_, fun h x₀ hx₀ p X hq ↦ ?_⟩
  · have hres := h x₀ hx₀ (-p) (-X)
      (TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hq)
    rw [fracInftyUpperJet_neg_neg] at hres; simp only [Pi.neg_apply, neg_neg] at hres; linarith
  · rw [← neg_neg p, ← neg_neg X,
      ← TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at hq
    have hres := h x₀ hx₀ (-p) (-X) hq; rw [fracInftyLowerJet_neg_neg] at hres
    simp only [Pi.neg_apply, neg_neg]; linarith

theorem isFracInftySubsolOn_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω) {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hclass : ∀ x ∈ Ω,
      F x (u x) (∇ u x) ≤ fracInftyUpperJet β (∇ u x) (TauCeti.hessianOperator u x)) :
    IsFracInftySubsolOn Ω β F u := by
  refine isFracInftySubsolOn_iff.mpr
    ⟨hu.continuousOn.upperSemicontinuousOn, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet
    hΩ (hu.contDiffAt (hΩ.mem_nhds hx₀))
    (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht.touchesFromAboveOn)
  rw [hgrad]
  refine (hclass x₀ hx₀).trans (fracInftyUpperJet_mono β (∇ u x₀) fun v ↦ ?_)
  simpa only [real_inner_comm] using hhess v

theorem isFracInftySupersolOn_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω) {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hclass : ∀ x ∈ Ω,
      fracInftyLowerJet β (∇ u x) (TauCeti.hessianOperator u x) ≤ F x (u x) (∇ u x)) :
    IsFracInftySupersolOn Ω β F u := by
  rw [isFracInftySupersolOn_iff_neg]
  refine isFracInftySubsolOn_of_contDiffOn hΩ hu.neg fun x hx ↦ ?_
  rw [TauCeti.gradient_neg, hessianOperator_neg, fracInftyUpperJet_neg_neg]
  simpa using neg_le_neg (hclass x hx)

theorem isFracInftySolOn_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω) {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hsub : ∀ x ∈ Ω,
      F x (u x) (∇ u x) ≤ fracInftyUpperJet β (∇ u x) (TauCeti.hessianOperator u x))
    (hsup : ∀ x ∈ Ω,
      fracInftyLowerJet β (∇ u x) (TauCeti.hessianOperator u x) ≤ F x (u x) (∇ u x)) :
    IsFracInftySolOn Ω β F u :=
  ⟨isFracInftySubsolOn_of_contDiffOn hΩ hu hsub, isFracInftySupersolOn_of_contDiffOn hΩ hu hsup⟩

theorem isFracInftySubsolOn_iff_classical {Ω : Set E} (hΩ : IsOpen Ω) {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsFracInftySubsolOn Ω β F u ↔ ∀ x ∈ Ω,
      F x (u x) (∇ u x) ≤ fracInftyUpperJet β (∇ u x) (TauCeti.hessianOperator u x) := by
  refine ⟨fun hsub x hx ↦ ?_, isFracInftySubsolOn_of_contDiffOn hΩ hu⟩
  have hns : UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
      F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) :=
    ((isFracInftySubsolOn_tfae Ω β F u).out 1 2).mp hsub
  exact hns.2 x hx u (hu.contDiffAt (hΩ.mem_nhds hx))
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx, rfl, .of_forall fun _ ↦ le_rfl⟩)

theorem isFracInftySupersolOn_iff_classical {Ω : Set E} (hΩ : IsOpen Ω) {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsFracInftySupersolOn Ω β F u ↔ ∀ x ∈ Ω,
      fracInftyLowerJet β (∇ u x) (TauCeti.hessianOperator u x) ≤ F x (u x) (∇ u x) := by
  have h := isFracInftySubsolOn_iff_classical hΩ (β := β) (F := fun x r p ↦ -F x (-r) (-p)) hu.neg
  change IsFracInftySubsolOn Ω β (fun x r p ↦ -F x (-r) (-p)) (-u) ↔ _ at h
  rw [← isFracInftySupersolOn_iff_neg] at h
  refine h.trans (forall₂_congr fun x _ ↦ ?_)
  change -F x (-(-u) x) (-∇ (-u) x) ≤
      fracInftyUpperJet β (∇ (-u) x) (TauCeti.hessianOperator (-u) x) ↔ _
  rw [TauCeti.gradient_neg, hessianOperator_neg, fracInftyUpperJet_neg_neg]
  simp only [Pi.neg_apply, neg_neg, neg_le_neg_iff]

end ViscositySolutions

/-! ### Section 5: $\mathcal{O}(n)$ and Affine Isometry Invariance -/

section IsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma fderiv_comp_add_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : E → G) (c x : E) : fderiv ℝ (fun y ↦ u (y + c)) x = fderiv ℝ u (x + c) := by
  have hadd : HasFDerivAt (fun y : E ↦ y + c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const c
  have hsub : HasFDerivAt (fun y : E ↦ y - c) (ContinuousLinearMap.id ℝ E) (x + c) :=
    (hasFDerivAt_id (x + c)).sub_const c
  by_cases hu : DifferentiableAt ℝ u (x + c)
  · simpa [Function.comp_def] using (hu.hasFDerivAt.comp x hadd).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ u (y + c)) x := fun hdiff ↦ by
      have hsub' : DifferentiableAt ℝ (fun y : E ↦ y - c) (x + c) := hsub.differentiableAt
      have hdiff' : DifferentiableAt ℝ (fun y ↦ u (y + c)) ((fun y : E ↦ y - c) (x + c)) := by
        simpa using hdiff
      have hcomp := hdiff'.comp (x + c) hsub'
      have heq : ((fun y ↦ u (y + c)) ∘ fun y : E ↦ y - c) = u := by ext y; simp
      rw [heq] at hcomp; exact hu hcomp
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hu]

theorem gradient_comp_add_right (u : E → ℝ) (c x : E) :
    ∇ (fun y ↦ u (y + c)) x = ∇ u (x + c) := by simp only [gradient, fderiv_comp_add_right]

theorem hessianOperator_comp_add_right (u : E → ℝ) (c x : E) :
    TauCeti.hessianOperator (fun y ↦ u (y + c)) x = TauCeti.hessianOperator u (x + c) := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun y ↦ u (y + c)) = fun y ↦ ∇ u (y + c) from funext (gradient_comp_add_right u c),
    fderiv_comp_add_right]

theorem fracInftyLaplacian_comp_add_right (β : ℝ) (u : E → ℝ) (c x : E) :
    fracInftyLaplacian β (fun y ↦ u (y + c)) x = fracInftyLaplacian β u (x + c) := by
  rw [fracInftyLaplacian_def, fracInftyLaplacian_def, gradient_comp_add_right,
    hessianOperator_comp_add_right]

theorem gradient_comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) (x : E) :
    ∇ (u ∘ O) x = O.symm (∇ u (O x)) := TauCeti.gradient_comp_linearIsometryEquiv_right O u x

theorem norm_gradient_comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) (x : E) :
    ‖∇ (u ∘ O) x‖ = ‖∇ u (O x)‖ := by
  rw [gradient_comp_linearIsometryEquiv, LinearIsometryEquiv.norm_map]

theorem hessianOperator_comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) (x : E) :
    TauCeti.hessianOperator (u ∘ O) x =
      (O.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
        ((TauCeti.hessianOperator u (O x)).comp (O.toContinuousLinearEquiv : E →L[ℝ] E)) := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hgrad : ∇ (u ∘ O) = (O.symm.toContinuousLinearEquiv : E ≃L[ℝ] E) ∘
      (∇ u ∘ (O.toContinuousLinearEquiv : E ≃L[ℝ] E)) :=
    funext (gradient_comp_linearIsometryEquiv O u)
  rw [hgrad, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]; rfl

theorem infinityLaplacian_comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) (u : E → ℝ) (x : E) :
    TauCeti.PDE.infinityLaplacian (u ∘ O) x = TauCeti.PDE.infinityLaplacian u (O x) := by
  rw [TauCeti.PDE.infinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
    gradient_comp_linearIsometryEquiv, hessianOperator_comp_linearIsometryEquiv]
  simp [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.inner_map_eq_flip]

theorem fracInftyLaplacian_comp_linearIsometryEquiv (β : ℝ) (O : E ≃ₗᵢ[ℝ] E) (u : E → ℝ)
    (x : E) : fracInftyLaplacian β (u ∘ O) x = fracInftyLaplacian β u (O x) := by
  rw [fracInftyLaplacian_def, fracInftyLaplacian_def, gradient_comp_linearIsometryEquiv,
    hessianOperator_comp_linearIsometryEquiv, fracInftyJet_conj_linearIsometryEquiv]

omit [CompleteSpace E] in
private lemma affineIsometryEquiv_eq_linear_add (A : E ≃ᵃⁱ[ℝ] E) (x : E) :
    A x = A.linearIsometryEquiv x + A 0 := by
  have h := A.toAffineMap.map_vadd 0 x; simpa [vadd_eq_add] using h

theorem gradient_comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) (u : E → ℝ) (x : E) :
    ∇ (u ∘ A) x = A.linearIsometryEquiv.symm (∇ u (A x)) := by
  have hfun : u ∘ A = (fun y ↦ u (y + A 0)) ∘ A.linearIsometryEquiv := by
    ext y; rw [Function.comp_apply, Function.comp_apply, affineIsometryEquiv_eq_linear_add]
  rw [hfun, gradient_comp_linearIsometryEquiv, gradient_comp_add_right,
    ← affineIsometryEquiv_eq_linear_add]

theorem norm_gradient_comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) (u : E → ℝ) (x : E) :
    ‖∇ (u ∘ A) x‖ = ‖∇ u (A x)‖ := by
  rw [gradient_comp_affineIsometryEquiv, LinearIsometryEquiv.norm_map]

theorem hessianOperator_comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) (u : E → ℝ) (x : E) :
    TauCeti.hessianOperator (u ∘ A) x =
      (A.linearIsometryEquiv.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
        ((TauCeti.hessianOperator u (A x)).comp
          (A.linearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E)) := by
  have hfun : u ∘ A = (fun y ↦ u (y + A 0)) ∘ A.linearIsometryEquiv := by
    ext y; rw [Function.comp_apply, Function.comp_apply, affineIsometryEquiv_eq_linear_add]
  rw [hfun, hessianOperator_comp_linearIsometryEquiv, hessianOperator_comp_add_right,
    ← affineIsometryEquiv_eq_linear_add]

theorem infinityLaplacian_comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) (u : E → ℝ) (x : E) :
    TauCeti.PDE.infinityLaplacian (u ∘ A) x = TauCeti.PDE.infinityLaplacian u (A x) := by
  rw [TauCeti.PDE.infinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
    gradient_comp_affineIsometryEquiv, hessianOperator_comp_affineIsometryEquiv]
  simp [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.inner_map_eq_flip]

theorem fracInftyLaplacian_comp_affineIsometryEquiv (β : ℝ) (A : E ≃ᵃⁱ[ℝ] E) (u : E → ℝ)
    (x : E) : fracInftyLaplacian β (u ∘ A) x = fracInftyLaplacian β u (A x) := by
  rw [fracInftyLaplacian_def, fracInftyLaplacian_def, gradient_comp_affineIsometryEquiv,
    hessianOperator_comp_affineIsometryEquiv, fracInftyJet_conj_linearIsometryEquiv]

omit [CompleteSpace E] in
private lemma contDiff_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) : ContDiff ℝ ⊤ (fun x : E ↦ A x) := by
  rw [show (fun x : E ↦ A x) = fun x ↦ A.linearIsometryEquiv x + A 0 from
    funext (affineIsometryEquiv_eq_linear_add A)]
  exact A.linearIsometryEquiv.contDiff.add contDiff_const

omit [CompleteSpace E] in
private lemma strictTouchesFromAboveOn_comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) {Ω : Set E}
    {u φ : E → ℝ} {x₀ : E} (ht : TauCeti.PDE.StrictTouchesFromAboveOn Ω (u ∘ A) φ x₀) :
    TauCeti.PDE.StrictTouchesFromAboveOn (A '' Ω) u (φ ∘ A.symm) (A x₀) := by
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht ⊢
  refine ⟨mem_image_of_mem A ht.1, by simpa using ht.2.1, ?_⟩
  have hcont : Tendsto (fun y : E ↦ A.symm y) (𝓝 (A x₀)) (𝓝 x₀) := by
    have hc : ContinuousAt (fun y : E ↦ A.symm y) (A x₀) := A.symm.isometry.continuous.continuousAt
    simpa [AffineIsometryEquiv.symm_apply_apply] using hc.tendsto
  have hnhds : Tendsto (fun y : E ↦ A.symm y) (𝓝[A '' Ω] A x₀) (𝓝[Ω] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy; rcases hy with ⟨z, hz, rfl⟩; simpa using hz
  filter_upwards [hnhds.eventually ht.2.2, self_mem_nhdsWithin] with y hy_ev _ hy_ne
  exact by simpa using hy_ev fun heq ↦ hy_ne (by simpa using congrArg A heq)

theorem IsFracInftySubsolOn.comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : IsFracInftySubsolOn (A '' Ω) β F u) :
    IsFracInftySubsolOn Ω β (fun x r p ↦ F (A x) r (A.linearIsometryEquiv p)) (u ∘ A) := by
  rw [isFracInftySubsolOn_iff] at hu ⊢
  refine ⟨hu.1.comp A.isometry.continuous.continuousOn (mapsTo_image A Ω), fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  have hψ : ContDiffAt ℝ 2 (φ ∘ A.symm) (A x₀) :=
    (by simpa using hφ : ContDiffAt ℝ 2 φ (A.symm (A x₀))).comp (A x₀)
      ((contDiff_affineIsometryEquiv A.symm).contDiffAt.of_le (by simp))
  have hres := hu.2 (A x₀) (mem_image_of_mem A hx₀) (φ ∘ A.symm) hψ
    (strictTouchesFromAboveOn_comp_affineIsometryEquiv A ht)
  have hcomp : (φ ∘ A.symm) ∘ A = φ := by ext y; simp
  have hgrad : ∇ φ x₀ = A.linearIsometryEquiv.symm (∇ (φ ∘ A.symm) (A x₀)) := by
    simpa [hcomp] using gradient_comp_affineIsometryEquiv A (φ ∘ A.symm) x₀
  have hhess : TauCeti.hessianOperator φ x₀ =
      (A.linearIsometryEquiv.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp
        ((TauCeti.hessianOperator (φ ∘ A.symm) (A x₀)).comp
          (A.linearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E)) := by
    simpa [hcomp] using hessianOperator_comp_affineIsometryEquiv A (φ ∘ A.symm) x₀
  have hgrad' : ∇ (φ ∘ A.symm) (A x₀) = A.linearIsometryEquiv (∇ φ x₀) := by
    rw [hgrad, LinearIsometryEquiv.apply_symm_apply]
  rw [hgrad, hhess, fracInftyUpperJet_conj_linearIsometryEquiv]
  simpa [Function.comp_apply, hgrad'] using hres

theorem IsFracInftySupersolOn.comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : IsFracInftySupersolOn (A '' Ω) β F u) :
    IsFracInftySupersolOn Ω β (fun x r p ↦ F (A x) r (A.linearIsometryEquiv p)) (u ∘ A) := by
  rw [isFracInftySupersolOn_iff_neg, show -(u ∘ A) = (-u) ∘ A from rfl]
  rw [isFracInftySupersolOn_iff_neg] at hu; simpa [map_neg] using hu.comp_affineIsometryEquiv A

theorem IsFracInftySolOn.comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : IsFracInftySolOn (A '' Ω) β F u) :
    IsFracInftySolOn Ω β (fun x r p ↦ F (A x) r (A.linearIsometryEquiv p)) (u ∘ A) :=
  ⟨hu.1.comp_affineIsometryEquiv A, hu.2.comp_affineIsometryEquiv A⟩

theorem IsFracInftySubsolOn.comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : IsFracInftySubsolOn (O '' Ω) β F u) :
    IsFracInftySubsolOn Ω β (fun x r p ↦ F (O x) r (O p)) (u ∘ O) := by
  simpa using hu.comp_affineIsometryEquiv O.toAffineIsometryEquiv

theorem IsFracInftySupersolOn.comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : IsFracInftySupersolOn (O '' Ω) β F u) :
    IsFracInftySupersolOn Ω β (fun x r p ↦ F (O x) r (O p)) (u ∘ O) := by
  simpa using hu.comp_affineIsometryEquiv O.toAffineIsometryEquiv

theorem IsFracInftySolOn.comp_linearIsometryEquiv (O : E ≃ₗᵢ[ℝ] E) {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu : IsFracInftySolOn (O '' Ω) β F u) :
    IsFracInftySolOn Ω β (fun x r p ↦ F (O x) r (O p)) (u ∘ O) :=
  ⟨hu.1.comp_linearIsometryEquiv O, hu.2.comp_linearIsometryEquiv O⟩

theorem IsDirichletSolOn.comp_affineIsometryEquiv (A : E ≃ᵃⁱ[ℝ] E) {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {g u : E → ℝ} (hu : IsDirichletSolOn (A '' Ω) β F g u) :
    IsDirichletSolOn Ω β (fun x r p ↦ F (A x) r (A.linearIsometryEquiv p)) (g ∘ A) (u ∘ A) := by
  have hcl : MapsTo A (closure Ω) (closure (A '' Ω)) :=
    fun x hx ↦ image_closure_subset_closure_image A.isometry.continuous (mem_image_of_mem A hx)
  have hfr : ∀ x ∈ frontier Ω, A x ∈ frontier (A '' Ω) := fun x hx ↦
    A.toHomeomorph.image_frontier Ω ▸ mem_image_of_mem A hx
  refine ⟨⟨hu.1.1.comp A.isometry.continuous.continuousOn hcl,
      fun x hx ↦ hu.1.2.1 (A x) (hfr x hx), hu.1.2.2.comp_affineIsometryEquiv A⟩,
    ⟨hu.2.1.comp A.isometry.continuous.continuousOn hcl,
      fun x hx ↦ hu.2.2.1 (A x) (hfr x hx), hu.2.2.2.comp_affineIsometryEquiv A⟩⟩

section OrthogonalGroupEuclidean

theorem fracInftyLaplacian_comp_orthogonalGroup {n : ℕ} (β : ℝ)
    (O : Matrix.orthogonalGroup (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fracInftyLaplacian β (u ∘ Matrix.UnitaryGroup.toLinearIsometryEquiv O) x =
      fracInftyLaplacian β u (Matrix.UnitaryGroup.toLinearIsometryEquiv O x) :=
  fracInftyLaplacian_comp_linearIsometryEquiv β
    (Matrix.UnitaryGroup.toLinearIsometryEquiv O) u x

end OrthogonalGroupEuclidean

end IsometryInvariance

end Papers.arxiv_2511_16116

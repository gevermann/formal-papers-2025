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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2511_16116.RegularityComparison

import PaperLib.Topology.Semicontinuity.Envelope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Perron Existence, Uniqueness, and Viscosity Stability

This module formalizes Perron existence and uniqueness, the non-monotonicity uniqueness
counterexample, and viscosity stability from Section 3 (`\label{sec: 3}`) of Khuu–Huynh–Vo
(`arXiv:2511.16116v1`, lines 1316–1453) under standard Lean axioms:

1. **Viscosity lattice operations and radial barriers** (`IsFracInftySubsolOn.max`,
   `IsFracInftySupersolOn.min`): stability of interior viscosity subsolutions and supersolutions
   under binary `max` and `min`, semicontinuity of $C^2$ fractional $\infty$-Laplacian jets, and
   singular-tip radial barriers $\|x - z_0\|^{1/2}$ (`\label{proof:barr2}`–`\label{proof:barr4}`).
2. **Perron existence, uniqueness, and non-monotonicity counterexample** (`perron_existence`,
   `perron_existence_c1Domain`, `perron_existence_uniqueness`,
   `perron_existence_uniqueness_c1Domain`, `perron_uniqueness_fails_of_nonmonotone_f`):
   sandwiched Perron existence $0 \le \underline{u} \le u \le \overline{u}$ without monotonicity on
   $f$, uniqueness under $\lambda > 0$ and strict monotonicity of $u \mapsto f(\|x\|, u)$ on
   $[0, \infty)$, and a 1D Helmholtz counterexample when $u \mapsto f(\|x\|, u)$ decreases.
3. **Interior viscosity stability (`stability_subsol_lsc`, `stability_supersol_usc`)**:
   Crandall–Lions interior stability under locally uniform convergence; global equicontinuity
   and Dirichlet stability (`stability_dirichlet`, `stability_dirichlet_c1Domain`,
   `witness_perron_stability_euclideanPlane`) live in
   `Papers.«arxiv-2511.16116».DirichletStability`.

## Main declarations

* `IsFracInftySubsolOn.max`, `IsFracInftySupersolOn.min`
* `perron_existence`, `perron_existence_c1Domain`, `perron_existence_uniqueness`,
  `perron_existence_uniqueness_c1Domain`, `perron_uniqueness_fails_of_nonmonotone_f`
* `stability_subsol_lsc`, `stability_supersol_usc`

## Source correspondence

* `\label{theo:sandwich}`, `\label{barrel-method}`, `\label{proof:barr1}`–`\label{proof:barr4}`
  (`arXiv:2511.16116v1`, lines 1317–1430): `IsFracInftySubsolOn.max`, `IsFracInftySupersolOn.min`,
  `perron_existence`, `perron_existence_c1Domain`, `perron_existence_uniqueness`,
  `perron_existence_uniqueness_c1Domain`, `perron_uniqueness_fails_of_nonmonotone_f`.
* `\label{lem_Stab}` (`arXiv:2511.16116v1`, lines 1432–1452): `stability_subsol_lsc`,
  `stability_supersol_usc` (with Dirichlet compactness and Formalization Note 5 in
  `DirichletStability`).

## Formalization notes

In `\label{theo:sandwich}` (lines 1317–1332 of `arXiv:2511.16116v1`), uniqueness of the enclosed
Dirichlet viscosity solution $0 \le \underline{u} \le u \le \overline{u}$ is stated for any
continuous $f$ without assuming strict monotonicity of $u \mapsto f(|x|, u)$ or $\lambda > 0$.
Existence holds unconditionally (`perron_existence`, `perron_existence_c1Domain`), and uniqueness
holds when $\lambda > 0$ and $u \mapsto f(|x|, u)$ is strictly increasing on $[0, \infty)$
(`perron_existence_uniqueness`, `perron_existence_uniqueness_c1Domain`). Without monotonicity,
`perron_uniqueness_fails_of_nonmonotone_f` exhibits distinct smooth solutions $u_1 \equiv 0$ and
$u_2(x) = \cos(\pi x_0 / 2)$ on $\Omega = (-1, 1)$ for $\beta = 2$, $c = 0$, $\lambda = 1$,
$f(|x|, u) = -(\pi^2 / 4) u$, $h \equiv 0$, $g \equiv 0$, $\underline{u} \equiv 0$, and
$\overline{u}(x) = 2 \cos(\pi x_0 / 2)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_16116

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

/-! ### Section 1: Viscosity Lattice Operations, Jet Semicontinuity, and Radial Barriers -/

section LatticeAndBarriers

private lemma lowerSemicontinuousOn_congr {X : Type*} [TopologicalSpace X] {s : Set X}
    {u v : X → ℝ} (hu : LowerSemicontinuousOn u s) (huv : EqOn u v s) :
    LowerSemicontinuousOn v s := fun x hx y hy ↦ by
  have hy' : y < u x := by simpa [huv hx] using hy
  filter_upwards [hu x hx y hy', self_mem_nhdsWithin] with z hzu hzs
  simpa [huv hzs] using hzu

section CompleteInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise maximum of two interior viscosity subsolutions on `Ω` is a viscosity subsolution. -/
theorem IsFracInftySubsolOn.max {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u₁ u₂ : E → ℝ}
    (hu₁ : IsFracInftySubsolOn Ω β F u₁) (hu₂ : IsFracInftySubsolOn Ω β F u₂) :
    IsFracInftySubsolOn Ω β F (fun x ↦ Max.max (u₁ x) (u₂ x)) := by
  rw [isFracInftySubsolOn_iff] at hu₁ hu₂ ⊢
  refine ⟨hu₁.1.sup hu₂.1, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht
  rcases le_total (u₂ x₀) (u₁ x₀) with hle | hle
  · rw [max_eq_left hle] at ht ⊢
    exact hu₁.2 x₀ hx₀ φ hφ (TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
      ⟨hx₀, ht.2.1, ht.2.2.mono fun y hy hne ↦ (le_max_left _ _).trans_lt (hy hne)⟩)
  · rw [max_eq_right hle] at ht ⊢
    exact hu₂.2 x₀ hx₀ φ hφ (TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr
      ⟨hx₀, ht.2.1, ht.2.2.mono fun y hy hne ↦ (le_max_right _ _).trans_lt (hy hne)⟩)

/-- Pointwise minimum of two interior viscosity supersolutions on `Ω` is a viscosity
supersolution. -/
theorem IsFracInftySupersolOn.min {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u₁ u₂ : E → ℝ}
    (hu₁ : IsFracInftySupersolOn Ω β F u₁) (hu₂ : IsFracInftySupersolOn Ω β F u₂) :
    IsFracInftySupersolOn Ω β F (fun x ↦ Min.min (u₁ x) (u₂ x)) := by
  rw [isFracInftySupersolOn_iff] at hu₁ hu₂ ⊢
  refine ⟨hu₁.1.inf hu₂.1, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at ht
  rcases le_total (u₁ x₀) (u₂ x₀) with hle | hle
  · rw [min_eq_left hle] at ht ⊢
    exact hu₁.2 x₀ hx₀ φ hφ (TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr
      ⟨hx₀, ht.2.1, ht.2.2.mono fun y hy hne ↦ (hy hne).trans_le (min_le_left _ _)⟩)
  · rw [min_eq_right hle] at ht ⊢
    exact hu₂.2 x₀ hx₀ φ hφ (TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr
      ⟨hx₀, ht.2.1, ht.2.2.mono fun y hy hne ↦ (hy hne).trans_le (min_le_right _ _)⟩)

omit [CompleteSpace E] in
private lemma fracInftyLowerJet_le_fracInftyUpperJet (β : ℝ) (p : E) (X : E →L[ℝ] E) :
    fracInftyLowerJet β p X ≤ fracInftyUpperJet β p X := by
  by_cases hcase : β = 2 ∧ p = 0
  · rw [(fracInftyLowerJet_def β p X).1 hcase, (fracInftyUpperJet_def β p X).1 hcase]
    by_cases hE : Nontrivial E
    · exact minRayleigh_le_maxRayleigh X
    · rw [not_nontrivial_iff_subsingleton] at hE
      have hX0 : X = 0 := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
      simp [hX0]
  · rw [(fracInftyLowerJet_def β p X).2 hcase, (fracInftyUpperJet_def β p X).2 hcase]

private lemma continuousAt_grad_and_hessian {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) :
    ContinuousAt (∇ φ) x₀ ∧ ContinuousAt (TauCeti.hessianOperator φ) x₀ := by
  have hcd_grad : ContDiffAt ℝ 1 (∇ φ) x₀ :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x₀
      (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hcd_hess : ContDiffAt ℝ 0 (TauCeti.hessianOperator φ) x₀ := by
    rw [show TauCeti.hessianOperator φ = fderiv ℝ (∇ φ) from
      funext fun y ↦ (TauCeti.fderiv_gradient (f := φ) (x := y)).symm]
    exact hcd_grad.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  exact ⟨hcd_grad.continuousAt, hcd_hess.continuousAt⟩

private lemma eventually_fracInftyUpperJet_lt {β : ℝ} (hβ2 : β ≤ 2) {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) {c : ℝ}
    (hlt : fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) < c) :
    ∀ᶠ x in 𝓝 x₀, fracInftyUpperJet β (∇ φ x) (TauCeti.hessianOperator φ x) < c := by
  obtain ⟨hg, hh⟩ := continuousAt_grad_and_hessian hφ
  have hpair : ContinuousAt (fun x ↦ (∇ φ x, TauCeti.hessianOperator φ x)) x₀ := hg.prodMk hh
  rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt
  · by_cases hp0 : ∇ φ x₀ = 0
    · rw [hp0, fracInftyUpperJet_two_zero] at hlt
      filter_upwards [(continuous_maxRayleigh.continuousAt.comp hh).eventually (Iio_mem_nhds hlt)]
        with x hx using (fracInftyUpperJet_two_le_maxRayleigh _ _).trans_lt hx
    · rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero 2 hp0] at hlt
      have hjet : ContinuousAt (fun x ↦ fracInftyJet 2 (∇ φ x) (TauCeti.hessianOperator φ x)) x₀ :=
        ((continuousOn_fracInftyJet_ne_zero 2).continuousAt
          (isOpen_ne.preimage continuous_fst |>.mem_nhds hp0)).comp hpair
      filter_upwards [hg.eventually (isOpen_ne.mem_nhds hp0), hjet.eventually (Iio_mem_nhds hlt)]
        with x hx_ne hx_lt
      rwa [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero 2 hx_ne]
  · simp_rw [fracInftyUpperJet_eq_fracInftyJet_of_ne hβ_lt.ne] at hlt ⊢
    exact ((continuous_fracInftyJet_of_lt hβ_lt).continuousAt.comp hpair).eventually
      (Iio_mem_nhds hlt)

private lemma eventually_lt_fracInftyLowerJet {β : ℝ} (hβ2 : β ≤ 2) {φ : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) {c : ℝ}
    (hlt : c < fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀)) :
    ∀ᶠ x in 𝓝 x₀, c < fracInftyLowerJet β (∇ φ x) (TauCeti.hessianOperator φ x) := by
  have hhess_neg : ∀ x, TauCeti.hessianOperator (-φ) x = -TauCeti.hessianOperator φ x := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]
  have hlt_neg : fracInftyUpperJet β (∇ (-φ) x₀) (TauCeti.hessianOperator (-φ) x₀) < -c := by
    rw [TauCeti.gradient_neg, hhess_neg x₀, fracInftyUpperJet_neg_neg]; exact neg_lt_neg hlt
  filter_upwards [eventually_fracInftyUpperJet_lt hβ2 (show ContDiffAt ℝ 2 (-φ) x₀ from hφ.neg)
    hlt_neg] with x hx
  rwa [TauCeti.gradient_neg, hhess_neg x, fracInftyUpperJet_neg_neg, neg_lt_neg_iff] at hx

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma continuous_sqrtBarrier (z₀ : E) : Continuous (boundaryBarrier (1 / 2) 0 z₀) := by
  rw [show boundaryBarrier (1 / 2) 0 z₀ = fun x : E ↦ ‖x - z₀‖ ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)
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
    fracInftyLaplacian_add_const, fracInftyLaplacian_const_smul_of_pos β hζ, fracInftyLaplacian_def,
    fracInftyJet_def, ← TauCeti.PDE.infinityLaplacian_def,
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

end CompleteInnerProduct

end LatticeAndBarriers

/-! ### Section 2: Perron Existence, Uniqueness, and Non-Monotonicity Counterexample -/

section PerronMethod

section PerronGeneral

private lemma strictTouchesFromBelowOn_congr_nhds {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {u w ψ : X → ℝ} {x₀ : X} (hΩ : IsOpen Ω) (heq : w =ᶠ[𝓝 x₀] u)
    (ht : TauCeti.PDE.StrictTouchesFromBelowOn Ω w ψ x₀) :
    TauCeti.PDE.StrictTouchesFromBelowOn Ω u ψ x₀ := by
  rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at ht ⊢
  refine ⟨ht.1, (heq.self_of_nhds).symm.trans ht.2.1, ?_⟩
  rw [hΩ.nhdsWithin_eq ht.1] at ht ⊢
  filter_upwards [ht.2.2, heq] with y hy hyeq hne
  exact hyeq ▸ hy hne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isFracInftySupersolOn_congr_open {Ω : Set E} (hΩ : IsOpen Ω) {β : ℝ}
    {F : E → ℝ → E → ℝ} {u v : E → ℝ} (huv : EqOn u v Ω)
    (hu : IsFracInftySupersolOn Ω β F u) : IsFracInftySupersolOn Ω β F v := by
  rw [isFracInftySupersolOn_iff] at hu ⊢
  refine ⟨lowerSemicontinuousOn_congr hu.1 huv, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  have heq : v =ᶠ[𝓝 x₀] u := Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx₀, huv.symm⟩
  rw [← huv hx₀]
  exact hu.2 x₀ hx₀ φ hφ (strictTouchesFromBelowOn_congr_nhds hΩ heq ht)

private lemma perron_lscEnvelope_supersol {Ω : Set E} (hΩ_open : IsOpen Ω)
    {β : ℝ} (hβ2 : β ≤ 2) {F : E → ℝ → E → ℝ}
    (hF_cont : ContinuousOn (fun q : E × ℝ × E ↦ F q.1 q.2.1 q.2.2)
      (closure Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u_sub u_sup : E → ℝ} (hsub_lsc : LowerSemicontinuousOn u_sub (closure Ω))
    {m_bot M_top : ℝ} (hbot : ∀ x ∈ closure Ω, m_bot ≤ u_sub x)
    (htop : ∀ x ∈ closure Ω, u_sup x ≤ M_top)
    {𝒯 : Set (E → ℝ)} (hsup_mem : u_sup ∈ 𝒯)
    (h𝒯_spec : ∀ ν ∈ 𝒯, (∀ x ∈ closure Ω, u_sub x ≤ ν x ∧ ν x ≤ u_sup x) ∧
      LowerSemicontinuousOn ν (closure Ω) ∧ IsFracInftySupersolOn Ω β F ν) :
    let v : E → ℝ := fun x ↦ sInf ((· x) '' 𝒯)
    let v_star : E → ℝ := lscEnvelope (closure Ω) v
    (∀ x ∈ closure Ω, u_sub x ≤ v_star x ∧ v_star x ≤ v x ∧ v x ≤ u_sup x) ∧
      LowerSemicontinuousOn v_star (closure Ω) ∧
      IsFracInftySupersolOn Ω β F v_star := by
  intro v v_star
  have hv_bdd : ∀ x ∈ closure Ω, BddBelow ((· x) '' 𝒯) := fun x hx ↦
    ⟨u_sub x, by rintro _ ⟨ν, hν, rfl⟩; exact ((h𝒯_spec ν hν).1 x hx).1⟩
  have hv_bounds : ∀ x ∈ closure Ω, u_sub x ≤ v x ∧ v x ≤ u_sup x := fun x hx ↦
    ⟨le_csInf ⟨u_sup x, u_sup, hsup_mem, rfl⟩
      (by rintro _ ⟨ν, hν, rfl⟩; exact ((h𝒯_spec ν hν).1 x hx).1),
     csInf_le (hv_bdd x hx) ⟨u_sup, hsup_mem, rfl⟩⟩
  have hv_loc : IsLocallyBoundedOn v (closure Ω) :=
    isLocallyBoundedOn_of_bddBelow_of_bddAbove
      ⟨m_bot, by rintro _ ⟨x, hx, rfl⟩; exact (hbot x hx).trans (hv_bounds x hx).1⟩
      ⟨M_top, by rintro _ ⟨x, hx, rfl⟩; exact (hv_bounds x hx).2.trans (htop x hx)⟩
  have hv_star_lsc : LowerSemicontinuousOn v_star (closure Ω) :=
    lowerSemicontinuousOn_lscEnvelope hv_loc
  have hv_star_bounds : ∀ x ∈ closure Ω,
      u_sub x ≤ v_star x ∧ v_star x ≤ v x ∧ v x ≤ u_sup x := fun x hx ↦
    ⟨le_lscEnvelope_of_lowerSemicontinuousOn hsub_lsc (fun y hy ↦ (hv_bounds y hy).1) hx,
     lscEnvelope_le hv_loc hx, (hv_bounds x hx).2⟩
  refine ⟨hv_star_bounds, hv_star_lsc, isFracInftySupersolOn_iff.mpr
    ⟨hv_star_lsc.mono subset_closure, fun x₀ hx₀ φ hφ ht ↦ ?_⟩⟩
  by_contra hlt; push Not at hlt
  set c_mid : ℝ := (F x₀ (v_star x₀) (∇ φ x₀) +
    fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀)) / 2
  have hc_lo : F x₀ (v_star x₀) (∇ φ x₀) < c_mid := by dsimp [c_mid]; linarith
  have hc_hi : c_mid < fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
    dsimp [c_mid]; linarith
  rw [TauCeti.PDE.strictTouchesFromBelowOn_iff, hΩ_open.nhdsWithin_eq hx₀] at ht
  obtain ⟨hg_cont, _⟩ := continuousAt_grad_and_hessian hφ
  have hF_x₀ : ContinuousWithinAt
      (fun q : E × ℝ ↦ F q.1 q.2 (∇ φ q.1)) (Ω ×ˢ Set.univ) (x₀, v_star x₀) := by
    have hmap : ContinuousAt (fun q : E × ℝ ↦ (q.1, q.2, ∇ φ q.1)) (x₀, v_star x₀) :=
      (continuousAt_fst (X := E) (Y := ℝ)).prodMk
        ((continuousAt_snd (X := E) (Y := ℝ)).prodMk
          (ContinuousAt.comp (g := ∇ φ) (f := fun q : E × ℝ ↦ q.1) hg_cont continuousAt_fst))
    exact ContinuousWithinAt.comp
      (g := fun q : E × ℝ × E ↦ F q.1 q.2.1 q.2.2) (f := fun q : E × ℝ ↦ (q.1, q.2, ∇ φ q.1))
      (hF_cont (x₀, v_star x₀, ∇ φ x₀) ⟨subset_closure hx₀, mem_univ _, mem_univ _⟩)
      hmap.continuousWithinAt (fun q hq ↦ ⟨subset_closure hq.1, mem_univ _, mem_univ _⟩)
  have hF_nhds : ∀ᶠ q : E × ℝ in 𝓝 (x₀, v_star x₀), q ∈ Ω ×ˢ Set.univ →
      F q.1 q.2 (∇ φ q.1) < c_mid :=
    eventually_nhdsWithin_iff.mp (hF_x₀.eventually (Iio_mem_nhds hc_lo))
  obtain ⟨δ_F, hδ_F, hF_ball⟩ := Metric.eventually_nhds_iff.mp hF_nhds
  have hcomb : ∀ᶠ y in 𝓝 x₀, y ∈ Ω ∧ ContDiffAt ℝ 2 φ y ∧
      (c_mid < fracInftyLowerJet β (∇ φ y) (TauCeti.hessianOperator φ y)) ∧
      (y ≠ x₀ → φ y < v_star y) :=
    Filter.inter_mem (hΩ_open.mem_nhds hx₀) <|
      (hφ.eventually (by simp)).and <| (eventually_lt_fracInftyLowerJet hβ2 hφ hc_hi).and ht.2.2
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp hcomb
  set r : ℝ := Min.min (r₀ / 2) (δ_F / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hδ_F)
  have hcb_r₀ : ∀ y ∈ closedBall x₀ r, dist y x₀ < r₀ := fun y hy ↦
    (mem_closedBall.mp hy).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hcb_Ω : closedBall x₀ r ⊆ Ω := fun y hy ↦ (hr₀_sub (hcb_r₀ y hy)).1
  have hφ_cont : ContinuousOn φ (closedBall x₀ r) := fun y hy ↦
    (hr₀_sub (hcb_r₀ y hy)).2.1.continuousAt.continuousWithinAt
  have hex_yk : ∀ k : ℕ, ∃ y ∈ closedBall x₀ r ∩ closure Ω,
      dist y x₀ < 1 / ((k : ℝ) + 1) ∧ v y < v_star x₀ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    set ρ : ℝ := Min.min r (1 / ((k : ℝ) + 1))
    have hρ : 0 < ρ := lt_min hr (by positivity)
    have hbdd_ρ : BddBelow (v '' (ball x₀ ρ ∩ closure Ω)) :=
      ⟨m_bot, by rintro _ ⟨z, hz, rfl⟩; exact (hbot z hz.2).trans (hv_bounds z hz.2).1⟩
    have hne_ρ : (v '' (ball x₀ ρ ∩ closure Ω)).Nonempty :=
      ⟨v x₀, x₀, ⟨mem_ball_self hρ, subset_closure hx₀⟩, rfl⟩
    have hinf_lt : sInf (v '' (ball x₀ ρ ∩ closure Ω)) < v_star x₀ + 1 / ((k : ℝ) + 1) :=
      (sInf_le_lscEnvelope (subset_closure hx₀) ⟨isOpen_ball, mem_ball_self hρ, hbdd_ρ⟩).trans_lt
        (lt_add_of_pos_right _ (by positivity))
    obtain ⟨_, ⟨y, ⟨hy_ball, hy_cl⟩, rfl⟩, hy_lt⟩ := (csInf_lt_iff hbdd_ρ hne_ρ).mp hinf_lt
    exact ⟨y, ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hy_ball), hy_cl⟩,
      (mem_ball.mp hy_ball).trans_le (min_le_right _ _), hy_lt⟩
  choose yk hyk_mem hyk_dist hyk_v using hex_yk
  have hex_νk : ∀ k : ℕ, ∃ ν ∈ 𝒯, ν (yk k) < v (yk k) + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hne_T : ((· (yk k)) '' 𝒯).Nonempty := ⟨u_sup (yk k), u_sup, hsup_mem, rfl⟩
    obtain ⟨_, ⟨ν, hν, rfl⟩, hν_lt⟩ := (csInf_lt_iff (hv_bdd (yk k) (hyk_mem k).2) hne_T).mp
      (lt_add_of_pos_right (v (yk k)) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨ν, hν, hν_lt⟩
  choose νk hνk_mem hνk_lt using hex_νk
  have hex_xk : ∀ k : ℕ, ∃ x ∈ closedBall x₀ r,
      ∀ z ∈ closedBall x₀ r, νk k x - φ x ≤ νk k z - φ z := fun k ↦ by
    have hlsc_diff : LowerSemicontinuousOn (fun z ↦ νk k z - φ z) (closedBall x₀ r) := by
      simpa [sub_eq_add_neg] using
        (((h𝒯_spec (νk k) (hνk_mem k)).2.1.mono (hcb_Ω.trans subset_closure)).add
          hφ_cont.neg.lowerSemicontinuousOn)
    obtain ⟨x, hx, hxmin⟩ := hlsc_diff.exists_isMinOn
      ⟨x₀, mem_closedBall_self hr.le⟩ (isCompact_closedBall x₀ r)
    exact ⟨x, hx, fun _ hz ↦ hxmin hz⟩
  choose xk hxk_mem hxk_min using hex_xk
  have hyk_lim : Tendsto yk atTop (𝓝 x₀) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually (Iio_mem_nhds hε)]
      with k hk using (hyk_dist k).trans hk
  have hupper_lim : Tendsto (fun k : ℕ ↦ (v_star x₀ + 2 / ((k : ℝ) + 1)) - φ (yk k))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    have hφ_yk : Tendsto (fun k ↦ φ (yk k)) atTop (𝓝 (v_star x₀)) := by
      rw [ht.2.1]; exact hφ.continuousAt.tendsto.comp hyk_lim
    simpa using ((tendsto_const_nhds (x := v_star x₀)).add h2).sub hφ_yk
  have hsand : ∀ k : ℕ, 0 ≤ v_star (xk k) - φ (xk k) ∧
      v_star (xk k) - φ (xk k) ≤ νk k (xk k) - φ (xk k) ∧
      νk k (xk k) - φ (xk k) ≤ (v_star x₀ + 2 / ((k : ℝ) + 1)) - φ (yk k) := fun k ↦ by
    have hx_cl : xk k ∈ closure Ω := subset_closure (hcb_Ω (hxk_mem k))
    have hge0 : 0 ≤ v_star (xk k) - φ (xk k) := by
      by_cases hne : xk k = x₀
      · simp [hne, ht.2.1]
      · exact sub_nonneg.mpr ((hr₀_sub (hcb_r₀ (xk k) (hxk_mem k))).2.2.2 hne).le
    have hle1 : v_star (xk k) ≤ νk k (xk k) :=
      (hv_star_bounds (xk k) hx_cl).2.1.trans (csInf_le (hv_bdd _ hx_cl) ⟨νk k, hνk_mem k, rfl⟩)
    have hy_ub : νk k (yk k) < v_star x₀ + 2 / ((k : ℝ) + 1) := by
      linarith [hνk_lt k, hyk_v k,
        show (1 : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) by ring]
    exact ⟨hge0, sub_le_sub_right hle1 _, (hxk_min k (yk k) (hyk_mem k).1).trans (by linarith)⟩
  have hv_diff_lim : Tendsto (fun k ↦ v_star (xk k) - φ (xk k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hsand k).1) (fun k ↦ (hsand k).2.1.trans (hsand k).2.2) hupper_lim
  have hν_diff_lim : Tendsto (fun k ↦ νk k (xk k) - φ (xk k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hsand k).1.trans (hsand k).2.1) (fun k ↦ (hsand k).2.2) hupper_lim
  have hxk_lim : Tendsto xk atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set A : Set E := closedBall x₀ r \ ball x₀ ε
    by_cases hA : A.Nonempty
    · have hlsc_A : LowerSemicontinuousOn (fun z ↦ v_star z - φ z) A := by
        simpa [sub_eq_add_neg] using
          ((hv_star_lsc.mono (sdiff_subset.trans (hcb_Ω.trans subset_closure))).add
            (hφ_cont.mono sdiff_subset).neg.lowerSemicontinuousOn)
      obtain ⟨z₁, hz₁, hz₁_min⟩ :=
        hlsc_A.exists_isMinOn hA ((isCompact_closedBall x₀ r).diff isOpen_ball)
      have hm_pos : 0 < v_star z₁ - φ z₁ := sub_pos.mpr
        ((hr₀_sub (hcb_r₀ z₁ hz₁.1)).2.2.2 fun heq ↦ hz₁.2 (heq ▸ mem_ball_self hε))
      filter_upwards [hv_diff_lim.eventually (Iio_mem_nhds hm_pos)] with k hk
      exact by_contra fun hnot ↦ hk.not_ge (hz₁_min ⟨hxk_mem k, hnot⟩)
    · rw [not_nonempty_iff_eq_empty] at hA
      exact .of_forall fun k ↦ by_contra fun hnot ↦ by
        have hmem : xk k ∈ A := ⟨hxk_mem k, hnot⟩; rwa [hA] at hmem
  have hν_val_lim : Tendsto (fun k ↦ νk k (xk k)) atTop (𝓝 (v_star x₀)) := by
    have hφ_xk : Tendsto (fun k ↦ φ (xk k)) atTop (𝓝 (v_star x₀)) := by
      rw [ht.2.1]; exact hφ.continuousAt.tendsto.comp hxk_lim
    simpa using hν_diff_lim.add hφ_xk
  obtain ⟨k, hk_ball, hk_val⟩ := ((hxk_lim.eventually (ball_mem_nhds x₀ hr)).and
    (hν_val_lim.eventually (ball_mem_nhds (v_star x₀) hδ_F))).exists
  have hxk_Ω : xk k ∈ Ω := hcb_Ω (ball_subset_closedBall hk_ball)
  set ψ : E → ℝ := fun y ↦ φ y + (νk k (xk k) - φ (xk k))
  have htouch_k : TauCeti.PDE.TouchesFromBelowOn Ω (νk k) ψ (xk k) :=
    TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨hxk_Ω, by dsimp [ψ]; ring, by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hk_ball)] with y hy
      have hm := hxk_min k y (ball_subset_closedBall hy)
      dsimp [ψ]; linarith⟩
  have hns := ((isFracInftySupersolOn_tfae Ω β F (νk k)).out 1 2).mp
    (h𝒯_spec (νk k) (hνk_mem k)).2.2
  have hjet_le := hns.2 (xk k) hxk_Ω ψ
    ((hr₀_sub (hcb_r₀ (xk k) (ball_subset_closedBall hk_ball))).2.1.add contDiffAt_const) htouch_k
  have hgrad_ψ : ∀ z, ∇ ψ z = ∇ φ z := fun z ↦ by
    dsimp [ψ]; rw [gradient, fderiv_add_const, ← gradient]
  have hhess_ψ : TauCeti.hessianOperator ψ (xk k) = TauCeti.hessianOperator φ (xk k) := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, funext hgrad_ψ]
  rw [hgrad_ψ (xk k), hhess_ψ] at hjet_le
  have hjet_gt := (hr₀_sub (hcb_r₀ (xk k) (ball_subset_closedBall hk_ball))).2.2.1
  have hdist_pair : dist (xk k, νk k (xk k)) (x₀, v_star x₀) < δ_F :=
    max_lt ((mem_ball.mp hk_ball).trans_le ((min_le_right _ _).trans (half_lt_self hδ_F).le))
      (mem_ball.mp hk_val)
  have hF_lt : F (xk k) (νk k (xk k)) (∇ φ (xk k)) < c_mid :=
    hF_ball hdist_pair ⟨hxk_Ω, mem_univ _⟩
  linarith

/-- **Perron Existence for Enclosed Viscosity Subsolutions and Supersolutions**: on any nonempty
bounded open set `Ω ⊆ E` in a finite-dimensional real inner product space, if `0 ≤ β ≤ 2`,
`0 ≤ m < 3 - β`, `IsProperModelCoeff kind c`, `0 ≤ lam`, `h, g, u_sub, u_sup` are continuous on
`closure Ω`, `(x, r) ↦ f ‖x‖ r` is continuous on `closure Ω × ℝ`, and `0 ≤ u_sub ≤ u_sup` are an
ordered viscosity subsolution and supersolution with `u_sub = g` on `frontier Ω`, then there exists
a Dirichlet viscosity solution `u` continuous on `closure Ω` with `u = g` on `frontier Ω` and
`0 ≤ u_sub ≤ u ≤ u_sup` throughout `closure Ω`. -/
theorem perron_existence {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {kind : HamiltonianKind} {β c m lam : ℝ}
    (hc : IsProperModelCoeff kind c) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m)
    (hm_lt : m < 3 - β) {f : ℝ → ℝ → ℝ} {h g u_sub u_sup : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hf_cont : ContinuousOn (fun q : E × ℝ ↦ f ‖q.1‖ q.2) (closure Ω ×ˢ Set.univ))
    (hsub_cont : ContinuousOn u_sub (closure Ω)) (hsup_cont : ContinuousOn u_sup (closure Ω))
    (hsub_sol : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sub)
    (hsup_sol : IsFracInftySupersolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sup)
    (hencl : ∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u_sup x)
    (hsub_bdry : ∀ z ∈ frontier Ω, u_sub z = g z) :
    ∃ u : E → ℝ,
      ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = g z) ∧
      IsDirichletSolOn Ω β
        (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) g u ∧
      (∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u x ∧ u x ≤ u_sup x) := by
  classical
  have _ : Nonempty E := ⟨hΩ_ne.some⟩
  set F : E → ℝ → E → ℝ := fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x
  have hK_cl : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hF_cont : ContinuousOn (fun q : E × ℝ × E ↦ F q.1 q.2.1 q.2.2)
      (closure Ω ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun q : E × ℝ × E ↦ c * modelHamiltonian kind m q.2.1 q.2.2)
        (closure Ω ×ˢ Set.univ ×ˢ Set.univ) :=
      ((continuous_mul_modelHamiltonian hc hm0).comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun q : E × ℝ × E ↦ lam * f ‖q.1‖ q.2.1)
        (closure Ω ×ˢ Set.univ ×ˢ Set.univ) :=
      continuousOn_const.mul <| hf_cont.comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn)
        (fun q hq ↦ ⟨hq.1, mem_univ _⟩)
    have h3 : ContinuousOn (fun q : E × ℝ × E ↦ h q.1) (closure Ω ×ˢ Set.univ ×ˢ Set.univ) :=
      hh_cont.comp continuous_fst.continuousOn (fun q hq ↦ hq.1)
    exact (h1.add h2).add h3
  obtain ⟨M_top_raw, hM_top_raw⟩ := hK_cl.exists_bound_of_continuousOn hsup_cont
  set M₀ : ℝ := Max.max M_top_raw 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsup_le_M₀ : ∀ x ∈ closure Ω, u_sup x ≤ M₀ := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM_top_raw x hx).trans (le_max_left _ _))
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_mul_modelHamiltonian_le (E := E) hc m 0 M₀
  have hfh_cont : ContinuousOn (fun q : E × ℝ ↦ lam * f ‖q.1‖ q.2 + h q.1)
      (closure Ω ×ˢ Icc 0 M₀) :=
    (continuousOn_const.mul (hf_cont.mono (prod_mono_right (subset_univ _)))).add
      (hh_cont.comp continuous_fst.continuousOn fun _ hq ↦ hq.1)
  obtain ⟨B_fh, hB_fh⟩ :=
    (hK_cl.prod (isCompact_Icc (a := 0) (b := M₀))).exists_bound_of_continuousOn hfh_cont
  set K_fh : ℝ := C₁ + Max.max B_fh 0
  have hK_fh0 : 0 ≤ K_fh := add_nonneg hC₁0 (le_max_right _ _)
  have hF_bounds : ∀ x ∈ closure Ω, ∀ r ∈ Icc 0 M₀, ∀ p : E,
      -(C₁ * ‖p‖ ^ m + K_fh) ≤ F x r p ∧ F x r p ≤ C₁ * ‖p‖ ^ m + K_fh := fun x hx r hr p ↦ by
    have hH := abs_le.mp (hC₁ r hr p)
    have hfh_norm : |lam * f ‖x‖ r + h x| ≤ B_fh := by
      simpa only [Real.norm_eq_abs] using hB_fh (x, r) ⟨hx, hr⟩
    have hfh := abs_le.mp (hfh_norm.trans (le_max_left B_fh 0))
    dsimp [F, K_fh]; rw [mul_add, mul_one] at hH
    exact ⟨by linarith, by linarith⟩
  set 𝒯 : Set (E → ℝ) := {ν | (∀ x ∈ closure Ω, u_sub x ≤ ν x ∧ ν x ≤ u_sup x) ∧
    LowerSemicontinuousOn ν (closure Ω) ∧ IsFracInftySupersolOn Ω β F ν}
  have hsup_mem : u_sup ∈ 𝒯 :=
    ⟨fun x hx ↦ ⟨(hencl x hx).2, le_rfl⟩, hsup_cont.lowerSemicontinuousOn, hsup_sol⟩
  set v : E → ℝ := fun x ↦ sInf ((· x) '' 𝒯)
  set v_star : E → ℝ := lscEnvelope (closure Ω) v
  obtain ⟨hv_star_bds, hv_star_lsc, hv_star_sup⟩ := perron_lscEnvelope_supersol hΩ_open hβ2 hF_cont
    hsub_cont.lowerSemicontinuousOn (fun x hx ↦ (hencl x hx).1) hsup_le_M₀ hsup_mem (fun _ hν ↦ hν)
  have hv_star_mem : v_star ∈ 𝒯 :=
    ⟨fun x hx ↦ ⟨(hv_star_bds x hx).1, (hv_star_bds x hx).2.1.trans (hv_star_bds x hx).2.2⟩,
     hv_star_lsc, hv_star_sup⟩
  have hv_bdd_T : ∀ x ∈ closure Ω, BddBelow ((· x) '' 𝒯) := fun x hx ↦
    ⟨u_sub x, by rintro _ ⟨ν, hν, rfl⟩; exact (hν.1 x hx).1⟩
  have hv_eq_star : EqOn v v_star (closure Ω) := fun x hx ↦ le_antisymm
    (csInf_le (hv_bdd_T x hx) ⟨v_star, hv_star_mem, rfl⟩) (hv_star_bds x hx).2.1
  have hv_mem : v ∈ 𝒯 :=
    ⟨fun x hx ↦ ⟨(hv_star_bds x hx).1.trans (hv_star_bds x hx).2.1, (hv_star_bds x hx).2.2⟩,
     lowerSemicontinuousOn_congr hv_star_lsc hv_eq_star.symm,
     isFracInftySupersolOn_congr_open hΩ_open (hv_eq_star.symm.mono subset_closure) hv_star_sup⟩
  have hv_cont_Ω : ContinuousOn v Ω :=
    continuousOn_of_fracInftySupersolOn hΩ_open hβ0 hβ2 hC₁0 zero_le_one hm0 hm_lt.le hK_fh0 hM₀_pos
      (f := fun _ _ ↦ K_fh)
      (fun x hx ↦ abs_le.mpr ⟨by linarith [(hencl x (subset_closure hx)).1,
        (hv_mem.1 x (subset_closure hx)).1],
        (hv_mem.1 x (subset_closure hx)).2.trans (hsup_le_M₀ x (subset_closure hx))⟩)
      (fun _ _ ↦ le_rfl)
      (hv_mem.2.2.mono_forcing fun x hx p ↦ by
        simpa [one_mul] using (hF_bounds x (subset_closure hx) (v x)
          ⟨(hencl x (subset_closure hx)).1.trans (hv_mem.1 x (subset_closure hx)).1,
           (hv_mem.1 x (subset_closure hx)).2.trans (hsup_le_M₀ x (subset_closure hx))⟩ p).2)
  obtain ⟨R_cl, hR_cl⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd.closure
  set D : ℝ := 2 * Max.max R_cl 0 + 1
  have hD_pos : 0 < D := by positivity
  have hdist_D : ∀ z ∈ closure Ω, ∀ x ∈ closure Ω, ‖x - z‖ ≤ D := fun z hz x hx ↦ by
    linarith [norm_sub_le x z, hR_cl x hx, hR_cl z hz, le_max_left R_cl 0]
  have hbdry_upper : ∀ z₀ ∈ frontier Ω, ∀ ε > 0, ∃ ζ > 0,
      ∀ x ∈ Ω, v x ≤ g z₀ + ε + ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ) := fun z₀ hz₀ ε hε ↦ by
    have hz₀_cl : z₀ ∈ closure Ω := frontier_subset_closure hz₀
    have hz₀_not_Ω : z₀ ∉ Ω := fun hz ↦ hz₀.2 (hΩ_open.interior_eq.symm ▸ hz)
    obtain ⟨δ₁, hδ₁, hsub_near⟩ := Metric.continuousWithinAt_iff.mp (hsub_cont z₀ hz₀_cl) ε hε
    obtain ⟨ζ₀, hζ₀_1, hζ₀_spec⟩ := exists_radial_barrier_scale hΩ_open hz₀_not_Ω hD_pos hβ2 hm0
      hm_lt hC₁0 hK_fh0 (fun x hx ↦ hdist_D z₀ hz₀_cl x (subset_closure hx))
    set ζ : ℝ := Max.max ζ₀ ((M₀ - g z₀) / δ₁ ^ (1 / 2 : ℝ))
    have hζ_ge : ζ₀ ≤ ζ := le_max_left _ _
    have hζ_pos : 0 < ζ := (zero_lt_one.trans_le hζ₀_1).trans_le hζ_ge
    set b : E → ℝ := fun x ↦ (g z₀ + ε) + ζ * boundaryBarrier (1 / 2) 0 z₀ x
    have hb_ge_sub : ∀ x ∈ closure Ω, u_sub x ≤ b x := fun x hx ↦ by
      dsimp only [b]; rw [sqrtBarrier_eq_rpow]
      by_cases hlt_δ : ‖x - z₀‖ < δ₁
      · have hd := hsub_near hx (by rwa [dist_eq_norm])
        rw [Real.dist_eq, hsub_bdry z₀ hz₀] at hd
        linarith [(abs_lt.mp hd).2,
          mul_nonneg hζ_pos.le (Real.rpow_nonneg (norm_nonneg (x - z₀)) (1 / 2))]
      · push Not at hlt_δ
        have hζ_far : M₀ - g z₀ ≤ ζ * δ₁ ^ (1 / 2 : ℝ) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hδ₁ _)).mp (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hδ₁.le hlt_δ (by norm_num : (0 : ℝ) ≤ 1 / 2)) hζ_pos.le
        linarith [(hencl x hx).2.trans (hsup_le_M₀ x hx)]
    set w : E → ℝ := fun x ↦ Min.min (b x) (u_sup x)
    have hb_cont : Continuous b :=
      continuous_const.add (continuous_const.mul (continuous_sqrtBarrier z₀))
    have hw_cont : ContinuousOn w (closure Ω) := hb_cont.continuousOn.inf hsup_cont
    have hw_sup : IsFracInftySupersolOn Ω β F w := by
      refine isFracInftySupersolOn_iff.mpr
        ⟨(hw_cont.mono subset_closure).lowerSemicontinuousOn, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
      rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at ht
      rcases le_or_gt (u_sup x₀) (b x₀) with hle | hlt
      · rw [show w x₀ = u_sup x₀ from min_eq_right hle] at ht ⊢
        exact (isFracInftySupersolOn_iff.mp hsup_sol).2 x₀ hx₀ φ hφ
          (TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr
            ⟨hx₀, ht.2.1, ht.2.2.mono fun y hy hne ↦ (hy hne).trans_le (min_le_right _ _)⟩)
      · have heq_nhds : w =ᶠ[𝓝 x₀] b :=
          (hb_cont.continuousAt.eventually_lt
            ((hsup_cont.mono subset_closure).continuousAt (hΩ_open.mem_nhds hx₀)) hlt).mono
            fun y hy ↦ min_eq_left hy.le
        have hcl_x₀ := subset_closure hx₀
        have hbx_Icc : b x₀ ∈ Icc 0 M₀ :=
          ⟨(hencl x₀ hcl_x₀).1.trans (hb_ge_sub x₀ hcl_x₀), hlt.le.trans (hsup_le_M₀ x₀ hcl_x₀)⟩
        have htouch_b := strictTouchesFromBelowOn_congr_nhds hΩ_open heq_nhds
          (TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr ht)
        rw [show w x₀ = b x₀ from min_eq_left hlt.le]
        exact ((isFracInftySupersolOn_iff.mp (hζ₀_spec ζ hζ_ge (g z₀ + ε)).1).2 x₀ hx₀ φ hφ
          htouch_b).trans (hF_bounds x₀ hcl_x₀ (b x₀) hbx_Icc (∇ φ x₀)).1
    have hw_mem : w ∈ 𝒯 :=
      ⟨fun x hx ↦ ⟨le_min (hb_ge_sub x hx) (hencl x hx).2, min_le_right _ _⟩,
       hw_cont.lowerSemicontinuousOn, hw_sup⟩
    exact ⟨ζ, hζ_pos, fun x hx ↦ (csInf_le (hv_bdd_T x (subset_closure hx)) ⟨w, hw_mem, rfl⟩).trans
      ((min_le_left _ _).trans_eq (by dsimp [b]; rw [sqrtBarrier_eq_rpow, add_assoc]))⟩
  set u : E → ℝ := fun x ↦ if x ∈ Ω then v x else g x
  have hu_eq_v : EqOn u v Ω := fun x hx ↦ by simp [u, hx]
  have hu_bdry : ∀ z ∈ frontier Ω, u z = g z := fun z hz ↦ by
    have hz_not : z ∉ Ω := fun hzΩ ↦ hz.2 (hΩ_open.interior_eq.symm ▸ hzΩ)
    simp [u, hz_not]
  have hu_encl : ∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u x ∧ u x ≤ u_sup x := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · rw [hu_eq_v hxΩ]; exact ⟨(hencl x hx).1, (hv_mem.1 x hx).1, (hv_mem.1 x hx).2⟩
    · have hxf : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
      rw [hu_bdry x hxf, ← hsub_bdry x hxf]; exact ⟨(hencl x hx).1, le_rfl, (hencl x hx).2⟩
  have hu_cont : ContinuousOn u (closure Ω) := fun z₀ hz₀ ↦ by
    by_cases hz₀_Ω : z₀ ∈ Ω
    · have heq : u =ᶠ[𝓝 z₀] v :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hz₀_Ω, hu_eq_v⟩
      exact ((hv_cont_Ω.continuousAt (hΩ_open.mem_nhds hz₀_Ω)).congr heq.symm).continuousWithinAt
    · have hz₀_f : z₀ ∈ frontier Ω := ⟨hz₀, by rwa [hΩ_open.interior_eq]⟩
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨ζ, hζ_pos, hbarrier⟩ := hbdry_upper z₀ hz₀_f (ε / 2) (half_pos hε)
      obtain ⟨δ_g, hδ_g, hg_near⟩ := Metric.continuousWithinAt_iff.mp (hg_cont z₀ hz₀) ε hε
      obtain ⟨δ_s, hδ_s, hs_near⟩ := Metric.continuousWithinAt_iff.mp (hsub_cont z₀ hz₀) ε hε
      set δ_b : ℝ := (ε / (2 * ζ)) ^ (2 : ℝ)
      have hδ_b : 0 < δ_b := Real.rpow_pos_of_pos (div_pos hε (by positivity)) 2
      refine ⟨Min.min δ_g (Min.min δ_s δ_b), lt_min hδ_g (lt_min hδ_s hδ_b), fun {x} hx hdist ↦ ?_⟩
      by_cases hxΩ : x ∈ Ω
      · rw [hu_eq_v hxΩ, hu_bdry z₀ hz₀_f, Real.dist_eq, abs_lt]
        have hs_x := hs_near hx (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.dist_eq, hsub_bdry z₀ hz₀_f] at hs_x
        have hlo : g z₀ - ε < v x :=
          (by linarith [(abs_lt.mp hs_x).1] : g z₀ - ε < u_sub x).trans_le (hv_mem.1 x hx).1
        have hnorm_lt : ‖x - z₀‖ < δ_b := by
          rw [← dist_eq_norm]; exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hrpow_lt : ‖x - z₀‖ ^ (1 / 2 : ℝ) < ε / (2 * ζ) := by
          have h := Real.rpow_lt_rpow (norm_nonneg _) hnorm_lt (by norm_num : (0 : ℝ) < 1 / 2)
          rwa [← Real.rpow_mul (div_pos hε (by positivity)).le,
            show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        have hζ_lt : ζ * ‖x - z₀‖ ^ (1 / 2 : ℝ) < ε / 2 := by
          have hmul := mul_lt_mul_of_pos_left hrpow_lt hζ_pos
          rwa [show ζ * (ε / (2 * ζ)) = ε / 2 by field_simp [hζ_pos.ne']] at hmul
        exact ⟨by linarith, by linarith [hbarrier x hxΩ]⟩
      · have hxf : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
        rw [hu_bdry x hxf, hu_bdry z₀ hz₀_f]
        exact hg_near hx (hdist.trans_le (min_le_left _ _))
  have hu_sup : IsFracInftySupersolOn Ω β F u :=
    isFracInftySupersolOn_congr_open hΩ_open hu_eq_v.symm hv_mem.2.2
  have hu_sub : IsFracInftySubsolOn Ω β F u := by
    refine isFracInftySubsolOn_iff.mpr
      ⟨(hu_cont.mono subset_closure).upperSemicontinuousOn, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
    by_contra hlt; push Not at hlt
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff, hΩ_open.nhdsWithin_eq hx₀] at ht
    have hgt_sub : u_sub x₀ < u x₀ :=
      lt_of_le_of_ne (hu_encl x₀ (subset_closure hx₀)).2.1 fun heq ↦ by
      have ht_sub : TauCeti.PDE.StrictTouchesFromAboveOn Ω u_sub φ x₀ :=
        TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr ⟨hx₀, heq.trans ht.2.1, by
          rw [hΩ_open.nhdsWithin_eq hx₀]
          filter_upwards [hΩ_open.mem_nhds hx₀, ht.2.2] with y hy hy_lt hne
          exact (hu_encl y (subset_closure hy)).2.1.trans_lt (hy_lt hne)⟩
      exact hlt.not_ge (heq ▸ (isFracInftySubsolOn_iff.mp hsub_sol).2 x₀ hx₀ φ hφ ht_sub)
    set c_mid : ℝ := (fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) +
      F x₀ (u x₀) (∇ φ x₀)) / 2
    have hc_lo : fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) < c_mid := by
      dsimp [c_mid]; linarith
    have hc_hi : c_mid < F x₀ (φ x₀) (∇ φ x₀) := by rw [← ht.2.1]; dsimp [c_mid]; linarith
    obtain ⟨hg_φ, _⟩ := continuousAt_grad_and_hessian hφ
    have hF_φ : ContinuousWithinAt (fun q : E × ℝ ↦ F q.1 (φ q.1 - q.2) (∇ φ q.1))
        (Ω ×ˢ Set.univ) (x₀, 0) := by
      have hfst : ContinuousAt (fun q : E × ℝ ↦ q.1) (x₀, 0) := continuousAt_fst
      have hsnd : ContinuousAt (fun q : E × ℝ ↦ q.2) (x₀, 0) := continuousAt_snd
      have hmap : ContinuousAt (fun q : E × ℝ ↦ (q.1, φ q.1 - q.2, ∇ φ q.1)) (x₀, 0) :=
        hfst.prodMk (((hφ.continuousAt.comp hfst).sub hsnd).prodMk
          (ContinuousAt.comp (g := ∇ φ) (f := fun q : E × ℝ ↦ q.1) hg_φ hfst))
      have hx₀_mem : (x₀, φ x₀ - 0, ∇ φ x₀) ∈ closure Ω ×ˢ Set.univ ×ˢ Set.univ :=
        ⟨subset_closure hx₀, mem_univ _, mem_univ _⟩
      exact ContinuousWithinAt.comp
        (g := fun q : E × ℝ × E ↦ F q.1 q.2.1 q.2.2)
        (f := fun q : E × ℝ ↦ (q.1, φ q.1 - q.2, ∇ φ q.1))
        (hF_cont _ hx₀_mem) hmap.continuousWithinAt
        (fun q hq ↦ ⟨subset_closure hq.1, mem_univ _, mem_univ _⟩)
    have hF_ev : ∀ᶠ q : E × ℝ in 𝓝 (x₀, 0), q ∈ Ω ×ˢ Set.univ →
        c_mid < F q.1 (φ q.1 - q.2) (∇ φ q.1) :=
      eventually_nhdsWithin_iff.mp
        (hF_φ.eventually (Ioi_mem_nhds (by simpa [sub_zero] using hc_hi)))
    obtain ⟨δ₁, hδ₁, hF_ball⟩ := Metric.eventually_nhds_iff.mp hF_ev
    have hsub_at : ContinuousAt u_sub x₀ :=
      (hsub_cont.mono subset_closure).continuousAt (hΩ_open.mem_nhds hx₀)
    have hgap_sub : ∀ᶠ y in 𝓝 x₀, 0 < φ y - u_sub y :=
      (hφ.continuousAt.sub hsub_at).eventually (Ioi_mem_nhds (by
        change 0 < φ x₀ - u_sub x₀; linarith [ht.2.1, hgt_sub]))
    have hcomb : ∀ᶠ y in 𝓝 x₀, y ∈ Ω ∧ ContDiffAt ℝ 2 φ y ∧
        fracInftyUpperJet β (∇ φ y) (TauCeti.hessianOperator φ y) < c_mid ∧
        (y ≠ x₀ → u y < φ y) ∧ u_sub y < φ y :=
      Filter.inter_mem (hΩ_open.mem_nhds hx₀) <|
        (hφ.eventually (by simp)).and <| (eventually_fracInftyUpperJet_lt hβ2 hφ hc_lo).and <|
          ht.2.2.and (hgap_sub.mono fun _ hy ↦ sub_pos.mp hy)
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp hcomb
    set r : ℝ := Min.min (r₀ / 2) (δ₁ / 2)
    have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hδ₁)
    have hcb_r₀ : ∀ y ∈ closedBall x₀ r, dist y x₀ < r₀ := fun y hy ↦
      (mem_closedBall.mp hy).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    have hcb_Ω : closedBall x₀ r ⊆ Ω := fun y hy ↦ (hr₀_sub (hcb_r₀ y hy)).1
    have hφ_cont_cb : ContinuousOn φ (closedBall x₀ r) := fun y hy ↦
      (hr₀_sub (hcb_r₀ y hy)).2.1.continuousAt.continuousWithinAt
    set S_ann : Set E := closedBall x₀ r \ ball x₀ (r / 2)
    have hm_sub : ∃ η_sub > 0, ∀ y ∈ closedBall x₀ r, u_sub y + η_sub ≤ φ y := by
      have hcont_d : ContinuousOn (fun y ↦ φ y - u_sub y) (closedBall x₀ r) :=
        hφ_cont_cb.sub (hsub_cont.mono (hcb_Ω.trans subset_closure))
      obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
        ⟨x₀, mem_closedBall_self hr.le⟩ hcont_d
      have hpos : 0 < φ y₁ - u_sub y₁ := sub_pos.mpr (hr₀_sub (hcb_r₀ y₁ hy₁_mem)).2.2.2.2
      exact ⟨φ y₁ - u_sub y₁, hpos, fun y hy ↦ by
        have hmin : φ y₁ - u_sub y₁ ≤ φ y - u_sub y := hy₁_min hy
        linarith⟩
    obtain ⟨η_sub, hη_sub, hη_sub_le⟩ := hm_sub
    have hF_ann : ∀ y ∈ closedBall x₀ r, ∀ t ∈ Icc (0 : ℝ) (δ₁ / 2),
        c_mid < F y (φ y - t) (∇ φ y) := fun y hy t ht_Icc ↦ by
      have hdist_p : dist (y, t) (x₀, (0 : ℝ)) < δ₁ :=
        max_lt ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁)))
          (by simpa [Real.dist_eq, abs_of_nonneg ht_Icc.1] using
            ht_Icc.2.trans_lt (half_lt_self hδ₁))
      exact hF_ball hdist_p ⟨hcb_Ω hy, mem_univ _⟩
    by_cases hS_ne : S_ann.Nonempty
    · have hcont_uφ : ContinuousOn (fun y ↦ φ y - u y) S_ann :=
        (hφ_cont_cb.mono sdiff_subset).sub
          ((hu_cont.mono (hcb_Ω.trans subset_closure)).mono sdiff_subset)
      obtain ⟨y_ann, hy_ann, hy_ann_min⟩ :=
        ((isCompact_closedBall x₀ r).diff isOpen_ball).exists_isMinOn hS_ne hcont_uφ
      have hgap_ann : 0 < φ y_ann - u y_ann := by
        have hne : y_ann ≠ x₀ := fun heq ↦ hy_ann.2 (heq ▸ mem_ball_self (half_pos hr))
        exact sub_pos.mpr ((hr₀_sub (hcb_r₀ y_ann hy_ann.1)).2.2.2.1 hne)
      set η : ℝ := Min.min (δ₁ / 2) (Min.min η_sub ((φ y_ann - u y_ann) / 2))
      have hη_pos : 0 < η := lt_min (half_pos hδ₁) (lt_min hη_sub (half_pos hgap_ann))
      have hη_le_δ : η ≤ δ₁ / 2 := min_le_left _ _
      have hη_le_sub : η ≤ η_sub := (min_le_right _ _).trans (min_le_left _ _)
      have hη_lt_ann : ∀ y ∈ S_ann, u y < φ y - η := fun y hy ↦ by
        have hle : φ y_ann - u y_ann ≤ φ y - u y := hy_ann_min hy
        have hη_le : η ≤ (φ y_ann - u y_ann) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      set w : E → ℝ := fun y ↦ if y ∈ ball x₀ r then Min.min (u y) (φ y - η) else u y
      have hw_eq_u_near_bdry : ∀ y ∉ ball x₀ (r / 2), w y = u y := fun y hy ↦ by
        dsimp only [w]; split_ifs with hyb
        · exact min_eq_left (hη_lt_ann y ⟨ball_subset_closedBall hyb, hy⟩).le
        · rfl
      have hw_cont : ContinuousOn w (closure Ω) := by
        have hw_ball : ContinuousOn w (ball x₀ r) :=
          ((hu_cont.mono ((ball_subset_closedBall.trans hcb_Ω).trans subset_closure)).inf
            ((hφ_cont_cb.mono ball_subset_closedBall).sub
              (continuousOn_const (c := η)))).congr
            (fun y hy ↦ by dsimp only [w]; split_ifs; rfl)
        intro y hy
        by_cases hyb : y ∈ ball x₀ r
        · exact (hw_ball.continuousAt (isOpen_ball.mem_nhds hyb)).continuousWithinAt
        · have hy_out : y ∈ (closedBall x₀ (r / 2))ᶜ := fun hc ↦
            hyb (mem_ball.mpr ((mem_closedBall.mp hc).trans_lt (half_lt_self hr)))
          have hev : w =ᶠ[𝓝[closure Ω] y] u := by
            filter_upwards [nhdsWithin_le_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hy_out)]
              with z hz
            exact hw_eq_u_near_bdry z (fun hb ↦ hz (ball_subset_closedBall hb))
          exact (hu_cont y hy).congr_of_eventuallyEq hev (hw_eq_u_near_bdry y fun hb ↦
            hy_out (ball_subset_closedBall hb))
      have hw_bounds : ∀ y ∈ closure Ω, u_sub y ≤ w y ∧ w y ≤ u_sup y := fun y hy ↦ by
        by_cases hyb : y ∈ ball x₀ r
        · simp only [w, hyb, ite_true]
          exact ⟨le_min (hu_encl y hy).2.1 (by linarith [hη_sub_le y (ball_subset_closedBall hyb)]),
            (min_le_left _ _).trans (hu_encl y hy).2.2⟩
        · simp only [w, hyb, ite_false]; exact ⟨(hu_encl y hy).2.1, (hu_encl y hy).2.2⟩
      have hw_sup : IsFracInftySupersolOn Ω β F w := by
        refine isFracInftySupersolOn_iff.mpr
          ⟨(hw_cont.mono subset_closure).lowerSemicontinuousOn, fun y₀ hy₀ ψ hψ htψ ↦ ?_⟩
        rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at htψ
        by_cases hy_ball : y₀ ∈ ball x₀ r
        · have hwy₀ : w y₀ = Min.min (u y₀) (φ y₀ - η) := by dsimp only [w]; split_ifs; rfl
          rcases le_or_gt (u y₀) (φ y₀ - η) with hle | hlt_min
          · have htouch_u : TauCeti.PDE.StrictTouchesFromBelowOn Ω u ψ y₀ :=
              TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr ⟨hy₀, by
                simpa [hwy₀, min_eq_left hle] using htψ.2.1,
                htψ.2.2.mono fun z hz hne ↦ (hz hne).trans_le (by
                  dsimp only [w]; split_ifs
                  · exact min_le_left _ _
                  · rfl)⟩
            simpa [hwy₀, min_eq_left hle] using
              (isFracInftySupersolOn_iff.mp hu_sup).2 y₀ hy₀ ψ hψ htouch_u
          · have heq_nhds : w =ᶠ[𝓝 y₀] (fun z ↦ φ z - η) := by
              have hφ_y₀ : ContinuousAt (fun z ↦ φ z - η) y₀ :=
                ((hφ_cont_cb.mono ball_subset_closedBall).continuousAt
                  (isOpen_ball.mem_nhds hy_ball)).sub continuousAt_const
              have hu_y₀ : ContinuousAt u y₀ :=
                (hu_cont.mono subset_closure).continuousAt (hΩ_open.mem_nhds hy₀)
              have hlt_ev : ∀ᶠ z in 𝓝 y₀, φ z - η < u z :=
                (hφ_y₀.sub hu_y₀).eventually (Iio_mem_nhds (sub_neg.mpr hlt_min)) |>
                  Filter.Eventually.mono <| fun z hz ↦ sub_neg.mp hz
              filter_upwards [isOpen_ball.mem_nhds hy_ball, hlt_ev] with z hzb hzlt
              dsimp only [w]; split_ifs; exact min_eq_right hzlt.le
            have htouch_φ := strictTouchesFromBelowOn_congr_nhds hΩ_open heq_nhds
              (TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr htψ)
            have hφ_sub : IsFracInftySupersolOn (ball x₀ r) β F (fun z ↦ φ z - η) := by
              refine isFracInftySupersolOn_of_contDiffOn isOpen_ball
                (fun z hz ↦ ((hr₀_sub (hcb_r₀ z (ball_subset_closedBall hz))).2.1.sub
                  contDiffAt_const).contDiffWithinAt) fun z hz ↦ ?_
              have hcb_z := ball_subset_closedBall hz
              have hgrad_eq : ∇ (fun y ↦ φ y - η) = ∇ φ := funext fun y ↦ by
                rw [show (fun t ↦ φ t - η) = fun t ↦ φ t + (-η) by ext t; ring,
                  gradient, fderiv_add_const, ← gradient]
              have hhess_z : TauCeti.hessianOperator (fun y ↦ φ y - η) z =
                  TauCeti.hessianOperator φ z := by
                rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_eq]
              rw [congrFun hgrad_eq z, hhess_z]
              have h1 := (fracInftyLowerJet_le_fracInftyUpperJet β (∇ φ z)
                (TauCeti.hessianOperator φ z)).trans_lt (hr₀_sub (hcb_r₀ z hcb_z)).2.2.1
              have h2 := hF_ann z hcb_z η ⟨hη_pos.le, hη_le_δ⟩
              linarith
            have htouch_ball : TauCeti.PDE.StrictTouchesFromBelowOn (ball x₀ r)
                (fun z ↦ φ z - η) ψ y₀ := by
              rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at htouch_φ ⊢
              rw [isOpen_ball.nhdsWithin_eq hy_ball]
              rw [hΩ_open.nhdsWithin_eq hy₀] at htouch_φ
              exact ⟨hy_ball, htouch_φ.2.1, htouch_φ.2.2⟩
            have hres := (isFracInftySupersolOn_iff.mp hφ_sub).2 y₀ hy_ball ψ hψ htouch_ball
            rwa [show w y₀ = φ y₀ - η by rw [hwy₀, min_eq_right hlt_min.le]]
        · have hy_out : y₀ ∉ ball x₀ (r / 2) := fun hc ↦ hy_ball (ball_subset_ball (by linarith) hc)
          have hy_nout_cb : y₀ ∈ (closedBall x₀ (r / 2))ᶜ := fun hc ↦
            hy_ball (mem_ball.mpr ((mem_closedBall.mp hc).trans_lt (half_lt_self hr)))
          have heq_nhds : w =ᶠ[𝓝 y₀] u := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy_nout_cb] with z hz
            exact hw_eq_u_near_bdry z (fun hb ↦ hz (ball_subset_closedBall hb))
          have htouch_u := strictTouchesFromBelowOn_congr_nhds hΩ_open heq_nhds
            (TauCeti.PDE.strictTouchesFromBelowOn_iff.mpr htψ)
          rw [hw_eq_u_near_bdry y₀ hy_out]
          exact (isFracInftySupersolOn_iff.mp hu_sup).2 y₀ hy₀ ψ hψ htouch_u
      have hw_mem : w ∈ 𝒯 := ⟨hw_bounds, hw_cont.lowerSemicontinuousOn, hw_sup⟩
      have hv_le_w : v x₀ ≤ w x₀ := csInf_le (hv_bdd_T x₀ (subset_closure hx₀)) ⟨w, hw_mem, rfl⟩
      have hw_x₀ : w x₀ = φ x₀ - η := by
        dsimp only [w]; split_ifs with h
        · exact min_eq_right (by linarith [ht.2.1])
        · exact (h (mem_ball_self hr)).elim
      have hu_x₀ : u x₀ = v x₀ := hu_eq_v hx₀
      linarith [ht.2.1]
    · rw [not_nonempty_iff_eq_empty] at hS_ne
      have hnontriv : ¬ Nontrivial E := fun ⟨a, b, hab⟩ ↦ by
        have hnv_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
        set y : E := x₀ + ((3 * r / 4) / ‖a - b‖) • (a - b)
        have hdist : dist y x₀ = 3 * r / 4 := by
          simp [y, dist_eq_norm, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 3 * r / 4),
            div_mul_cancel₀ _ hnv_pos.ne']
        have hm : y ∈ S_ann := ⟨mem_closedBall.mpr (by linarith), by rw [mem_ball, hdist]; linarith⟩
        rwa [hS_ne] at hm
      rw [not_nontrivial_iff_subsingleton] at hnontriv
      set η : ℝ := Min.min (δ₁ / 2) η_sub
      have hη_pos : 0 < η := lt_min (half_pos hδ₁) hη_sub
      set w : E → ℝ := fun _ ↦ φ x₀ - η
      have hw_cont : ContinuousOn w (closure Ω) := continuousOn_const
      have hw_bounds : ∀ y ∈ closure Ω, u_sub y ≤ w y ∧ w y ≤ u_sup y := fun y hy ↦ by
        have hyx : y = x₀ := Subsingleton.elim y x₀
        subst hyx
        exact ⟨by linarith [hη_sub_le y (mem_closedBall_self hr.le),
            (min_le_right (δ₁ / 2) η_sub : η ≤ η_sub)],
          by linarith [ht.2.1, (hu_encl y hy).2.2]⟩
      have hw_sup : IsFracInftySupersolOn Ω β F w := by
        refine isFracInftySupersolOn_of_contDiffOn hΩ_open contDiffOn_const fun y _ ↦ ?_
        have hyx : y = x₀ := Subsingleton.elim y x₀
        subst hyx
        have hgrad0 : ∇ w y = 0 := by simp [w, gradient]
        have hhess0 : TauCeti.hessianOperator w y = 0 := by
          rw [← TauCeti.fderiv_gradient]
          have hgw : ∇ w = fun _ ↦ (0 : E) := funext fun _ ↦ by simp [w, gradient]
          rw [hgw, show (fun _ : E ↦ (0 : E)) = Function.const E (0 : E) from rfl, fderiv_const]
          rfl
        have hgrad_φ0 : ∇ φ y = 0 := Subsingleton.elim _ _
        have hhess_φ0 : TauCeti.hessianOperator φ y = 0 :=
          ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
        rw [hgrad0, hhess0, ← hgrad_φ0, ← hhess_φ0]
        have h1 := (fracInftyLowerJet_le_fracInftyUpperJet β (∇ φ y)
          (TauCeti.hessianOperator φ y)).trans_lt
          (hr₀_sub (hcb_r₀ y (mem_closedBall_self hr.le))).2.2.1
        have h2 := hF_ann y (mem_closedBall_self hr.le) η ⟨hη_pos.le, min_le_left _ _⟩
        dsimp [w]; linarith
      have hw_mem : w ∈ 𝒯 := ⟨hw_bounds, hw_cont.lowerSemicontinuousOn, hw_sup⟩
      have hv_le_w : v x₀ ≤ w x₀ := csInf_le (hv_bdd_T x₀ (subset_closure hx₀)) ⟨w, hw_mem, rfl⟩
      have hu_x₀ : u x₀ = v x₀ := hu_eq_v hx₀
      dsimp [w] at hv_le_w; linarith [ht.2.1]
  exact ⟨u, hu_cont, hu_bdry, isDirichletSolOn_iff.mpr
    ⟨isDirichletSubsolOn_iff.mpr
      ⟨hu_cont.upperSemicontinuousOn, fun z hz ↦ (hu_bdry z hz).le, hu_sub⟩,
     isDirichletSupersolOn_iff.mpr
      ⟨hu_cont.lowerSemicontinuousOn, fun z hz ↦ (hu_bdry z hz).ge, hu_sup⟩⟩,
    hu_encl⟩

/-- **Perron Existence on $C^1$ Domains (`\label{theo:sandwich}`)**: specialization of
`perron_existence` to any `TauCeti.PDE.IsC1Domain hn Ω` in `EuclideanSpace ℝ (Fin n)`. -/
theorem perron_existence_c1Domain {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsC1Domain hn Ω) {kind : HamiltonianKind} {β c m lam : ℝ}
    (hc : IsProperModelCoeff kind c) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m)
    (hm_lt : m < 3 - β)
    {f : ℝ → ℝ → ℝ} {h g u_sub u_sup : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hf_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ f ‖q.1‖ q.2)
      (closure Ω ×ˢ Set.univ))
    (hsub_cont : ContinuousOn u_sub (closure Ω)) (hsup_cont : ContinuousOn u_sup (closure Ω))
    (hsub_sol : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sub)
    (hsup_sol : IsFracInftySupersolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sup)
    (hencl : ∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u_sup x)
    (hsub_bdry : ∀ z ∈ frontier Ω, u_sub z = g z) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = g z) ∧
      IsDirichletSolOn Ω β
        (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) g u ∧
      (∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u x ∧ u x ≤ u_sup x) :=
  perron_existence hΩ.isOpen hΩ.isBounded hΩ.nonempty hc hβ0 hβ2 hm0 hm_lt
    hh_cont hg_cont hf_cont hsub_cont hsup_cont hsub_sol hsup_sol hencl hsub_bdry

/-- **Perron Existence and Uniqueness (`\label{theo:sandwich}`)**: adding `0 < lam` and strict
monotonicity of `u ↦ f ‖x‖ u` on `[0, ∞)` ensures uniqueness among all nonnegative Dirichlet
viscosity solutions via `comparison_of_strictMonoOn_nonneg`. -/
theorem perron_existence_uniqueness {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) {kind : HamiltonianKind} {β c m lam : ℝ}
    (hc : IsProperModelCoeff kind c) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m)
    (hm_lt : m < 3 - β) (hlam : 0 < lam) {f : ℝ → ℝ → ℝ} {h g u_sub u_sup : E → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hf_cont : ContinuousOn (fun q : E × ℝ ↦ f ‖q.1‖ q.2) (closure Ω ×ˢ Set.univ))
    (hf_strict : ∀ x ∈ Ω, StrictMonoOn (f ‖x‖) (Ici 0))
    (hsub_cont : ContinuousOn u_sub (closure Ω)) (hsup_cont : ContinuousOn u_sup (closure Ω))
    (hsub_sol : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sub)
    (hsup_sol : IsFracInftySupersolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sup)
    (hencl : ∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u_sup x)
    (hsub_bdry : ∀ z ∈ frontier Ω, u_sub z = g z) :
    ∃ u : E → ℝ,
      ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = g z) ∧
      IsDirichletSolOn Ω β
        (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) g u ∧
      (∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u x ∧ u x ≤ u_sup x) ∧
      (∀ w : E → ℝ,
        IsDirichletSolOn Ω β
          (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) g w →
        (∀ x ∈ Ω, 0 ≤ w x) → ∀ x ∈ closure Ω, w x = u x) := by
  obtain ⟨u, hu_cont, hu_bdry, hu_sol, hu_encl⟩ := perron_existence hΩ_open hΩ_bdd hΩ_ne hc hβ0 hβ2
    hm0 hm_lt hh_cont hg_cont hf_cont hsub_cont hsup_cont hsub_sol hsup_sol hencl hsub_bdry
  have hF₀_cont : ContinuousOn (Function.uncurry fun x r ↦ lam * f ‖x‖ r) (Ω ×ˢ Set.univ) :=
    continuousOn_const.mul (hf_cont.mono (prod_mono_left subset_closure))
  have hF₀_strict : ∀ x ∈ Ω, StrictMonoOn (fun r ↦ lam * f ‖x‖ r) (Ici 0) :=
    fun x hx a ha b hb hab ↦ mul_lt_mul_of_pos_left (hf_strict x hx ha hb hab) hlam
  refine ⟨u, hu_cont, hu_bdry, hu_sol, hu_encl, fun w hw_sol hw_nn x hx ↦ ?_⟩
  rcases isDirichletSolOn_iff.mp hw_sol with ⟨hw_sub, hw_sup⟩
  rcases isDirichletSolOn_iff.mp hu_sol with ⟨hu_sub, hu_sup⟩
  rw [isDirichletSubsolOn_iff] at hw_sub hu_sub
  rw [isDirichletSupersolOn_iff] at hw_sup hu_sup
  have hwu : ∀ y ∈ closure Ω, w y ≤ u y := comparison_of_strictMonoOn_nonneg hΩ_open hΩ_bdd hc hβ0
    hβ2 hm0 hm_lt hF₀_cont hF₀_strict (hh_cont.mono subset_closure) (hh_cont.mono subset_closure)
    (fun _ _ ↦ le_rfl) hw_sub.1 hu_sup.1 hw_sub.2.2 hu_sup.2.2
    (fun y hy ↦ (hu_encl y (subset_closure hy)).1.trans (hu_encl y (subset_closure hy)).2.1)
    fun z hz ↦ (hw_sub.2.1 z hz).trans (hu_bdry z hz).symm.le
  have huw : ∀ y ∈ closure Ω, u y ≤ w y := comparison_of_strictMonoOn_nonneg hΩ_open hΩ_bdd hc hβ0
    hβ2 hm0 hm_lt hF₀_cont hF₀_strict (hh_cont.mono subset_closure) (hh_cont.mono subset_closure)
    (fun _ _ ↦ le_rfl) hu_sub.1 hw_sup.1 hu_sub.2.2 hw_sup.2.2 hw_nn
    fun z hz ↦ (hu_bdry z hz).le.trans (hw_sup.2.1 z hz)
  exact le_antisymm (hwu x hx) (huw x hx)

/-- **Perron Existence and Uniqueness on $C^1$ Domains (`\label{theo:sandwich}`)**: specialization
of `perron_existence_uniqueness` to `TauCeti.PDE.IsC1Domain hn Ω`. -/
theorem perron_existence_uniqueness_c1Domain {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC1Domain hn Ω)
    {kind : HamiltonianKind} {β c m lam : ℝ} (hc : IsProperModelCoeff kind c)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β) (hlam : 0 < lam)
    {f : ℝ → ℝ → ℝ} {h g u_sub u_sup : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ContinuousOn h (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hf_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ f ‖q.1‖ q.2)
      (closure Ω ×ˢ Set.univ))
    (hf_strict : ∀ x ∈ Ω, StrictMonoOn (f ‖x‖) (Ici 0))
    (hsub_cont : ContinuousOn u_sub (closure Ω)) (hsup_cont : ContinuousOn u_sup (closure Ω))
    (hsub_sol : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sub)
    (hsup_sol : IsFracInftySupersolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) u_sup)
    (hencl : ∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u_sup x)
    (hsub_bdry : ∀ z ∈ frontier Ω, u_sub z = g z) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (closure Ω) ∧
      (∀ z ∈ frontier Ω, u z = g z) ∧
      IsDirichletSolOn Ω β
        (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) g u ∧
      (∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u x ∧ u x ≤ u_sup x) ∧
      (∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        IsDirichletSolOn Ω β
          (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h x) g w →
        (∀ x ∈ Ω, 0 ≤ w x) → ∀ x ∈ closure Ω, w x = u x) :=
  perron_existence_uniqueness hΩ.isOpen hΩ.isBounded hΩ.nonempty hc hβ0 hβ2 hm0 hm_lt hlam
    hh_cont hg_cont hf_cont hf_strict hsub_cont hsup_cont hsub_sol hsup_sol hencl hsub_bdry

end PerronGeneral

section PerronCounterexample

/-- **Erratum 3 Counterexample (Non-Monotone `f` Breaks Uniqueness in `\label{theo:sandwich}`)**:
on `Ω = (-1, 1) ⊆ EuclideanSpace ℝ (Fin 1)` (a bounded $C^1$ domain) with `β = 2`, `c = 0`,
`lam = 1`, `f _ u = -(π² / 4) * u`, `h ≡ 0`, `g ≡ 0`, `u_sub ≡ 0`, and
`u_sup x = 2 * cos (π * x 0 / 2)`, all hypotheses of Theorem 5 hold, yet `u₁ ≡ 0` and
`u₂ x = cos (π * x 0 / 2)` are two distinct smooth Dirichlet viscosity solutions satisfying
`0 ≤ u_sub ≤ u_i ≤ u_sup` on `closure Ω`. -/
theorem perron_uniqueness_fails_of_nonmonotone_f :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 < x 0 ∧ x 0 < 1}
    let F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ r p ↦ 0 * modelHamiltonian .gradPower 0 r p + 1 * (-(Real.pi ^ 2 / 4) * r) + 0
    let u_sub : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let u_sup : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * Real.cos (Real.pi * x 0 / 2)
    let u₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let u₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (Real.pi * x 0 / 2)
    TauCeti.PDE.IsC1Domain zero_lt_one Ω ∧
      ContinuousOn u_sub (closure Ω) ∧
      ContinuousOn u_sup (closure Ω) ∧
      IsFracInftySubsolOn Ω 2 F u_sub ∧
      IsFracInftySupersolOn Ω 2 F u_sup ∧
      (∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u_sup x) ∧
      (∀ z ∈ frontier Ω, u_sub z = 0) ∧
      IsDirichletSolOn Ω 2 F (fun _ ↦ 0) u₁ ∧
      IsDirichletSolOn Ω 2 F (fun _ ↦ 0) u₂ ∧
      (∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u₁ x ∧ u₁ x ≤ u_sup x) ∧
      (∀ x ∈ closure Ω, 0 ≤ u_sub x ∧ u_sub x ≤ u₂ x ∧ u₂ x ≤ u_sup x) ∧
      u₁ 0 ≠ u₂ 0 := by
  intro Ω F u_sub u_sup u₁ u₂
  have hΩ_c1 : TauCeti.PDE.IsC1Domain zero_lt_one Ω :=
    (TauCeti.PDE.isC2AlphaDomain_Ioo_oneDim (by norm_num : (-1 : ℝ) < 1)
      zero_le_one).isC11Domain.isC1Domain
  have hΩ_open : IsOpen Ω := hΩ_c1.isOpen
  have hcl_sub : closure Ω ⊆ {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ 1} := by
    refine closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩) ?_
    exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hfr_sub : frontier Ω ⊆ {x : EuclideanSpace ℝ (Fin 1) | x 0 = -1 ∨ x 0 = 1} := fun z hz ↦ by
    have hcl := hcl_sub (frontier_subset_closure hz)
    have hnot : z ∉ Ω := fun h ↦ hz.2 (hΩ_open.interior_eq.symm ▸ h)
    rcases lt_or_eq_of_le hcl.1 with hgt | h1
    · right; by_contra hne; exact hnot ⟨hgt, lt_of_le_of_ne hcl.2 hne⟩
    · left; exact h1.symm
  have hcos_nn : ∀ x ∈ closure Ω, 0 ≤ Real.cos (Real.pi * x 0 / 2) := fun x hx ↦ by
    have hx_Icc := hcl_sub hx
    apply Real.cos_nonneg_of_mem_Icc
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    constructor
    · nlinarith [hx_Icc.1]
    · nlinarith [hx_Icc.2]
  have hcos_bdry : ∀ z ∈ frontier Ω, Real.cos (Real.pi * z 0 / 2) = 0 := fun z hz ↦ by
    rcases hfr_sub hz with hm | hp
    · simp [hm, neg_div, Real.cos_neg, Real.cos_pi_div_two]
    · simp [hp, Real.cos_pi_div_two]
  set L₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hL₀_apply : ∀ x : EuclideanSpace ℝ (Fin 1), L₀ x = x 0 := fun _ ↦ rfl
  have hu₂_eq : u₂ = fun x ↦ Real.cos ((Real.pi / 2) * L₀ x) := funext fun x ↦ by
    simp only [u₂, hL₀_apply]; ring_nf
  have hcd_cos : ContDiff ℝ ⊤ u₂ := by
    rw [hu₂_eq]; exact Real.contDiff_cos.comp (contDiff_const.mul L₀.contDiff)
  have hfd_L₀ : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.pi * y 0 / 2) ((Real.pi / 2) • L₀) x :=
    fun x ↦ (L₀.hasFDerivAt.const_mul (Real.pi / 2)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [hL₀_apply]; ring)
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪e₀, v⟫_ℝ = v 0 := fun v ↦ by
    simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
  have hadj_eq : L₀.adjoint (1 : ℝ) = e₀ := by
    apply ext_inner_right ℝ; intro v
    rw [L₀.adjoint_inner_left, hL₀_apply, he₀_inner]
    change v 0 * 1 = v 0; ring
  have hu₂_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ u₂ x = (-(Real.pi / 2) * Real.sin (Real.pi * x 0 / 2)) • e₀ := fun x ↦ by
    have hfd : HasFDerivAt u₂ ((-Real.sin (Real.pi * x 0 / 2) * (Real.pi / 2)) • L₀) x := by
      simpa only [smul_smul, mul_comm, Function.comp_def] using
        (Real.hasDerivAt_cos (Real.pi * x 0 / 2)).comp_hasFDerivAt x (hfd_L₀ x)
    apply ext_inner_right ℝ; intro v
    rw [← hadj_eq, gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, smul_apply,
      smul_eq_mul, real_inner_smul_left, L₀.adjoint_inner_left, RCLike.inner_apply, conj_trivial,
      mul_one]; ring
  have hu₂_hess : ∀ x : EuclideanSpace ℝ (Fin 1),
      TauCeti.hessianOperator u₂ x = (-(Real.pi ^ 2 / 4) * u₂ x) •
        (ContinuousLinearMap.smulRight L₀ e₀) := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, funext hu₂_grad]
    have hsin_fd : HasFDerivAt (fun y ↦ -(Real.pi / 2) * Real.sin (Real.pi * y 0 / 2))
        ((-(Real.pi ^ 2 / 4) * Real.cos (Real.pi * x 0 / 2)) • L₀) x :=
      (((Real.hasDerivAt_sin (Real.pi * x 0 / 2)).comp_hasFDerivAt x (hfd_L₀ x)).const_mul
        (-(Real.pi / 2))).congr_fderiv (by ext v; simp; ring)
    rw [(hsin_fd.smul_const e₀).fderiv]
    ext v; simp [u₂, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring_nf
  have hnorm_sq_1d : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = (L₀ v) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [hL₀_apply]
  have hu₂_jet : ∀ x : EuclideanSpace ℝ (Fin 1),
      fracInftyUpperJet 2 (∇ u₂ x) (TauCeti.hessianOperator u₂ x) = -(Real.pi ^ 2 / 4) * u₂ x ∧
      fracInftyLowerJet 2 (∇ u₂ x) (TauCeti.hessianOperator u₂ x) = -(Real.pi ^ 2 / 4) * u₂ x :=
    fun x ↦ by
      have hquad : ∀ v : EuclideanSpace ℝ (Fin 1),
          ⟪v, TauCeti.hessianOperator u₂ x v⟫_ℝ = -(Real.pi ^ 2 / 4) * u₂ x * (L₀ v) ^ 2 :=
        fun v ↦ by
          rw [hu₂_hess x, smul_apply, ContinuousLinearMap.smulRight_apply, real_inner_smul_right,
            real_inner_smul_right, show ⟪v, e₀⟫_ℝ = ⟪e₀, v⟫_ℝ from real_inner_comm e₀ v,
            he₀_inner, hL₀_apply]; ring
      have hconst : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ⟪v, TauCeti.hessianOperator u₂ x v⟫_ℝ = -(Real.pi ^ 2 / 4) * u₂ x := fun v hv ↦ by
        rw [hquad v, ← hnorm_sq_1d v, show ‖v‖ = 1 by simpa using hv, one_pow, mul_one]
      have he₀_s : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by simp [he₀_norm]
      have hmax_ray : maxRayleigh (TauCeti.hessianOperator u₂ x) = -(Real.pi ^ 2 / 4) * u₂ x := by
        rw [maxRayleigh_def]
        exact le_antisymm
          (csSup_le ((sphere_zero_one_nonempty (E := EuclideanSpace ℝ (Fin 1))).image _)
            fun _ ⟨v, hv, hrv⟩ ↦ hrv ▸ (hconst v hv).le)
          (le_csSup (bddAbove_rayleighImage _) ⟨e₀, he₀_s, hconst e₀ he₀_s⟩)
      have hmin_ray : minRayleigh (TauCeti.hessianOperator u₂ x) = -(Real.pi ^ 2 / 4) * u₂ x := by
        rw [minRayleigh_def]
        exact le_antisymm (csInf_le (bddBelow_rayleighImage _) ⟨e₀, he₀_s, hconst e₀ he₀_s⟩)
          (le_csInf ((sphere_zero_one_nonempty (E := EuclideanSpace ℝ (Fin 1))).image _)
            fun _ ⟨v, hv, hrv⟩ ↦ hrv ▸ (hconst v hv).ge)
      by_cases hp0 : ∇ u₂ x = 0
      · simp [hp0, hmax_ray, hmin_ray]
      · have hjet : fracInftyJet 2 (∇ u₂ x) (TauCeti.hessianOperator u₂ x) =
            -(Real.pi ^ 2 / 4) * u₂ x := by
          rw [fracInftyJet_def, real_inner_comm, hquad (∇ u₂ x), ← hnorm_sq_1d (∇ u₂ x)]
          have hnp : 0 < ‖∇ u₂ x‖ := norm_pos_iff.mpr hp0
          rw [show (-(2 : ℝ)) = -2 from rfl, Real.rpow_neg hnp.le,
            show ‖∇ u₂ x‖ ^ (2 : ℝ) = ‖∇ u₂ x‖ ^ 2 by norm_cast]
          field_simp [hnp.ne']
        simp [hp0, hjet]
  have hu₁_sol : IsFracInftySolOn Ω 2 F u₁ := by
    have hh0 : ∀ x, TauCeti.hessianOperator u₁ x = 0 := fun x ↦ by
      rw [← TauCeti.fderiv_gradient,
        show ∇ u₁ = Function.const _ (0 : EuclideanSpace ℝ (Fin 1)) from
          funext fun _ ↦ by simp [u₁, gradient], fderiv_const]; rfl
    exact isFracInftySolOn_of_contDiffOn hΩ_open contDiffOn_const
      (fun x _ ↦ by simp [F, u₁, hh0]) (fun x _ ↦ by simp [F, u₁, hh0])
  have hu₂_sol : IsFracInftySolOn Ω 2 F u₂ :=
    isFracInftySolOn_of_contDiffOn hΩ_open (hcd_cos.contDiffOn.of_le (by simp))
      (fun x _ ↦ by simp [F, (hu₂_jet x).1]) (fun x _ ↦ by simp [F, (hu₂_jet x).2])
  have hsup_sol : IsFracInftySupersolOn Ω 2 F u_sup := by
    refine isFracInftySupersolOn_of_contDiffOn hΩ_open
      ((contDiff_const.mul hcd_cos).contDiffOn.of_le (by simp)) fun x _ ↦ ?_
    have hgrad_sup : ∀ y, ∇ u_sup y = (2 : ℝ) • ∇ u₂ y := fun y ↦ by
      rw [show u_sup = (2 : ℝ) • u₂ from rfl]
      simpa only [starRingEnd_apply, star_trivial] using
        TauCeti.gradient_const_smul (f := u₂) (x := y) 2
    have hhess_sup : TauCeti.hessianOperator u_sup x = (2 : ℝ) • TauCeti.hessianOperator u₂ x := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, funext hgrad_sup]
      exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := ∇ u₂) 2) x
    have hlow_eq : fracInftyLowerJet 2 (∇ u_sup x) (TauCeti.hessianOperator u_sup x) =
        2 * fracInftyLowerJet 2 (∇ u₂ x) (TauCeti.hessianOperator u₂ x) := by
      by_cases hp0 : ∇ u₂ x = 0
      · have hp_sup : ∇ u_sup x = 0 := by simp [hgrad_sup x, hp0]
        rw [hp0, hp_sup, fracInftyLowerJet_two_zero, fracInftyLowerJet_two_zero, hhess_sup,
          minRayleigh_def, minRayleigh_def]
        have himg : (fun v : EuclideanSpace ℝ (Fin 1) ↦
            ⟪v, ((2 : ℝ) • TauCeti.hessianOperator u₂ x) v⟫_ℝ) '' sphere 0 1 =
            ((2 : ℝ) • ·) '' ((fun v : EuclideanSpace ℝ (Fin 1) ↦
              ⟪v, TauCeti.hessianOperator u₂ x v⟫_ℝ) '' sphere 0 1) := by
          ext r; simp [smul_apply, real_inner_smul_right]
        rw [himg, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; rfl
      · have hp_sup : ∇ u_sup x ≠ 0 := by simp [hgrad_sup x, hp0]
        rw [fracInftyLowerJet_eq_fracInftyJet_of_ne_zero 2 hp_sup,
          fracInftyLowerJet_eq_fracInftyJet_of_ne_zero 2 hp0,
          hgrad_sup x, hhess_sup, fracInftyJet_smul_of_pos 2 (by norm_num)]; norm_num
    rw [hlow_eq, (hu₂_jet x).2]
    change 2 * (-(Real.pi ^ 2 / 4) * u₂ x) ≤
      0 * modelHamiltonian .gradPower 0 (u_sup x) (∇ u_sup x) +
        1 * (-(Real.pi ^ 2 / 4) * u_sup x) + 0
    dsimp [u_sup, u₂]; ring_nf; rfl
  rcases isFracInftySolOn_iff.mp hu₁_sol with ⟨hu₁_sub, hu₁_sup⟩
  rcases isFracInftySolOn_iff.mp hu₂_sol with ⟨hu₂_sub, hu₂_sup⟩
  refine ⟨hΩ_c1, continuousOn_const, hcd_cos.continuous.const_mul 2 |>.continuousOn,
    hu₁_sub, hsup_sol, fun x hx ↦ ⟨le_rfl, mul_nonneg (by norm_num) (hcos_nn x hx)⟩,
    fun _ _ ↦ rfl,
    isDirichletSolOn_iff.mpr
      ⟨isDirichletSubsolOn_iff.mpr ⟨continuousOn_const.upperSemicontinuousOn, fun _ _ ↦ le_rfl,
        hu₁_sub⟩,
       isDirichletSupersolOn_iff.mpr ⟨continuousOn_const.lowerSemicontinuousOn, fun _ _ ↦ le_rfl,
        hu₁_sup⟩⟩,
    isDirichletSolOn_iff.mpr
      ⟨isDirichletSubsolOn_iff.mpr ⟨hcd_cos.continuous.continuousOn.upperSemicontinuousOn,
        fun z hz ↦ (hcos_bdry z hz).le, hu₂_sub⟩,
       isDirichletSupersolOn_iff.mpr ⟨hcd_cos.continuous.continuousOn.lowerSemicontinuousOn,
        fun z hz ↦ (hcos_bdry z hz).ge, hu₂_sup⟩⟩,
    fun x hx ↦ ⟨le_rfl, le_rfl, mul_nonneg (by norm_num) (hcos_nn x hx)⟩,
    fun x hx ↦ ⟨le_rfl, hcos_nn x hx, by linarith [hcos_nn x hx]⟩, by simp [u₁, u₂]⟩

end PerronCounterexample

end PerronMethod

/-! ### Section 3: Viscosity Stability and Compactness (`\label{lem_Stab}`) -/

section StabilityTheory

section InteriorStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Interior Viscosity Subsolution Stability (`\label{lem_Stab}`)**: if `u_seq k` are continuous
viscosity subsolutions of $\Delta_\infty^\beta u_k \ge c \|\nabla u_k\|^m + \xi_k$ on open `Ω`
with `u_seq → u` and `ξ_seq → ξ` locally uniformly on `Ω`, `0 ≤ m`, and `ξ` is lower
semicontinuous on `Ω`, then `u` is a viscosity subsolution of
$\Delta_\infty^\beta u \ge c \|\nabla u\|^m + \xi$ on `Ω`. -/
theorem stability_subsol_lsc {Ω : Set E} (hΩ : IsOpen Ω) {β c m : ℝ} (hβ2 : β ≤ 2) (hm0 : 0 ≤ m)
    {ξ_seq u_seq : ℕ → E → ℝ} {ξ u : E → ℝ}
    (hu_cont : ∀ k : ℕ, ContinuousOn (u_seq k) Ω)
    (hu_conv : TendstoLocallyUniformlyOn u_seq u atTop Ω)
    (hξ_conv : TendstoLocallyUniformlyOn ξ_seq ξ atTop Ω)
    (hξ_lsc : LowerSemicontinuousOn ξ Ω)
    (hsub : ∀ k : ℕ, IsFracInftySubsolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_seq k x) (u_seq k)) :
    IsFracInftySubsolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ x) u := by
  rw [isFracInftySubsolOn_iff]
  refine ⟨(hu_conv.continuousOn (.of_forall hu_cont)).upperSemicontinuousOn,
    fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  obtain ⟨N, xs, hxs_lim, htouch⟩ :=
    TauCeti.PDE.exists_touchesFromAboveOn_of_tendstoLocallyUniformlyOn hΩ hu_cont hu_conv
      ((hφ.eventually (by simp)).mono fun _ h ↦ h.continuousAt) ht
  obtain ⟨hg_cont, hh_cont⟩ := continuousAt_grad_and_hessian hφ
  have hxs_nhds : Tendsto xs atTop (𝓝[Ω] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim
      (eventually_atTop.mpr ⟨N, fun k hk ↦ (htouch k hk).1⟩)
  have hhess_lim : Tendsto (fun k ↦ TauCeti.hessianOperator φ (xs k)) atTop
      (𝓝 (TauCeti.hessianOperator φ x₀)) :=
    hh_cont.tendsto.comp hxs_lim
  have hgrad_norm : Tendsto (fun k ↦ c * ‖∇ φ (xs k)‖ ^ m) atTop (𝓝 (c * ‖∇ φ x₀‖ ^ m)) :=
    ((continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hm0)).continuousAt.comp
      hg_cont).tendsto.comp hxs_lim
  have hcd_ev : ∀ᶠ k in atTop, ContDiffAt ℝ 2 φ (xs k) :=
    hxs_lim.eventually (hφ.eventually (by simp))
  have hineq : ∀ᶠ k in atTop, c * ‖∇ φ (xs k)‖ ^ m + ξ_seq k (xs k) ≤
      fracInftyUpperJet β (∇ φ (xs k)) (TauCeti.hessianOperator φ (xs k)) := by
    filter_upwards [eventually_ge_atTop N, hcd_ev] with k hk hφ_k
    set ψk : E → ℝ := fun y ↦ φ y + (u_seq k (xs k) - φ (xs k))
    have hgrad_ψ : ∇ ψk = ∇ φ := funext fun _ ↦ by
      dsimp [ψk]; rw [gradient, fderiv_add_const, ← gradient]
    have hhess_ψ : TauCeti.hessianOperator ψk (xs k) = TauCeti.hessianOperator φ (xs k) := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_ψ]
    have hns := ((isFracInftySubsolOn_tfae Ω β
      (fun x _ p ↦ c * ‖p‖ ^ m + ξ_seq k x) (u_seq k)).out 1 2).mp (hsub k)
    have hres := hns.2 (xs k) (htouch k hk).1 ψk (hφ_k.add contDiffAt_const) (htouch k hk).2
    rwa [congrFun hgrad_ψ (xs k), hhess_ψ] at hres
  have hξ_liminf : ∀ ε > 0, ∀ᶠ k in atTop, ξ x₀ - ε ≤ ξ_seq k (xs k) := fun ε hε ↦ by
    obtain ⟨t, ht_nhds, ht_unif⟩ :=
      (Metric.tendstoLocallyUniformlyOn_iff.mp hξ_conv) (ε / 2) (half_pos hε) x₀ hx₀
    have hξ_lsc_ev : ∀ᶠ k in atTop, ξ x₀ - ε / 2 < ξ (xs k) :=
      hxs_nhds.eventually (hξ_lsc x₀ hx₀ (ξ x₀ - ε / 2) (by linarith))
    filter_upwards [hxs_nhds.eventually ht_nhds, ht_unif, hξ_lsc_ev] with k hmem hdist hlsc
    have hd := hdist (xs k) hmem; rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hlim_rhs : ∀ ε > 0, c * ‖∇ φ x₀‖ ^ m + ξ x₀ - ε ≤
      fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := fun ε hε ↦ by
    have hupper_ev : ∀ᶠ k in atTop,
        fracInftyUpperJet β (∇ φ (xs k)) (TauCeti.hessianOperator φ (xs k)) <
          fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) + ε / 3 := by
      rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt
      · by_cases hp0 : ∇ φ x₀ = 0
        · have hlim_max := (continuous_maxRayleigh.continuousAt.tendsto.comp hhess_lim).eventually
            (Iio_mem_nhds (by
              rw [hp0, fracInftyUpperJet_two_zero]; linarith :
              maxRayleigh (TauCeti.hessianOperator φ x₀) <
                fracInftyUpperJet 2 (∇ φ x₀) (TauCeti.hessianOperator φ x₀) + ε / 3))
          exact hlim_max.mono fun k hk ↦ (fracInftyUpperJet_two_le_maxRayleigh _ _).trans_lt hk
        · exact hxs_lim.eventually (eventually_fracInftyUpperJet_lt le_rfl hφ (by linarith))
      · exact hxs_lim.eventually (eventually_fracInftyUpperJet_lt hβ_lt.le hφ (by linarith))
    have hgrad_ev := hgrad_norm.eventually
      (Ioi_mem_nhds (by linarith : c * ‖∇ φ x₀‖ ^ m - ε / 3 < c * ‖∇ φ x₀‖ ^ m))
    obtain ⟨k, hk_ineq, hk_ξ, hk_g, hk_rhs⟩ :=
      (hineq.and ((hξ_liminf (ε / 3) (by positivity)).and (hgrad_ev.and hupper_ev))).exists
    linarith
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    have h1 := hlim_rhs ε hε; linarith

/-- **Interior Viscosity Supersolution Stability (`\label{lem_Stab}`)**: dual of
`stability_subsol_lsc` for continuous viscosity supersolutions with upper semicontinuous `ξ`. -/
theorem stability_supersol_usc {Ω : Set E} (hΩ : IsOpen Ω) {β c m : ℝ} (hβ2 : β ≤ 2) (hm0 : 0 ≤ m)
    {ξ_seq u_seq : ℕ → E → ℝ} {ξ u : E → ℝ}
    (hu_cont : ∀ k : ℕ, ContinuousOn (u_seq k) Ω)
    (hu_conv : TendstoLocallyUniformlyOn u_seq u atTop Ω)
    (hξ_conv : TendstoLocallyUniformlyOn ξ_seq ξ atTop Ω)
    (hξ_usc : UpperSemicontinuousOn ξ Ω)
    (hsup : ∀ k : ℕ, IsFracInftySupersolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ_seq k x) (u_seq k)) :
    IsFracInftySupersolOn Ω β (fun x _ p ↦ c * ‖p‖ ^ m + ξ x) u := by
  rw [isFracInftySupersolOn_iff_neg]
  have hu_neg_conv : TendstoLocallyUniformlyOn (fun k x ↦ -(u_seq k x)) (-u) atTop Ω := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hu_conv ⊢
    intro ε hε x hx; obtain ⟨t, ht_nhds, ht_unif⟩ := hu_conv ε hε x hx
    exact ⟨t, ht_nhds, ht_unif.mono fun k hk y hy ↦ by
      simpa only [Pi.neg_apply, dist_neg_neg] using hk y hy⟩
  have hξ_neg_conv : TendstoLocallyUniformlyOn (fun k x ↦ -(ξ_seq k x)) (-ξ) atTop Ω := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hξ_conv ⊢
    intro ε hε x hx; obtain ⟨t, ht_nhds, ht_unif⟩ := hξ_conv ε hε x hx
    exact ⟨t, ht_nhds, ht_unif.mono fun k hk y hy ↦ by
      simpa only [Pi.neg_apply, dist_neg_neg] using hk y hy⟩
  have hst := stability_subsol_lsc hΩ hβ2 hm0 (c := -c) (fun k ↦ (hu_cont k).neg)
    hu_neg_conv hξ_neg_conv hξ_usc.neg fun k ↦ by
      have h1 := isFracInftySupersolOn_iff_neg.mp (hsup k)
      exact h1.mono_forcing fun x _ p ↦ by simp
  exact hst.mono_forcing fun x _ p ↦ by simp

end InteriorStability

end StabilityTheory

end Papers.arxiv_2511_16116

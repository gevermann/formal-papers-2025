module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2506_12426.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Singular Elliptic Comparison Principles and Barrier Estimates

This module formalizes the singular elliptic comparison principles, explicit radial Laplacian
barrier inequalities, and the $(a, b) = (0, 0)$ nonexistence counterexample for the auxiliary
problem
$$-\Delta w + \mu w = \frac{K(x)}{w^s}, \quad w > 0 \text{ in } \mathbb{R}^N, \qquad
  w(x) \to 0 \text{ as } \|x\| \to \infty$$
from Section 3.2 of `arXiv:2506.12426v1` (`GM_Nonlocal.tex`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».le_on_closure_of_singularElliptic_sub_super`: bounded-domain
  comparison principle for positive sub- and supersolutions of
  $-\Delta w + \mu w - K(x) w^{-s} = 0$.
* `Papers.«arxiv-2506.12426».le_of_singularElliptic_sub_super_liminf`,
  `Papers.«arxiv-2506.12426».le_of_singularElliptic_sub_super_tendsto_zero`: whole-space
  comparison principles under $\liminf_{\|x\|\to\infty} (w_1(x) - w_2(x)) \ge 0$ (stated in
  `EReal` to avoid junk values) and under cocompact vanishing at infinity.
* `Papers.«arxiv-2506.12426».neg_laplacian_add_mul_psiProfile`,
  `Papers.«arxiv-2506.12426».psiProfile_operator_bounds`,
  `Papers.«arxiv-2506.12426».neg_laplacian_add_mul_phiProfile_le`: exact radial Laplacian
  identity and two-sided barrier inequalities for $\Psi_{a,b}$ and $\Phi_a$.
* `Papers.«arxiv-2506.12426».not_exists_isSingularEllipticSolution_const_one`: counterexample
  showing that at $a = b = 0$ with $K \equiv 1$, no positive classical solution of
  $-\Delta w + \mu w = w^{-s}$ can vanish at infinity.

## Source correspondence

* Section 3.2, `\label{comp0}`: `le_on_closure_of_singularElliptic_sub_super`.
* Section 3.2, `\label{compp}`: `le_of_singularElliptic_sub_super_liminf`,
  `le_of_singularElliptic_sub_super_tendsto_zero`.
* Section 3.2, `\label{calcule}`, `\eqref{fabb}`, `\label{cf}`:
  `neg_laplacian_add_mul_psiProfile`, `psiProfile_operator_bounds`,
  `neg_laplacian_add_mul_phiProfile_le`.
* Section 3.2, `\label{exi}` (counterexample at $a = b = 0$):
  `not_exists_isSingularEllipticSolution_const_one`.

## Formalization notes

* In Section 3.2 (`\label{exi}`), the hypothesis $a, b \ge 0$ permits $(a, b) = (0, 0)$, where
  $K(x) \simeq 1$; however, positive solutions bounded below by a positive multiple of
  $\Psi_{0,0} \equiv 1$ cannot satisfy $w(x) \to 0$ as $\|x\| \to \infty$
  (`not_exists_isSingularEllipticSolution_const_one`). Adding $0 < a + b$ restores existence,
  uniqueness, and cocompact decay (proved in `Papers.«arxiv-2506.12426».SingularExistence`), and
  every application in `arXiv:2506.12426v1` satisfies $0 < a + b$.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff NNReal ENNReal Gradient Topology

/-! ### 1. Bounded-domain and whole-space comparison principles -/

/-- Bounded-domain comparison principle for the singular elliptic operator
$-\Delta w + \mu w - K(x) w^{-s}$ ($s \ge 0$, $\mu > 0$, $K > 0$ in $\Omega$). -/
theorem le_on_closure_of_singularElliptic_sub_super {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ)
    {K w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hK_pos : ∀ x ∈ Ω, 0 < K x)
    (hw₁_cont : ContinuousOn w₁ (closure Ω)) (hw₂_cont : ContinuousOn w₂ (closure Ω))
    (hw₁_cd : ContDiffOn ℝ 2 w₁ Ω) (hw₂_cd : ContDiffOn ℝ 2 w₂ Ω)
    (hw₁_pos : ∀ x ∈ Ω, 0 < w₁ x) (hw₂_pos : ∀ x ∈ Ω, 0 < w₂ x)
    (h_super : ∀ x ∈ Ω, 0 ≤ -Δ w₁ x + μ * w₁ x - K x * (w₁ x) ^ (-s))
    (h_sub : ∀ x ∈ Ω, -Δ w₂ x + μ * w₂ x - K x * (w₂ x) ^ (-s) ≤ 0)
    (h_bdry : ∀ x ∈ frontier Ω, w₂ x ≤ w₁ x) :
    ∀ x ∈ closure Ω, w₂ x ≤ w₁ x := by
  by_contra! h_neg
  obtain ⟨x₁, hx₁_cl, hx₁_lt⟩ := h_neg
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
    hΩ_bdd.isCompact_closure.exists_isMinOn ⟨x₁, hx₁_cl⟩ (hw₁_cont.sub hw₂_cont)
  have hx₀_diff_neg : w₁ x₀ - w₂ x₀ < 0 :=
    (isMinOn_iff.mp hx₀_min x₁ hx₁_cl).trans_lt (sub_neg.mpr hx₁_lt)
  have hx₀_lt : w₁ x₀ < w₂ x₀ := sub_neg.mp hx₀_diff_neg
  have hx₀_Ω : x₀ ∈ Ω := by
    by_contra hx₀_not
    have hx₀_fr : x₀ ∈ frontier Ω := ⟨hx₀_cl, by rwa [hΩ_open.interior_eq]⟩
    linarith [h_bdry x₀ hx₀_fr]
  have hw₂x₀ : 0 < w₂ x₀ := hw₂_pos x₀ hx₀_Ω
  have hnhds : Ω ∈ 𝓝 x₀ := hΩ_open.mem_nhds hx₀_Ω
  have hloc : IsLocalMin (w₁ - w₂) x₀ :=
    Filter.eventually_of_mem hnhds fun y hy ↦ isMinOn_iff.mp hx₀_min y (subset_closure hy)
  have hw₁_at : ContDiffAt ℝ 2 w₁ x₀ := hw₁_cd.contDiffAt hnhds
  have hw₂_at : ContDiffAt ℝ 2 w₂ x₀ := hw₂_cd.contDiffAt hnhds
  have hΔ_nonneg : 0 ≤ Δ (w₁ - w₂) x₀ :=
    TauCeti.laplacian_nonneg_of_isLocalMin (hw₁_at.sub hw₂_at) hloc
  have hΔ_sub : Δ (w₁ - w₂) x₀ = Δ w₁ x₀ - Δ w₂ x₀ :=
    hw₁_at.laplacian_sub hw₂_at
  have hrpow_le : (w₂ x₀) ^ (-s) ≤ (w₁ x₀) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (hw₁_pos x₀ hx₀_Ω) (by linarith [hw₂x₀]) (neg_nonpos.mpr hs)
  have hK_rpow : 0 ≤ K x₀ * ((w₁ x₀) ^ (-s) - (w₂ x₀) ^ (-s)) :=
    mul_nonneg (hK_pos x₀ hx₀_Ω).le (sub_nonneg.mpr hrpow_le)
  have hsup₀ := h_super x₀ hx₀_Ω
  have hsub₀ := h_sub x₀ hx₀_Ω
  have hμ_neg : μ * (w₁ x₀ - w₂ x₀) < 0 := mul_neg_of_pos_of_neg hμ hx₀_diff_neg
  linarith

/-- Whole-space comparison principle for positive $C^2(\mathbb{R}^N)$ sub- and supersolutions of
$-\Delta w + \mu w - K(x) w^{-s} = 0$ satisfying
$\liminf_{\|x\| \to \infty} (w_1(x) - w_2(x)) \ge 0$ in `EReal`. -/
theorem le_of_singularElliptic_sub_super_liminf {N : ℕ}
    {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ)
    {K w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hK_pos : ∀ x, 0 < K x)
    (hw₁_cd : ContDiff ℝ 2 w₁) (hw₂_cd : ContDiff ℝ 2 w₂)
    (hw₁_pos : ∀ x, 0 < w₁ x) (hw₂_pos : ∀ x, 0 < w₂ x)
    (h_super : ∀ x, 0 ≤ -Δ w₁ x + μ * w₁ x - K x * (w₁ x) ^ (-s))
    (h_sub : ∀ x, -Δ w₂ x + μ * w₂ x - K x * (w₂ x) ^ (-s) ≤ 0)
    (h_liminf : (0 : EReal) ≤
      Filter.liminf (fun x ↦ ((w₁ x - w₂ x : ℝ) : EReal))
        (Filter.cocompact (EuclideanSpace ℝ (Fin N)))) :
    ∀ x, w₂ x ≤ w₁ x := by
  rcases eq_or_ne N 0 with rfl | hN0
  · intro x
    have hΔ1 : Δ w₁ x = 0 := by
      simp [laplacian_eq_iteratedFDeriv_orthonormalBasis w₁ (EuclideanSpace.basisFun (Fin 0) ℝ)]
    have hΔ2 : Δ w₂ x = 0 := by
      simp [laplacian_eq_iteratedFDeriv_orthonormalBasis w₂ (EuclideanSpace.basisFun (Fin 0) ℝ)]
    by_contra! hlt
    have hrpow : (w₂ x) ^ (-s) ≤ (w₁ x) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (hw₁_pos x) hlt.le (neg_nonpos.mpr hs)
    have hK_rpow : 0 ≤ K x * ((w₁ x) ^ (-s) - (w₂ x) ^ (-s)) :=
      mul_nonneg (hK_pos x).le (sub_nonneg.mpr hrpow)
    have h1 := h_super x
    have h2 := h_sub x
    rw [hΔ1, neg_zero, zero_add] at h1
    rw [hΔ2, neg_zero, zero_add] at h2
    have hμ_neg : μ * (w₁ x - w₂ x) < 0 := mul_neg_of_pos_of_neg hμ (sub_neg.mpr hlt)
    linarith
  · have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    intro x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_liminf : ((-ε : ℝ) : EReal) <
        Filter.liminf (fun y ↦ ((w₁ y - w₂ y : ℝ) : EReal))
          (Filter.cocompact (EuclideanSpace ℝ (Fin N))) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (neg_neg_of_pos hε)) h_liminf
    have hev : ∀ᶠ y in Filter.cocompact (EuclideanSpace ℝ (Fin N)),
        ((-ε : ℝ) : EReal) < ((w₁ y - w₂ y : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf hlt_liminf
    obtain ⟨S, hScpt, hSsub⟩ := Filter.mem_cocompact.mp hev
    obtain ⟨R₀, hR₀⟩ := hScpt.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
    set R : ℝ := max (max R₀ (‖x‖ + 1)) 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h_out : ∀ y, R ≤ ‖y‖ → w₂ y ≤ w₁ y + ε := fun y hy ↦ by
      have hy_not_S : y ∉ S := fun hyS ↦ by
        have hyR₀ : ‖y‖ < R₀ := mem_ball_zero_iff.mp (hR₀ hyS)
        have hR₀_le : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      have hlt_er : ((-ε : ℝ) : EReal) < ((w₁ y - w₂ y : ℝ) : EReal) := hSsub hy_not_S
      have hlt_r : -ε < w₁ y - w₂ y := EReal.coe_lt_coe_iff.mp hlt_er
      linarith
    set cε : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ ε
    set w₁ε : EuclideanSpace ℝ (Fin N) → ℝ := w₁ + cε
    have hw₁ε_cd : ContDiff ℝ 2 w₁ε := hw₁_cd.add contDiff_const
    have h_super_ε : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R,
        0 ≤ -Δ w₁ε y + μ * w₁ε y - K y * (w₁ε y) ^ (-s) := fun y _ ↦ by
      have hΔ_eq : Δ w₁ε y = Δ w₁ y := by
        rw [(hw₁_cd.contDiffAt (x := y)).laplacian_add (contDiffAt_const (c := ε)),
          laplacian_const, Pi.zero_apply, add_zero]
      have hw_le : w₁ y ≤ w₁ε y := by simp [w₁ε, cε]; linarith
      have hrpow : (w₁ε y) ^ (-s) ≤ (w₁ y) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (hw₁_pos y) hw_le (neg_nonpos.mpr hs)
      have hKr : K y * (w₁ε y) ^ (-s) ≤ K y * (w₁ y) ^ (-s) :=
        mul_le_mul_of_nonneg_left hrpow (hK_pos y).le
      have hμ_le : μ * w₁ y ≤ μ * w₁ε y := mul_le_mul_of_nonneg_left hw_le hμ.le
      rw [hΔ_eq]
      linarith [h_super y]
    have hfr : frontier (ball (0 : EuclideanSpace ℝ (Fin N)) R) = sphere 0 R :=
      frontier_ball 0 hR_pos.ne'
    have h_bdry : ∀ y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin N)) R), w₂ y ≤ w₁ε y :=
      fun y hy ↦ h_out y (mem_sphere_zero_iff_norm.mp (hfr ▸ hy)).ge
    have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R := by
      rw [mem_ball_zero_iff]
      have h1 : ‖x‖ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    exact le_on_closure_of_singularElliptic_sub_super isOpen_ball isBounded_ball hs hμ
      (fun y _ ↦ hK_pos y) hw₁ε_cd.continuous.continuousOn hw₂_cd.continuous.continuousOn
      hw₁ε_cd.contDiffOn hw₂_cd.contDiffOn (fun y _ ↦ by simp [w₁ε, cε]; linarith [hw₁_pos y])
      (fun y _ ↦ hw₂_pos y) h_super_ε (fun y _ ↦ h_sub y) h_bdry x (subset_closure hx_ball)

/-- Whole-space comparison principle for positive $C^2(\mathbb{R}^N)$ sub- and supersolutions
vanishing along `Filter.cocompact`. -/
theorem le_of_singularElliptic_sub_super_tendsto_zero {N : ℕ}
    {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ)
    {K w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hK_pos : ∀ x, 0 < K x)
    (hw₁_cd : ContDiff ℝ 2 w₁) (hw₂_cd : ContDiff ℝ 2 w₂)
    (hw₁_pos : ∀ x, 0 < w₁ x) (hw₂_pos : ∀ x, 0 < w₂ x)
    (h_super : ∀ x, K x / (w₁ x) ^ s ≤ -Δ w₁ x + μ * w₁ x)
    (h_sub : ∀ x, -Δ w₂ x + μ * w₂ x ≤ K x / (w₂ x) ^ s)
    (hw₁_zero : Filter.Tendsto w₁ (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0))
    (hw₂_zero : Filter.Tendsto w₂ (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0)) :
    ∀ x, w₂ x ≤ w₁ x := by
  have h_diff_zero : Filter.Tendsto (fun x ↦ w₁ x - w₂ x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by
    simpa using hw₁_zero.sub hw₂_zero
  have h_ereal_zero : Filter.Tendsto (fun x ↦ ((w₁ x - w₂ x : ℝ) : EReal))
      (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds (0 : EReal)) := by
    simpa using EReal.tendsto_coe.mpr h_diff_zero
  have h_liminf : (0 : EReal) ≤
      Filter.liminf (fun x ↦ ((w₁ x - w₂ x : ℝ) : EReal))
        (Filter.cocompact (EuclideanSpace ℝ (Fin N))) := by
    rcases Filter.eq_or_neBot (Filter.cocompact (EuclideanSpace ℝ (Fin N))) with hbot | hne
    · simp [hbot, Filter.liminf, Filter.limsInf]
    · exact h_ereal_zero.liminf_eq.ge
  refine le_of_singularElliptic_sub_super_liminf hs hμ hK_pos hw₁_cd hw₂_cd hw₁_pos hw₂_pos
    (fun x ↦ ?_) (fun x ↦ ?_) h_liminf
  · rw [Real.rpow_neg (hw₁_pos x).le, ← div_eq_mul_inv]
    linarith [h_super x]
  · rw [Real.rpow_neg (hw₂_pos x).le, ← div_eq_mul_inv]
    linarith [h_sub x]

/-! ### 2. Explicit Laplacian identity and barrier estimates for $\Psi_{a,b}$ and $\Phi_a$ -/

private lemma hasGradientAt_phiBracket {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (phiBracket (N := N)) ((phiBracket x)⁻¹ • x) x := by
  have h_raw := (TauCeti.hasStrictFDerivAt_one_add_norm_sq_rpow
    (E := EuclideanSpace ℝ (Fin N)) (1 / 2) x).hasFDerivAt
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) = phiBracket :=
    funext fun y ↦ by rw [phiBracket_apply, Real.sqrt_eq_rpow]
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
  have htwo : (2 : ℝ) * (1 / 2) = 1 := by ring
  rw [hfun, hexp, htwo, one_smul] at h_raw
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h_raw using 1
  ext v
  rw [toDual_apply_apply, real_inner_smul_left, smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← phiBracket_apply]

private lemma norm_sq_gradient_phiBracket {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖∇ (phiBracket (N := N)) x‖ ^ 2 = 1 - 1 / (phiBracket x) ^ 2 := by
  have hφ_pos : 0 < phiBracket x := phiBracket_pos x
  have hgrad : ∇ (phiBracket (N := N)) x = (phiBracket x)⁻¹ • x :=
    (hasGradientAt_phiBracket x).gradient
  have hφ_sq : (phiBracket x) ^ 2 = 1 + ‖x‖ ^ 2 := phiBracket_sq x
  rw [hgrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le), mul_pow, inv_pow]
  field_simp [hφ_pos.ne']
  linarith

private lemma laplacian_phiBracket {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Δ (phiBracket (N := N)) x =
      ((N : ℝ) - 1) / phiBracket x + 1 / (phiBracket x) ^ 3 := by
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
  have hq_pos : 0 < q x := by dsimp only [q]; positivity
  have hq_cd : ContDiffAt ℝ 2 q x := (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (q x) := by
    have heq : Real.sqrt = fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
    rw [heq]
    exact contDiffAt_id.rpow_const_of_ne hq_pos.ne'
  have hcomp : phiBracket (N := N) = Real.sqrt ∘ q := funext fun y ↦ phiBracket_apply y
  have hΔ_comp := hsqrt_cd.laplacian_comp hq_cd
  rw [← hcomp] at hΔ_comp
  have hq_grad : ∇ q x = (2 : ℝ) • x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
    convert hf using 1
    ext v
    simp [toDual_apply_apply]
  have hq_lap : Δ q x = 2 * (N : ℝ) := by
    let c1 : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ 1
    let nsq : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖y‖ ^ 2
    have hq_eq : q = c1 + nsq := rfl
    rw [hq_eq, (contDiffAt_const (x := x) (c := (1 : ℝ))).laplacian_add
      ((contDiff_norm_sq ℝ).contDiffAt (x := x)), laplacian_const, Pi.zero_apply, zero_add,
      laplacian_norm_sq, finrank_euclideanSpace_fin]
  have hd1 : ∀ t : ℝ, 0 < t → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
    fun t ht ↦ by simpa using (hasDerivAt_id t).sqrt ht.ne'
  have hderiv1 : deriv Real.sqrt (q x) = 1 / (2 * phiBracket x) := by
    rw [(hd1 (q x) hq_pos).deriv, phiBracket_apply]
  have hderiv1_ev : deriv Real.sqrt =ᶠ[𝓝 (q x)] fun t ↦ 1 / (2 * Real.sqrt t) := by
    filter_upwards [Ioi_mem_nhds hq_pos] with t ht
    exact (hd1 t ht).deriv
  have hderiv2 : deriv (deriv Real.sqrt) (q x) = -(1 / (4 * (phiBracket x) ^ 3)) := by
    rw [hderiv1_ev.deriv_eq]
    have hd_two_sqrt : HasDerivAt (fun t ↦ 2 * Real.sqrt t)
        (2 * (1 / (2 * Real.sqrt (q x)))) (q x) := (hd1 (q x) hq_pos).const_mul 2
    have hd_inv : HasDerivAt (fun t ↦ (2 * Real.sqrt t)⁻¹)
        (-(2 * (1 / (2 * Real.sqrt (q x)))) / (2 * Real.sqrt (q x)) ^ 2) (q x) :=
      hd_two_sqrt.inv (by positivity)
    have hfun_inv : (fun t : ℝ ↦ 1 / (2 * Real.sqrt t)) = fun t ↦ (2 * Real.sqrt t)⁻¹ :=
      funext fun _ ↦ one_div _
    rw [hfun_inv, hd_inv.deriv]
    have hφ_eq : Real.sqrt (q x) = phiBracket x := (phiBracket_apply x).symm
    rw [hφ_eq]
    have hφ_pos : 0 < phiBracket x := phiBracket_pos x
    field_simp [hφ_pos.ne']
    ring
  have hφ_pos : 0 < phiBracket x := phiBracket_pos x
  have hφ_sq : (phiBracket x) ^ 2 = 1 + ‖x‖ ^ 2 := phiBracket_sq x
  rw [hΔ_comp, hderiv2, hderiv1, hq_grad, hq_lap, norm_smul, Real.norm_of_nonneg (by norm_num)]
  field_simp [hφ_pos.ne']
  nlinarith [hφ_sq]

/-- Explicit radial Laplacian identity for the smooth profile $\Psi_{a,b}$:
$$-\Delta \Psi_{a,b} + \lambda \Psi_{a,b}
  = \left(\lambda - b^2 + \frac{b(N - 2a - 1)}{\phi}
    + \frac{b^2 + a(N - a - 2)}{\phi^2} + \frac{b(2a + 1)}{\phi^3}
    + \frac{a(a + 2)}{\phi^4}\right) \Psi_{a,b}.$$ -/
theorem neg_laplacian_add_mul_psiProfile {N : ℕ} (a b lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    -Δ (psiProfile a b) x + lam * psiProfile a b x =
      (lam - b ^ 2 + b * ((N : ℝ) - 2 * a - 1) / phiBracket x +
        (b ^ 2 + a * ((N : ℝ) - a - 2)) / (phiBracket x) ^ 2 +
        b * (2 * a + 1) / (phiBracket x) ^ 3 +
        a * (a + 2) / (phiBracket x) ^ 4) * psiProfile a b x := by
  let F : ℝ → ℝ := fun t ↦ t ^ (-a) * Real.exp (-b * t)
  let F' : ℝ → ℝ := fun t ↦ -(a / t + b) * F t
  let F'' : ℝ → ℝ := fun t ↦ (a / t ^ 2 + (a / t + b) ^ 2) * F t
  have hF_deriv1 : ∀ t : ℝ, 0 < t → HasDerivAt F (F' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-a)) (-a * t ^ (-a - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (x := t) (p := -a) (Or.inl ht.ne')
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s)) (Real.exp (-b * t) * (-b * 1)) t :=
      ((hasDerivAt_id t).const_mul (-b)).exp
    refine (h1.mul h2).congr_deriv ?_
    have hpow : t ^ (-a - 1) = t ^ (-a) / t := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
    dsimp only [F', F]
    rw [hpow]
    field_simp [ht.ne']
    ring
  have hF_deriv2 : ∀ t : ℝ, 0 < t → HasDerivAt F' (F'' t) t := fun t ht ↦ by
    have h_coeff : HasDerivAt (fun s : ℝ ↦ -(a / s + b)) (a / t ^ 2) t := by
      have hd_inv : HasDerivAt (fun s : ℝ ↦ a * s⁻¹) (a * (-(t ^ 2)⁻¹)) t :=
        ((hasDerivAt_inv ht.ne').const_mul a)
      have h_eq : (fun s : ℝ ↦ -(a / s + b)) = fun s : ℝ ↦ -(a * s⁻¹ + b) :=
        funext fun _ ↦ by rw [div_eq_mul_inv]
      rw [h_eq]
      refine ((hd_inv.add_const b).neg).congr_deriv ?_
      field_simp [ht.ne']
    refine (h_coeff.mul (hF_deriv1 t ht)).congr_deriv ?_
    dsimp only [F'', F']
    ring
  set φ : ℝ := phiBracket x
  have hφ_pos : 0 < φ := phiBracket_pos x
  have hF_cd : ContDiffAt ℝ 2 F φ := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (-a)) φ :=
      contDiffAt_id.rpow_const_of_ne hφ_pos.ne'
    have h2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (-b * t)) φ :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    exact h1.mul h2
  have hφ_cd : ContDiffAt ℝ 2 (phiBracket (N := N)) x :=
    (contDiff_phiBracket.of_le (by simp)).contDiffAt
  have hcomp_eq : psiProfile (N := N) a b = F ∘ phiBracket :=
    funext fun y ↦ psiProfile_apply a b y
  have hΔ := hF_cd.laplacian_comp hφ_cd
  rw [← hcomp_eq] at hΔ
  have hd1_eq : deriv F φ = F' φ := (hF_deriv1 φ hφ_pos).deriv
  have hd1_ev : deriv F =ᶠ[𝓝 φ] F' := by
    filter_upwards [Ioi_mem_nhds hφ_pos] with t ht
    exact (hF_deriv1 t ht).deriv
  have hd2_eq : deriv (deriv F) φ = F'' φ := by
    rw [hd1_ev.deriv_eq]
    exact (hF_deriv2 φ hφ_pos).deriv
  have hFφ : F φ = psiProfile a b x := (psiProfile_apply a b x).symm
  rw [hΔ, hd1_eq, hd2_eq, norm_sq_gradient_phiBracket, laplacian_phiBracket]
  dsimp only [F', F'']
  rw [hFφ]
  change -(((a / φ ^ 2 + (a / φ + b) ^ 2) * psiProfile a b x) * (1 - 1 / φ ^ 2) +
      (-(a / φ + b) * psiProfile a b x) * (((N : ℝ) - 1) / φ + 1 / φ ^ 3)) +
      lam * psiProfile a b x =
    (lam - b ^ 2 + b * ((N : ℝ) - 2 * a - 1) / φ +
      (b ^ 2 + a * ((N : ℝ) - a - 2)) / φ ^ 2 +
      b * (2 * a + 1) / φ ^ 3 + a * (a + 2) / φ ^ 4) * psiProfile a b x
  field_simp [hφ_pos.ne']
  ring

/-- Upper and lower barrier inequalities for $-\Delta \Psi_{a,b} + \lambda \Psi_{a,b}$ when
$N \ge 1$, $a, b \ge 0$, and $\lambda > \max\{2a + 2(a+b)^2,\, N(a+b)\}$. -/
theorem psiProfile_operator_bounds {N : ℕ} (hN : 1 ≤ N) {a b lam : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam : max (2 * a + 2 * (a + b) ^ 2) ((N : ℝ) * (a + b)) < lam)
    (x : EuclideanSpace ℝ (Fin N)) :
    (lam / 2) * psiProfile a b x ≤ -Δ (psiProfile a b) x + lam * psiProfile a b x ∧
      -Δ (psiProfile a b) x + lam * psiProfile a b x ≤ 2 * lam * psiProfile a b x := by
  rw [neg_laplacian_add_mul_psiProfile]
  set φ : ℝ := phiBracket x
  have hφ1 : 1 ≤ φ := one_le_phiBracket x
  have hφ_pos : 0 < φ := phiBracket_pos x
  have hψ_pos : 0 < psiProfile a b x := psiProfile_pos a b x
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlam1 : 2 * a + 2 * (a + b) ^ 2 < lam := (le_max_left _ _).trans_lt hlam
  have hlam2 : (N : ℝ) * (a + b) < lam := (le_max_right _ _).trans_lt hlam
  set Q : ℝ := lam - b ^ 2 + b * ((N : ℝ) - 2 * a - 1) / φ +
    (b ^ 2 + a * ((N : ℝ) - a - 2)) / φ ^ 2 +
    b * (2 * a + 1) / φ ^ 3 + a * (a + 2) / φ ^ 4
  have hφ2_ge1 : 1 ≤ φ ^ 2 := by nlinarith
  have hφ4_pos : 0 < φ ^ 4 := by positivity
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hψ_pos.le
    have hQ_sub : Q - (lam - (a + b) ^ 2 - a) =
        (b * ((N : ℝ) - 1) * φ ^ 3 + 2 * a * b * φ ^ 3 * (φ - 1) +
          (a * (a + 1) * (φ ^ 2 - 1) + b ^ 2 + a * ((N : ℝ) - 1)) * φ ^ 2 +
          b * (2 * a + 1) * φ + a * (a + 2)) / φ ^ 4 := by
      dsimp only [Q]
      field_simp [hφ_pos.ne']
      ring
    have hnum_nn : 0 ≤ b * ((N : ℝ) - 1) * φ ^ 3 + 2 * a * b * φ ^ 3 * (φ - 1) +
        (a * (a + 1) * (φ ^ 2 - 1) + b ^ 2 + a * ((N : ℝ) - 1)) * φ ^ 2 +
        b * (2 * a + 1) * φ + a * (a + 2) := by
      have h1 : 0 ≤ (N : ℝ) - 1 := by linarith
      have h2 : 0 ≤ φ - 1 := by linarith
      have h3 : 0 ≤ φ ^ 2 - 1 := by linarith
      positivity
    have hQ_lower : lam - (a + b) ^ 2 - a ≤ Q := by
      have hdiv : 0 ≤ Q - (lam - (a + b) ^ 2 - a) := by
        rw [hQ_sub]
        exact div_nonneg hnum_nn hφ4_pos.le
      linarith
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ hψ_pos.le
    have hQ_upper_diff : (lam + (N : ℝ) * (a + b)) - Q =
        (b * (N : ℝ) * φ ^ 3 * (φ - 1) + b * (2 * a + 1) * φ * (φ ^ 2 - 1) +
          b ^ 2 * φ ^ 2 * (φ ^ 2 - 1) + a * (N : ℝ) * φ ^ 2 * (φ ^ 2 - 1) +
          a * (a + 2) * (φ ^ 2 - 1)) / φ ^ 4 := by
      dsimp only [Q]
      field_simp [hφ_pos.ne']
      ring
    have hnum_nn : 0 ≤ b * (N : ℝ) * φ ^ 3 * (φ - 1) + b * (2 * a + 1) * φ * (φ ^ 2 - 1) +
        b ^ 2 * φ ^ 2 * (φ ^ 2 - 1) + a * (N : ℝ) * φ ^ 2 * (φ ^ 2 - 1) +
        a * (a + 2) * (φ ^ 2 - 1) := by
      have h1 : 0 ≤ (N : ℝ) := by linarith
      have h2 : 0 ≤ φ - 1 := by linarith
      have h3 : 0 ≤ φ ^ 2 - 1 := by linarith
      positivity
    have hQ_upper : Q ≤ lam + (N : ℝ) * (a + b) := by
      have hdiv : 0 ≤ (lam + (N : ℝ) * (a + b)) - Q := by
        rw [hQ_upper_diff]
        exact div_nonneg hnum_nn hφ4_pos.le
      linarith
    linarith

/-- Pointwise upper bound $-\Delta \Phi_a + \lambda \Phi_a \le (\lambda + N a) \Phi_a$ valid for
every $N \ge 1$, $a \ge 0$, and arbitrary $\lambda > 0$. -/
theorem neg_laplacian_add_mul_phiProfile_le {N : ℕ} (hN : 1 ≤ N) {a lam : ℝ}
    (ha : 0 ≤ a) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin N)) :
    -Δ (phiProfile a) x + lam * phiProfile a x ≤ (lam + (N : ℝ) * a) * phiProfile a x := by
  have _hlam : 0 < lam := hlam
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [phiProfile_eq_psiProfile_zero, neg_laplacian_add_mul_psiProfile]
  set φ : ℝ := phiBracket x
  have hφ1 : 1 ≤ φ := one_le_phiBracket x
  have hφ_pos : 0 < φ := phiBracket_pos x
  have hψ_pos : 0 < psiProfile a 0 x := psiProfile_pos a 0 x
  refine mul_le_mul_of_nonneg_right ?_ hψ_pos.le
  set Q₀ : ℝ := lam - (0 : ℝ) ^ 2 + 0 * ((N : ℝ) - 2 * a - 1) / φ +
    ((0 : ℝ) ^ 2 + a * ((N : ℝ) - a - 2)) / φ ^ 2 +
    0 * (2 * a + 1) / φ ^ 3 + a * (a + 2) / φ ^ 4
  have hdiff : (lam + (N : ℝ) * a) - Q₀ =
      (a * ((N : ℝ) - 1) * φ ^ 2 * (φ ^ 2 - 1) + a * φ ^ 2 * (φ ^ 2 - 1) +
        a * (a + 2) * (φ ^ 2 - 1)) / φ ^ 4 := by
    dsimp only [Q₀]
    field_simp [hφ_pos.ne']
    ring
  have hφ2 : 0 ≤ φ ^ 2 - 1 := by nlinarith
  have hN_sub : 0 ≤ (N : ℝ) - 1 := by linarith [hN1]
  have hnum : 0 ≤ a * ((N : ℝ) - 1) * φ ^ 2 * (φ ^ 2 - 1) + a * φ ^ 2 * (φ ^ 2 - 1) +
      a * (a + 2) * (φ ^ 2 - 1) := by positivity
  have hdiv : 0 ≤ (lam + (N : ℝ) * a) - Q₀ := by
    rw [hdiff]
    exact div_nonneg hnum (by positivity)
  linarith

/-! ### 3. Nonexistence counterexample at $a = 0, b = 0$ -/

/-- At $(a, b) = (0, 0)$ with constant weight $K \equiv 1$, the local Hölder regularity,
asymptotic weight, and spectral parameter conditions hold for every $N \ge 1$,
$\gamma \in \mathbb{R}_{\ge 0}$, $s \ge 0$, and $\mu > 0$, yet $-\Delta w + \mu w = w^{-s}$ admits
no positive classical solution vanishing at infinity. -/
theorem not_exists_isSingularEllipticSolution_const_one {N : ℕ} (hN : 1 ≤ N)
    (γ : ℝ≥0) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    IsLocHolder γ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) ∧
      AsympEquiv (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) (expPowerWeight 0 0) ∧
      max (2 * (0 : ℝ) / (1 + s) + 2 * (((0 : ℝ) + 0) / (1 + s)) ^ 2)
          ((N : ℝ) * (((0 : ℝ) + 0) / (1 + s))) < μ ∧
      ¬ ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
          IsSingularEllipticSolution μ s (fun _ ↦ 1) w := by
  refine ⟨IsLocHolder.const γ 1, ?_, ?_, ?_⟩
  · have h_eq : (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) = expPowerWeight 0 0 := by
      ext x
      simp [expPowerWeight_apply]
    rw [h_eq]
    exact AsympEquiv.refl_of_pos (expPowerWeight_pos 0 0)
  · simp [hμ]
  · rintro ⟨w, hw⟩
    rw [isSingularEllipticSolution_iff] at hw
    obtain ⟨hw_cd, hw_pos, hw_pde, hw_zero⟩ := hw
    have hs1_pos : 0 < 1 + s := by linarith
    set c₀ : ℝ := μ ^ (-1 / (1 + s))
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hμ _
    have hc₀_pow : μ * c₀ = c₀ ^ (-s) := by
      dsimp only [c₀]
      have h1 : μ = μ ^ (1 : ℝ) := (Real.rpow_one μ).symm
      calc
        μ * μ ^ (-1 / (1 + s)) = μ ^ (1 : ℝ) * μ ^ (-1 / (1 + s)) := by rw [← h1]
        _ = μ ^ ((1 : ℝ) + (-1 / (1 + s))) := (Real.rpow_add hμ _ _).symm
        _ = μ ^ ((-1 / (1 + s)) * (-s)) := by
          congr 1
          field_simp [hs1_pos.ne']
          ring
        _ = (μ ^ (-1 / (1 + s))) ^ (-s) := Real.rpow_mul hμ.le _ _
    obtain ⟨R, hR_pos, hR_decay⟩ :=
      (tendsto_cocompact_nhds_zero_iff.mp hw_zero) (c₀ / 2) (half_pos hc₀_pos)
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    set x_star : EuclideanSpace ℝ (Fin N) := R • e₀
    have hx_star_norm : ‖x_star‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he₀_norm, mul_one]
    have hwx_star : w x_star < c₀ / 2 := by
      have habs := hR_decay x_star hx_star_norm.ge
      rwa [abs_of_pos (hw_pos x_star)] at habs
    set M : ℝ := Real.sqrt (2 * (N : ℝ) / μ + 1)
    have hM_sq : M ^ 2 = 2 * (N : ℝ) / μ + 1 := Real.sq_sqrt (by positivity)
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
    let q : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ (c₀ / 2) * (1 - ‖x - x_star‖ ^ 2 / M ^ 2)
    have hq_cd : ContDiff ℝ 2 q :=
      contDiff_const.mul (contDiff_const.sub
        (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (M ^ 2)))
    obtain ⟨y₀, hy₀_cb, hy₀_max⟩ :=
      (isCompact_closedBall x_star M).exists_isMaxOn
        ⟨x_star, mem_closedBall_self hM_pos.le⟩
        (hq_cd.sub hw_cd).continuous.continuousOn
    have h_at_center : 0 < (q - w) x_star := by
      change 0 < (c₀ / 2) * (1 - ‖x_star - x_star‖ ^ 2 / M ^ 2) - w x_star
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero, mul_one]
      linarith
    have hy₀_val_pos : 0 < (q - w) y₀ :=
      h_at_center.trans_le (isMaxOn_iff.mp hy₀_max x_star (mem_closedBall_self hM_pos.le))
    have hy₀_ball : y₀ ∈ ball x_star M := by
      rcases eq_or_lt_of_le (mem_closedBall.mp hy₀_cb) with hdist | hlt
      · have hq_zero : q y₀ = 0 := by
          dsimp only [q]
          rw [← dist_eq_norm, hdist, div_self (pow_ne_zero 2 hM_pos.ne'), sub_self, mul_zero]
        have hneg : (q - w) y₀ < 0 := by
          change q y₀ - w y₀ < 0
          linarith [hw_pos y₀]
        linarith
      · exact mem_ball.mpr hlt
    have hwy₀_lt : w y₀ < c₀ / 2 := by
      have hq_le : q y₀ ≤ c₀ / 2 := by
        dsimp only [q]
        have hnn : 0 ≤ ‖y₀ - x_star‖ ^ 2 / M ^ 2 := by positivity
        nlinarith
      change 0 < q y₀ - w y₀ at hy₀_val_pos
      linarith
    have hloc_max : IsLocalMax (q - w) y₀ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy₀_ball) fun z hz ↦
        isMaxOn_iff.mp hy₀_max z (ball_subset_closedBall hz)
    have hΔ_diff_le : Δ (q - w) y₀ ≤ 0 :=
      TauCeti.laplacian_nonpos_of_isLocalMax (hq_cd.sub hw_cd).contDiffAt hloc_max
    have hΔ_sub : Δ (q - w) y₀ = Δ q y₀ - Δ w y₀ :=
      hq_cd.contDiffAt.laplacian_sub hw_cd.contDiffAt
    have hΔq : Δ q y₀ = -(c₀ * (N : ℝ)) / M ^ 2 := by
      let c_const : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ c₀ / 2
      let nsq_scaled : EuclideanSpace ℝ (Fin N) → ℝ :=
        (c₀ / (2 * M ^ 2)) • fun z ↦ ‖z‖ ^ 2
      let q₀ : EuclideanSpace ℝ (Fin N) → ℝ := c_const - nsq_scaled
      have hc_cd : ContDiffAt ℝ 2 c_const (y₀ + -x_star) := contDiffAt_const
      have hnsq_cd : ContDiffAt ℝ 2 nsq_scaled (y₀ + -x_star) :=
        (contDiff_norm_sq ℝ).contDiffAt.const_smul (c₀ / (2 * M ^ 2))
      have hq_shift : q = fun z ↦ q₀ (z + -x_star) := by
        ext z
        dsimp only [q, q₀, c_const, nsq_scaled, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← sub_eq_add_neg]
        ring
      rw [hq_shift, congrFun (TauCeti.laplacian_comp_add_right q₀ (-x_star)) y₀]
      change Δ (c_const - nsq_scaled) (y₀ + -x_star) = -(c₀ * (N : ℝ)) / M ^ 2
      rw [hc_cd.laplacian_sub hnsq_cd, laplacian_const, Pi.zero_apply]
      dsimp only [nsq_scaled]
      rw [laplacian_smul _ ((contDiff_norm_sq ℝ).contDiffAt (x := y₀ + -x_star)), smul_eq_mul,
        laplacian_norm_sq, finrank_euclideanSpace_fin]
      field_simp [hM_pos.ne']
      ring
    have hwy₀_rpow : c₀ ^ (-s) ≤ (w y₀) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (hw_pos y₀) (by linarith) (neg_nonpos.mpr hs)
    have hΔw : Δ w y₀ < -(μ * c₀ / 2) := by
      have hpde := hw_pde y₀
      rw [div_eq_mul_inv, one_mul, ← Real.rpow_neg (hw_pos y₀).le] at hpde
      have h1 : Δ w y₀ = μ * w y₀ - (w y₀) ^ (-s) := by linarith
      have h2 : μ * w y₀ < μ * (c₀ / 2) := mul_lt_mul_of_pos_left hwy₀_lt hμ
      linarith [hc₀_pow]
    have hineq : -(c₀ * (N : ℝ)) / M ^ 2 < -(μ * c₀ / 2) := by linarith
    have hmul : -(c₀ * (N : ℝ)) < -(μ * c₀ / 2) * M ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hM_pos)).mp hineq
    have hM_lt : M ^ 2 < 2 * (N : ℝ) / μ := by
      have h1 : μ * c₀ * M ^ 2 < 2 * c₀ * (N : ℝ) := by linarith
      have h2 : M ^ 2 * μ < 2 * (N : ℝ) := by nlinarith [hc₀_pos]
      exact (lt_div_iff₀ hμ).mpr h2
    linarith [hM_sq]

end Papers.arxiv_2506_12426

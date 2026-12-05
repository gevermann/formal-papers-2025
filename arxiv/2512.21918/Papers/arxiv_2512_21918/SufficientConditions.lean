module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misir J. Mardanov, Telman K. Melikov, Samin
   T. Malik, "On sufficient conditions in the classical problem of the calculus of variations",
   arXiv:2512.21918, https://arxiv.org/abs/2512.21918. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2512_21918.FunctionalIncrements
public import Papers.arxiv_2512_21918.WeierstrassLegendre

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sufficient Conditions for Weak, Strong, and Absolute Minima

This module formalizes the main theorems and corollaries of Sections 4 and 5 of Mardanov,
Melikov, and Malik, *"On sufficient conditions in the classical problem of the calculus of
variations"*, `arXiv:2512.21918v1`:

- **Theorem 4.1**: First-order differential-inequality sufficient conditions (in all three forms:
  absolute minimum, strong local minimum, and weak local minimum) using a symmetric piecewise-`C¹`
  operator family `Q : ℝ → E →L[ℝ] E` on `[t₀, t₁)` satisfying the terminal boundary-limit
  condition `(3.2)` (`isAbsMin_of_firstOrder_riccati_ineq`,
  `isStrongLocalMin_of_firstOrder_riccati_ineq`, `isWeakLocalMin_of_firstOrder_riccati_ineq`).
- **Theorem 4.2**: Second-order differential-inequality sufficient conditions (in all three forms:
  absolute minimum, strong local minimum, and weak local minimum) involving `hessX L`
  (`isAbsMin_of_secondOrder_riccati_ineq`, `isStrongLocalMin_of_secondOrder_riccati_ineq`,
  `isWeakLocalMin_of_secondOrder_riccati_ineq`).
- **Theorem 4.3**: Sufficiency of the global (resp. local) Weierstrass condition for integrands
  linear in the state variable `L(t, x, y) = L₀(t, y) + ⟪q(t), x⟫_ℝ`
  (`isAbsMin_of_linearState_weierstrass`, `isWeakLocalMin_of_linearState_weierstrass`).
- **Theorem 4.4**: Sufficiency of the global (resp. strong local, weak local) Weierstrass condition
  combined with second-order convexity in `x` for separable integrands
  `L(t, x, y) = L₀(t, y) + L₁(t, x)` (`isAbsMin_of_separable_weierstrass_convex`,
  `isStrongLocalMin_of_separable_weierstrass_convex`,
  `isWeakLocalMin_of_separable_weierstrass_convex`).
- **Corollary 4.1**: Exact equivalence of the Weierstrass condition and absolute (resp. weak local)
  minimality for extremals of integrands linear in the state variable
  (`isAbsMin_iff_weierstrassAlong_nonneg_of_linearState`,
  `isWeakLocalMin_iff_weierstrassAlong_nonneg_of_linearState`).
- **Section 5 Quadratic / Riccati Specialization**: exact specialization of Theorem 4.2 to
  quadratic integrands `L(t, x, y) = ⟪A(t) y, y⟫_ℝ + 2 ⟪B(t) y, x⟫_ℝ + ⟪C(t) x, x⟫_ℝ` and the
  associated Riccati operator differential equation/inequality
  (`quadraticLagrangian`, `secondOrderSufficientExpr_quadraticLagrangian`,
  `isAbsMin_of_quadratic_riccati_ineq`, `isAbsMin_of_riccati_eq`).

## Main declarations

* `Papers.arxiv_2512_21918.isAbsMin_of_firstOrder_riccati_ineq`: Theorem 4.1 (absolute).
* `Papers.arxiv_2512_21918.isStrongLocalMin_of_firstOrder_riccati_ineq`: Theorem 4.1 (strong).
* `Papers.arxiv_2512_21918.isWeakLocalMin_of_firstOrder_riccati_ineq`: Theorem 4.1 (weak).
* `Papers.arxiv_2512_21918.isAbsMin_of_secondOrder_riccati_ineq`: Theorem 4.2 (absolute).
* `Papers.arxiv_2512_21918.isStrongLocalMin_of_secondOrder_riccati_ineq`: Theorem 4.2 (strong).
* `Papers.arxiv_2512_21918.isWeakLocalMin_of_secondOrder_riccati_ineq`: Theorem 4.2 (weak).
* `Papers.arxiv_2512_21918.isAbsMin_of_linearState_weierstrass`: Theorem 4.3 (absolute).
* `Papers.arxiv_2512_21918.isWeakLocalMin_of_linearState_weierstrass`: Theorem 4.3 (weak).
* `Papers.arxiv_2512_21918.isAbsMin_of_separable_weierstrass_convex`: Theorem 4.4 (absolute).
* `Papers.arxiv_2512_21918.isStrongLocalMin_of_separable_weierstrass_convex`:
  Theorem 4.4 (strong).
* `Papers.arxiv_2512_21918.isWeakLocalMin_of_separable_weierstrass_convex`: Theorem 4.4 (weak).
* `Papers.arxiv_2512_21918.isAbsMin_iff_weierstrassAlong_nonneg_of_linearState`: Corollary 4.1(a).
* `Papers.arxiv_2512_21918.isWeakLocalMin_iff_weierstrassAlong_nonneg_of_linearState`:
  Corollary 4.1(b).
* `Papers.arxiv_2512_21918.quadraticLagrangian`: Section 5 quadratic integrand.
* `Papers.arxiv_2512_21918.isAbsMin_of_riccati_eq`: Section 5 Riccati sufficiency.

## Source correspondence

Formalizes Section 4 (Theorems 4.1, 4.2, 4.3, 4.4, and Corollary 4.1; equations `(4.1)`--`(4.5)`)
and Section 5 Riccati specialization of
`elsarticle-template_09.tex` (`arXiv:2512.21918v1`).
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2512_21918

section MainSufficientConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Helper: any predicate holding on `Ioo t₀ t₁ \ (τ : Set ℝ)` for a finite set `τ` holds almost
everywhere on `Ioc t₀ t₁`. -/
private theorem ae_restrict_Ioc_of_forall_sdiff_Ioo {t₀ t₁ : ℝ} (τ : Finset ℝ) {P : ℝ → Prop}
    (hP : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioc t₀ t₁)), P t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnot : ∀ᵐ t ∂volume, t ∉ ((τ ∪ {t₁} : Finset ℝ) : Set ℝ) :=
    (τ ∪ {t₁}).finite_toSet.countable.ae_notMem volume
  filter_upwards [hnot] with t htnot htIoc
  simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff, not_or] at htnot
  exact hP t ⟨⟨htIoc.1, lt_of_le_of_ne htIoc.2 htnot.2⟩, htnot.1⟩

/-- Helper: interval integrability of the quadratic-shift integrand for `x` and `xbar`. -/
private theorem intervalIntegrable_quadraticShift_diff {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q) :
    let dx : ℝ → E := fun t ↦ x t - xbar t
    IntervalIntegrable
      (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
        ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
        L t (xbar t) (deriv xbar t)) volume t₀ t₁ := by
  intro dx
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar
  obtain ⟨hint_q, _⟩ := integral_quadratic_boundary_limit_eq_zero ht hQ hdx_adm
  have hint_Lx : IntervalIntegrable (fun t ↦ L t (x t) (deriv x t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hL.1 hx.1
  have hint_Lxbar : IntervalIntegrable (fun t ↦ L t (xbar t) (deriv xbar t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hL.1 hxbar.1
  obtain ⟨τ₁, -, -, hdiff_x, _⟩ := hx.1.exists_corners ht
  obtain ⟨τ₂, -, -, hdiff_xbar, _⟩ := hxbar.1.exists_corners ht
  have hae_Lx : ∀ᵐ t ∂volume, t ∈ uIoc t₀ t₁ →
      L t (x t) (deriv x t) = L t (xbar t + dx t) (deriv xbar t + deriv dx t) := by
    have hS : ∀ᵐ t ∂volume, t ∉ ((τ₁ ∪ τ₂ ∪ {t₁} : Finset ℝ) : Set ℝ) :=
      (τ₁ ∪ τ₂ ∪ {t₁}).finite_toSet.countable.ae_notMem volume
    rw [uIoc_of_le ht.le]
    filter_upwards [hS] with t htS htIoc
    simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff, not_or] at htS
    have htIoo : t ∈ Ioo t₀ t₁ := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htS.2⟩
    have hd_eq : deriv dx t = deriv x t - deriv xbar t :=
      deriv_sub (hdiff_x t ⟨htIoo, htS.1.1⟩) (hdiff_xbar t ⟨htIoo, htS.1.2⟩)
    simp only [dx, add_sub_cancel, hd_eq]
  have hint_Lx' : IntervalIntegrable
      (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t)) volume t₀ t₁ :=
    hint_Lx.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae_Lx)
  have hcomb :
      (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
        ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
        L t (xbar t) (deriv xbar t)) =
      fun t ↦ (L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
        (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
        L t (xbar t) (deriv xbar t) := by
    funext t
    ring
  rw [hcomb]
  exact (hint_Lx'.add hint_q).sub hint_Lxbar

/-- Helper comparison lemma: if `0 ≤ firstOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t)`
for almost every `t ∈ (t₀, t₁]` and every `θ ∈ (0, 1)`, then
`action L t₀ t₁ x ≥ action L t₀ t₁ xbar`. -/
private theorem action_ge_of_ae_firstOrderSufficientExpr {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar x : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioc t₀ t₁)),
      ∀ θ ∈ Ioo (0 : ℝ) 1,
        0 ≤ firstOrderSufficientExpr L Q xbar t θ (deriv (fun s ↦ x s - xbar s) t)
          (x t - xbar t)) :
    action L t₀ t₁ x ≥ action L t₀ t₁ xbar := by
  let dx : ℝ → E := fun s ↦ x s - xbar s
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar.1
  have hincr := action_sub_eq_quadratic_shift ht hL hQ hx hxbar.1
  dsimp only at hincr
  let inc : ℝ → ℝ := fun t ↦
    L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
      ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
      L t (xbar t) (deriv xbar t)
  let fv : ℝ → ℝ := fun t ↦
    ⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
      ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ
  have hint_inc : IntervalIntegrable inc volume t₀ t₁ :=
    intervalIntegrable_quadraticShift_diff ht hL hx hxbar.1 hQ
  have hint_fv : IntervalIntegrable fv volume t₀ t₁ :=
    intervalIntegrable_firstVariation ht hL hxbar.1.1 hdx_adm.1
  have hfv_zero : ∫ t in t₀..t₁, fv t = 0 := by
    simpa [fv, firstVariation_def] using hxbar.2 dx hdx_adm
  have hsub_int : action L t₀ t₁ x - action L t₀ t₁ xbar =
      ∫ t in t₀..t₁, (inc t - fv t) := by
    rw [hincr, ← sub_zero (∫ t in t₀..t₁, inc t), ← hfv_zero,
      ← intervalIntegral.integral_sub hint_inc hint_fv]
  have hae_nonneg : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), 0 ≤ inc t - fv t := by
    have hmeas_eq : volume.restrict (Ioc t₀ t₁) = volume.restrict (Icc t₀ t₁) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc
    rw [← hmeas_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t htIoc ht_expr
    obtain ⟨θ, hθmem, hpt⟩ := firstOrder_weierstrass_pointwise L t (xbar t) (dx t)
      (deriv xbar t) (deriv dx t)
      (fun x' ↦ hL.2.2.2.1 t (Ioc_subset_Icc_self htIoc) x' (deriv xbar t + deriv dx t))
      (Q t) (deriv Q t)
    have hdiff_eq : inc t - fv t =
        firstOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
      dsimp [inc, fv]
      rw [firstOrderSufficientExpr_def, weierstrassAlong_eq_weierstrassE]
      linarith [hpt]
    rw [hdiff_eq]
    exact ht_expr θ hθmem
  have hpos := intervalIntegral.integral_nonneg_of_ae_restrict ht.le hae_nonneg
  linarith [hsub_int, hpos]

/-- First-order absolute-minimum sufficient condition: if `xbar ∈ D` is an extremal of a `C¹`
variational problem and there exists a symmetric operator family `Q` on `[t₀, t₁)` satisfying
`HasBoundaryLimitCondition` such that `firstOrderSufficientExpr L Q xbar t θ ξ η ≥ 0` holds away
from a finite exceptional set for all `θ ∈ (0, 1)` and all `ξ, η : E`, then `xbar` is an absolute
minimum. -/
theorem isAbsMin_of_firstOrder_riccati_ineq {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    (hineq : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ ξ η : E, 0 ≤ firstOrderSufficientExpr L Q xbar t θ ξ η) :
    IsAbsMin L t₀ t₁ x₀ x₁ xbar := by
  refine ⟨hxbar.1, fun x hx ↦ ?_⟩
  refine action_ge_of_ae_firstOrderSufficientExpr ht hL hxbar hx hQ ?_
  exact ae_restrict_Ioc_of_forall_sdiff_Ioo τ fun t htmem θ hθmem ↦
    hineq t htmem θ hθmem _ _

/-- First-order strong-local-minimum sufficient condition: if `xbar ∈ D` is an extremal of a `C¹`
variational problem and there exist a symmetric operator family `Q` on `[t₀, t₁)` satisfying
`HasBoundaryLimitCondition` and `δ > 0` such that `firstOrderSufficientExpr L Q xbar t θ ξ η ≥ 0`
holds away from a finite exceptional set for all `θ ∈ (0, 1)`, all `ξ : E`, and all
`η ∈ closedBall 0 δ`, then `xbar` is a strong local minimum. -/
theorem isStrongLocalMin_of_firstOrder_riccati_ineq {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    {δ : ℝ} (hδpos : 0 < δ)
    (hineq : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ ξ : E, ∀ η ∈ closedBall (0 : E) δ, 0 ≤ firstOrderSufficientExpr L Q xbar t θ ξ η) :
    IsStrongLocalMin L t₀ t₁ x₀ x₁ xbar := by
  refine ⟨hxbar.1, δ, hδpos, fun x hx hsup ↦ ?_⟩
  have hcont_dx : ContinuousOn (fun t ↦ x t - xbar t) (Icc t₀ t₁) :=
    uIcc_of_le ht.le ▸ (hx.1.sub hxbar.1.1).continuousOn
  refine action_ge_of_ae_firstOrderSufficientExpr ht hL hxbar hx hQ ?_
  refine ae_restrict_Ioc_of_forall_sdiff_Ioo τ fun t htmem θ hθmem ↦
    hineq t htmem θ hθmem _ _ ?_
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_supNormOn hcont_dx (Ioo_subset_Icc_self htmem.1)).trans hsup

omit [CompleteSpace E] in
/-- Helper: transferring an `L^∞` velocity bound `essSupNormOn t₀ t₁ (deriv x - deriv xbar) ≤ δ`
to a pointwise bound on `deriv (x - xbar)` away from a finite corner set. -/
private theorem essSupNormOn_deriv_sub_le {t₀ t₁ δ : ℝ} (ht : t₀ < t₁) (hδpos : 0 < δ)
    {x xbar : ℝ → E} (hx : IsPiecewiseSmooth t₀ t₁ x) (hxbar : IsPiecewiseSmooth t₀ t₁ xbar)
    (h1 : essSupNormOn t₀ t₁ (fun t ↦ deriv x t - deriv xbar t) ≤ δ) :
    ∃ τd : Finset ℝ, ∀ t ∈ Ioo t₀ t₁ \ (τd : Set ℝ),
      ‖deriv (fun s ↦ x s - xbar s) t‖ ≤ δ := by
  let dx : ℝ → E := fun t ↦ x t - xbar t
  have hdx_pc : IsPiecewiseSmooth t₀ t₁ dx := hx.sub hxbar
  obtain ⟨τ₁, -, -, hdiff_x, _⟩ := hx.exists_corners ht
  obtain ⟨τ₂, -, -, hdiff_xbar, _⟩ := hxbar.exists_corners ht
  have hae_d : (fun t ↦ deriv dx t) =ᵐ[volume.restrict (Icc t₀ t₁)]
      (fun t ↦ deriv x t - deriv xbar t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(τ₁ ∪ τ₂ ∪ {t₀, t₁} : Finset ℝ).finite_toSet.countable.ae_notMem volume]
      with t htnot htIcc
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union,
      mem_insert_iff, mem_singleton_iff, not_or] at htnot
    have htIoo : t ∈ Ioo t₀ t₁ :=
      ⟨lt_of_le_of_ne htIcc.1 (Ne.symm htnot.2.1), lt_of_le_of_ne htIcc.2 htnot.2.2⟩
    exact deriv_sub (hdiff_x t ⟨htIoo, htnot.1.1⟩) (hdiff_xbar t ⟨htIoo, htnot.1.2⟩)
  have hess : essSupNormOn t₀ t₁ (fun t ↦ deriv dx t) ≤ δ :=
    (essSupNormOn_congr_ae hae_d).trans_le h1
  obtain ⟨τd, -, _, _, hcont_ddx⟩ := hdx_pc.exists_corners ht
  have hbdd_ddx : Bornology.IsBounded (deriv dx '' Icc t₀ t₁) :=
    uIcc_of_le ht.le ▸ hdx_pc.isBounded_image_deriv
  exact ⟨τd, (essSupNormOn_le_iff_of_piecewiseContinuous hδpos.le τd hbdd_ddx hcont_ddx).1 hess⟩

/-- First-order weak-local-minimum sufficient condition: if `xbar ∈ D` is an extremal of a `C¹`
variational problem and there exist a symmetric operator family `Q` on `[t₀, t₁)` satisfying
`HasBoundaryLimitCondition` and `δ > 0` such that `firstOrderSufficientExpr L Q xbar t θ ξ η ≥ 0`
holds away from a finite exceptional set for all `θ ∈ (0, 1)` and all `ξ, η ∈ closedBall 0 δ`,
then `xbar` is a weak local minimum. -/
theorem isWeakLocalMin_of_firstOrder_riccati_ineq {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    {δ : ℝ} (hδpos : 0 < δ)
    (hineq : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ ξ ∈ closedBall (0 : E) δ, ∀ η ∈ closedBall (0 : E) δ,
        0 ≤ firstOrderSufficientExpr L Q xbar t θ ξ η) :
    IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar := by
  refine ⟨hxbar.1, δ, hδpos, fun x hx hmax ↦ ?_⟩
  let dx : ℝ → E := fun t ↦ x t - xbar t
  have hcont_dx : ContinuousOn dx (Icc t₀ t₁) :=
    uIcc_of_le ht.le ▸ (hx.1.sub hxbar.1.1).continuousOn
  have hsup : supNormOn t₀ t₁ dx ≤ δ := (le_max_left _ _).trans hmax
  obtain ⟨τd, hddx_le⟩ := essSupNormOn_deriv_sub_le ht hδpos hx.1 hxbar.1.1
    ((le_max_right _ _).trans hmax)
  refine action_ge_of_ae_firstOrderSufficientExpr ht hL hxbar hx hQ ?_
  refine ae_restrict_Ioc_of_forall_sdiff_Ioo (τ ∪ τd) fun t htmem θ hθmem ↦ ?_
  have ht1 : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ) :=
    ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ h)⟩
  have hnot_d : t ∉ (τd : Set ℝ) := fun h ↦ htmem.2 (Finset.mem_union_right _ h)
  refine hineq t ht1 θ hθmem (deriv dx t) ?_ (dx t) ?_
  · rw [mem_closedBall, dist_zero_right]
    exact hddx_le t ⟨htmem.1, hnot_d⟩
  · rw [mem_closedBall, dist_zero_right]
    exact (norm_le_supNormOn hcont_dx (Ioo_subset_Icc_self htmem.1)).trans hsup

/-- Master comparison lemma for second-order differential inequalities: if
`0 ≤ secondOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t)` for almost every `t ∈ (t₀, t₁]`
and every `θ ∈ (0, 1)`, then `action L t₀ t₁ x ≥ action L t₀ t₁ xbar`. -/
private theorem action_ge_of_ae_secondOrderSufficientExpr {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {x₀ x₁ : E} {xbar x : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioc t₀ t₁)),
      ∀ θ ∈ Ioo (0 : ℝ) 1,
        0 ≤ secondOrderSufficientExpr L Q xbar t θ (deriv (fun s ↦ x s - xbar s) t)
          (x t - xbar t)) :
    action L t₀ t₁ x ≥ action L t₀ t₁ xbar := by
  let dx : ℝ → E := fun s ↦ x s - xbar s
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar.1
  have hincr := action_sub_eq_quadratic_shift ht hL.1 hQ hx hxbar.1
  dsimp only at hincr
  let inc : ℝ → ℝ := fun t ↦
    L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
      ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
      L t (xbar t) (deriv xbar t)
  let fv : ℝ → ℝ := fun t ↦
    ⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
      ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ
  have hint_inc : IntervalIntegrable inc volume t₀ t₁ :=
    intervalIntegrable_quadraticShift_diff ht hL.1 hx hxbar.1 hQ
  have hint_fv : IntervalIntegrable fv volume t₀ t₁ :=
    intervalIntegrable_firstVariation ht hL.1 hxbar.1.1 hdx_adm.1
  have hfv_zero : ∫ t in t₀..t₁, fv t = 0 := by
    simpa [fv, firstVariation_def] using hxbar.2 dx hdx_adm
  have hsub_int : action L t₀ t₁ x - action L t₀ t₁ xbar =
      ∫ t in t₀..t₁, (inc t - fv t) := by
    rw [hincr, ← sub_zero (∫ t in t₀..t₁, inc t), ← hfv_zero,
      ← intervalIntegral.integral_sub hint_inc hint_fv]
  have hae_nonneg : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), 0 ≤ inc t - fv t := by
    have hmeas_eq : volume.restrict (Ioc t₀ t₁) = volume.restrict (Icc t₀ t₁) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc
    rw [← hmeas_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t htIoc ht_expr
    have htIcc : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self htIoc
    obtain ⟨θ, hθmem, hpt⟩ := secondOrder_weierstrass_pointwise L t (xbar t) (dx t)
      (deriv xbar t) (deriv dx t)
      (fun x' ↦ hL.1.2.2.2.1 t htIcc x' (deriv xbar t + deriv dx t))
      (fun x' ↦ hL.2.2 t htIcc x' (deriv xbar t + deriv dx t)) (Q t) (deriv Q t)
    have hdiff_eq : inc t - fv t =
        secondOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
      dsimp [inc, fv]
      rw [secondOrderSufficientExpr_def, weierstrassAlong_eq_weierstrassE]
      linarith [hpt]
    rw [hdiff_eq]
    exact ht_expr θ hθmem
  have hpos := intervalIntegral.integral_nonneg_of_ae_restrict ht.le hae_nonneg
  linarith [hsub_int, hpos]

/-- Second-order absolute-minimum sufficient condition: if `xbar ∈ D` is an extremal of a `C¹`
variational problem with continuous second partial derivative `hessX L` and there exists a
symmetric operator family `Q` on `[t₀, t₁)` satisfying `HasBoundaryLimitCondition` such that
`secondOrderSufficientExpr L Q xbar t θ ξ η ≥ 0` holds away from a finite exceptional set for all
`θ ∈ (0, 1)` and all `ξ, η : E`, then `xbar` is an absolute minimum. -/
theorem isAbsMin_of_secondOrder_riccati_ineq {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    (hineq : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ ξ η : E, 0 ≤ secondOrderSufficientExpr L Q xbar t θ ξ η) :
    IsAbsMin L t₀ t₁ x₀ x₁ xbar := by
  refine ⟨hxbar.1, fun x hx ↦ ?_⟩
  refine action_ge_of_ae_secondOrderSufficientExpr ht hL hxbar hx hQ ?_
  exact ae_restrict_Ioc_of_forall_sdiff_Ioo τ fun t htmem θ hθmem ↦
    hineq t htmem θ hθmem _ _

/-- Second-order strong-local-minimum sufficient condition: if `xbar ∈ D` is an extremal of a `C¹`
variational problem with continuous second partial derivative `hessX L` and there exist a symmetric
operator family `Q` on `[t₀, t₁)` satisfying `HasBoundaryLimitCondition` and `δ > 0` such that
`secondOrderSufficientExpr L Q xbar t θ ξ η ≥ 0` holds away from a finite exceptional set for all
`θ ∈ (0, 1)`, all `ξ : E`, and all `η ∈ closedBall 0 δ`, then `xbar` is a strong local minimum. -/
theorem isStrongLocalMin_of_secondOrder_riccati_ineq {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    {δ : ℝ} (hδpos : 0 < δ)
    (hineq : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ ξ : E, ∀ η ∈ closedBall (0 : E) δ, 0 ≤ secondOrderSufficientExpr L Q xbar t θ ξ η) :
    IsStrongLocalMin L t₀ t₁ x₀ x₁ xbar := by
  refine ⟨hxbar.1, δ, hδpos, fun x hx hsup ↦ ?_⟩
  have hcont_dx : ContinuousOn (fun t ↦ x t - xbar t) (Icc t₀ t₁) :=
    uIcc_of_le ht.le ▸ (hx.1.sub hxbar.1.1).continuousOn
  refine action_ge_of_ae_secondOrderSufficientExpr ht hL hxbar hx hQ ?_
  refine ae_restrict_Ioc_of_forall_sdiff_Ioo τ fun t htmem θ hθmem ↦
    hineq t htmem θ hθmem _ _ ?_
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_supNormOn hcont_dx (Ioo_subset_Icc_self htmem.1)).trans hsup

/-- Second-order weak-local-minimum sufficient condition: if `xbar ∈ D` is an extremal of a `C¹`
variational problem with continuous second partial derivative `hessX L` and there exist a symmetric
operator family `Q` on `[t₀, t₁)` satisfying `HasBoundaryLimitCondition` and `δ > 0` such that
`secondOrderSufficientExpr L Q xbar t θ ξ η ≥ 0` holds away from a finite exceptional set for all
`θ ∈ (0, 1)` and all `ξ, η ∈ closedBall 0 δ`, then `xbar` is a weak local minimum. -/
theorem isWeakLocalMin_of_secondOrder_riccati_ineq {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    {δ : ℝ} (hδpos : 0 < δ)
    (hineq : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ ξ ∈ closedBall (0 : E) δ, ∀ η ∈ closedBall (0 : E) δ,
        0 ≤ secondOrderSufficientExpr L Q xbar t θ ξ η) :
    IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar := by
  refine ⟨hxbar.1, δ, hδpos, fun x hx hmax ↦ ?_⟩
  let dx : ℝ → E := fun t ↦ x t - xbar t
  have hcont_dx : ContinuousOn dx (Icc t₀ t₁) :=
    uIcc_of_le ht.le ▸ (hx.1.sub hxbar.1.1).continuousOn
  have hsup : supNormOn t₀ t₁ dx ≤ δ := (le_max_left _ _).trans hmax
  obtain ⟨τd, hddx_le⟩ := essSupNormOn_deriv_sub_le ht hδpos hx.1 hxbar.1.1
    ((le_max_right _ _).trans hmax)
  refine action_ge_of_ae_secondOrderSufficientExpr ht hL hxbar hx hQ ?_
  refine ae_restrict_Ioc_of_forall_sdiff_Ioo (τ ∪ τd) fun t htmem θ hθmem ↦ ?_
  have ht1 : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ) :=
    ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ h)⟩
  have hnot_d : t ∉ (τd : Set ℝ) := fun h ↦ htmem.2 (Finset.mem_union_right _ h)
  refine hineq t ht1 θ hθmem (deriv dx t) ?_ (dx t) ?_
  · rw [mem_closedBall, dist_zero_right]
    exact hddx_le t ⟨htmem.1, hnot_d⟩
  · rw [mem_closedBall, dist_zero_right]
    exact (norm_le_supNormOn hcont_dx (Ioo_subset_Icc_self htmem.1)).trans hsup

/-- Helper: regularity `IsIntegrandC1On` for integrands linear in `x`:
`L(t, x, y) = L₀(t, y) + ⟪q(t), x⟫_ℝ`. -/
private theorem isIntegrandC1On_of_linearState {L₀ : ℝ → E → ℝ} {q : ℝ → E} {t₀ t₁ : ℝ}
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hq_cont : ContinuousOn q (Icc t₀ t₁)) :
    IsIntegrandC1On (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ := by
  let L : ℝ → E → E → ℝ := fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ
  let g₀ : ℝ → E → E := fun t y ↦
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ t y') y)
  have hdx : ∀ t : ℝ, ∀ x y : E,
      HasFDerivAt (fun x' ↦ L t x' y) (innerSL ℝ (q t)) x := by
    intro t x y
    have h1 : HasFDerivAt (fun _ : E ↦ L₀ t y) (0 : E →L[ℝ] ℝ) x := hasFDerivAt_const _ x
    have h2 : HasFDerivAt (fun x' : E ↦ ⟪q t, x'⟫_ℝ) (innerSL ℝ (q t)) x :=
      (innerSL ℝ (q t)).hasFDerivAt
    have h12 : HasFDerivAt (fun x' : E ↦ L₀ t y + ⟪q t, x'⟫_ℝ)
        ((0 : E →L[ℝ] ℝ) + innerSL ℝ (q t)) x := h1.add h2
    rw [zero_add] at h12
    exact h12
  have hdy : ∀ t ∈ Icc t₀ t₁, ∀ x y : E,
      HasFDerivAt (fun y' ↦ L t x y') (innerSL ℝ (g₀ t y)) y := by
    intro t ht x y
    have h0 : HasFDerivAt (fun y' ↦ L₀ t y') (innerSL ℝ (g₀ t y)) y := by
      convert (hL₀y_diff t ht y).hasFDerivAt using 1
      ext v
      simp [g₀]
    have h02 : HasFDerivAt (fun y' : E ↦ L₀ t y' + ⟪q t, x⟫_ℝ)
        (innerSL ℝ (g₀ t y) + (0 : E →L[ℝ] ℝ)) y := h0.add (hasFDerivAt_const _ y)
    rw [add_zero] at h02
    exact h02
  refine ⟨?_, ?_, ?_, fun t _ x y ↦ (hdx t x y).differentiableAt,
      fun t ht x y ↦ (hdy t ht x y).differentiableAt, fun t ht p ↦ ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × E × E ↦ L₀ p.1 p.2.2) (Icc t₀ t₁ ×ˢ univ) :=
      hL₀_cont.comp (s := Icc t₀ t₁ ×ˢ univ)
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have h2 : ContinuousOn (fun p : ℝ × E × E ↦ ⟪q p.1, p.2.1⟫_ℝ) (Icc t₀ t₁ ×ˢ univ) :=
      (hq_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuous_fst.continuousOn fun p hp ↦ hp.1).inner
        (continuous_fst.comp continuous_snd).continuousOn
    exact h1.add h2
  · refine (hq_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuous_fst.continuousOn
        fun p hp ↦ hp.1).congr ?_
    rintro ⟨t, x, y⟩ _
    dsimp only [Function.comp_apply]
    change gradX L t x y = q t
    exact gradX_eq_of_hasFDerivAt (hdx t x y)
  · refine (hL₀y_cont.comp (s := Icc t₀ t₁ ×ˢ univ)
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).congr ?_
    rintro ⟨t, x, y⟩ ⟨ht, -⟩
    dsimp only [Function.comp_apply]
    change gradY L t x y = g₀ t y
    exact gradY_eq_of_hasFDerivAt (hdy t ht x y)
  · have hC1_y : ContDiff ℝ 1 (fun y : E ↦ L₀ t y) := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun y ↦ hL₀y_diff t ht y, ?_⟩
      have hfd_eq : (fun y : E ↦ fderiv ℝ (fun y' ↦ L₀ t y') y) =
          fun y : E ↦ (InnerProductSpace.toDual ℝ E) (g₀ t y) := by
        funext y
        ext v
        simp [g₀]
      change Continuous (fun y : E ↦ fderiv ℝ (fun y' ↦ L₀ t y') y)
      rw [hfd_eq]
      exact (InnerProductSpace.toDual ℝ E).continuous.comp
        (continuousOn_univ.1 (hL₀y_cont.comp (s := univ)
          (continuous_const.prodMk continuous_id).continuousOn (fun y _ ↦ ⟨ht, mem_univ y⟩)))
    have hp1 : DifferentiableAt ℝ (fun r : E × E ↦ L₀ t r.2) p :=
      (hC1_y.differentiable one_ne_zero p.2).comp p (snd ℝ E E).differentiableAt
    have hp2 : DifferentiableAt ℝ (fun r : E × E ↦ ⟪q t, r.1⟫_ℝ) p :=
      ((innerSL ℝ (q t)).comp (fst ℝ E E)).differentiableAt
    exact hp1.add hp2

/-- Global Weierstrass sufficiency for integrands linear in the state variable:
if `L(t, x, y) = L₀(t, y) + ⟪q(t), x⟫_ℝ` with `L₀` `C¹` in `y` and `q` continuous on `[t₀, t₁]`,
and `xbar ∈ D` is an extremal satisfying the global Weierstrass condition
`0 ≤ weierstrassAlong L xbar t ξ` for all `t ∈ (t₀, t₁) \ τ` and all `ξ : E`, then `xbar` is an
absolute minimum. -/
theorem isAbsMin_of_linearState_weierstrass {L₀ : ℝ → E → ℝ} {q : ℝ → E} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hq_cont : ContinuousOn q (Icc t₀ t₁))
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar)
    (τ : Finset ℝ)
    (hw : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E,
      0 ≤ weierstrassAlong (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) xbar t ξ) :
    IsAbsMin (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar := by
  let L : ℝ → E → E → ℝ := fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ
  have hL : IsIntegrandC1On L t₀ t₁ :=
    isIntegrandC1On_of_linearState hL₀_cont hL₀y_cont hL₀y_diff hq_cont
  have hgx : ∀ t : ℝ, ∀ x y : E, gradX L t x y = q t := fun t x y ↦
    gradX_eq_of_hasFDerivAt (by
      have h12 : HasFDerivAt (fun x' : E ↦ L₀ t y + ⟪q t, x'⟫_ℝ)
          ((0 : E →L[ℝ] ℝ) + innerSL ℝ (q t)) x :=
        (hasFDerivAt_const (L₀ t y) x).add (innerSL ℝ (q t)).hasFDerivAt
      rw [zero_add] at h12
      exact h12)
  refine isAbsMin_of_firstOrder_riccati_ineq ht hL hxbar (hasBoundaryLimitCondition_zero t₀ t₁)
    τ fun t htmem θ _ ξ η ↦ ?_
  rw [firstOrderSufficientExpr_def, hgx, hgx]
  have hzero : (deriv (0 : ℝ → E →L[ℝ] E)) = 0 := deriv_zero
  simp only [Pi.zero_apply, zero_apply, inner_zero_left, inner_zero_right, sub_self, add_zero,
    hzero, mul_zero]
  exact hw t htmem ξ

/-- Local Weierstrass sufficiency for integrands linear in the state variable:
if `L(t, x, y) = L₀(t, y) + ⟪q(t), x⟫_ℝ` with `L₀` `C¹` in `y` and `q` continuous on `[t₀, t₁]`,
and `xbar ∈ D` is an extremal satisfying the local Weierstrass condition
`0 ≤ weierstrassAlong L xbar t ξ` for all `t ∈ (t₀, t₁) \ τ` and all `ξ ∈ closedBall 0 δ`,
then `xbar` is a weak local minimum. -/
theorem isWeakLocalMin_of_linearState_weierstrass {L₀ : ℝ → E → ℝ} {q : ℝ → E} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hq_cont : ContinuousOn q (Icc t₀ t₁))
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar)
    (τ : Finset ℝ)
    {δ : ℝ} (hδpos : 0 < δ)
    (hw : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ ∈ closedBall (0 : E) δ,
      0 ≤ weierstrassAlong (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) xbar t ξ) :
    IsWeakLocalMin (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar := by
  let L : ℝ → E → E → ℝ := fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ
  have hL : IsIntegrandC1On L t₀ t₁ :=
    isIntegrandC1On_of_linearState hL₀_cont hL₀y_cont hL₀y_diff hq_cont
  have hgx : ∀ t : ℝ, ∀ x y : E, gradX L t x y = q t := fun t x y ↦
    gradX_eq_of_hasFDerivAt (by
      have h12 : HasFDerivAt (fun x' : E ↦ L₀ t y + ⟪q t, x'⟫_ℝ)
          ((0 : E →L[ℝ] ℝ) + innerSL ℝ (q t)) x :=
        (hasFDerivAt_const (L₀ t y) x).add (innerSL ℝ (q t)).hasFDerivAt
      rw [zero_add] at h12
      exact h12)
  refine isWeakLocalMin_of_firstOrder_riccati_ineq ht hL hxbar
    (hasBoundaryLimitCondition_zero t₀ t₁) τ hδpos fun t htmem θ _ ξ hξ η _ ↦ ?_
  rw [firstOrderSufficientExpr_def, hgx, hgx]
  have hzero : (deriv (0 : ℝ → E →L[ℝ] E)) = 0 := deriv_zero
  simp only [Pi.zero_apply, zero_apply, inner_zero_left, inner_zero_right, sub_self, add_zero,
    hzero, mul_zero]
  exact hw t htmem ξ hξ

/-- Helper: regularity `IsIntegrandC2XOn` for separable integrands
`L(t, x, y) = L₀(t, y) + L₁(t, x)`. -/
private theorem isIntegrandC2XOn_of_separable {L₀ L₁ : ℝ → E → ℝ} {t₀ t₁ : ℝ}
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hL₁_cont : ContinuousOn (fun p : ℝ × E ↦ L₁ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ L₁ p.1 x') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦ L₁ t x') x)
    (hL₁xx_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ p.1 z) x')) p.2)
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁xx_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ t z) x')) x) :
    IsIntegrandC2XOn (fun t x y ↦ L₀ t y + L₁ t x) t₀ t₁ := by
  let L : ℝ → E → E → ℝ := fun t x y ↦ L₀ t y + L₁ t x
  let g₁ : ℝ → E → E := fun t x ↦
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ L₁ t x') x)
  let g₀ : ℝ → E → E := fun t y ↦
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ t y') y)
  let H₁ : ℝ → E → E →L[ℝ] E := fun t x ↦ fderiv ℝ (g₁ t) x
  have hdx : ∀ t ∈ Icc t₀ t₁, ∀ x y : E,
      HasFDerivAt (fun x' ↦ L t x' y) (innerSL ℝ (g₁ t x)) x := by
    intro t ht x y
    have h1 : HasFDerivAt (fun x' : E ↦ L₁ t x') (innerSL ℝ (g₁ t x)) x := by
      convert (hL₁x_diff t ht x).hasFDerivAt using 1
      ext v
      simp [g₁]
    have h01 : HasFDerivAt (fun x' : E ↦ L₀ t y + L₁ t x')
        ((0 : E →L[ℝ] ℝ) + innerSL ℝ (g₁ t x)) x := (hasFDerivAt_const (L₀ t y) x).add h1
    rw [zero_add] at h01
    exact h01
  have hdy : ∀ t ∈ Icc t₀ t₁, ∀ x y : E,
      HasFDerivAt (fun y' ↦ L t x y') (innerSL ℝ (g₀ t y)) y := by
    intro t ht x y
    have h0 : HasFDerivAt (fun y' ↦ L₀ t y') (innerSL ℝ (g₀ t y)) y := by
      convert (hL₀y_diff t ht y).hasFDerivAt using 1
      ext v
      simp [g₀]
    have h01 : HasFDerivAt (fun y' ↦ L₀ t y' + L₁ t x)
        (innerSL ℝ (g₀ t y) + (0 : E →L[ℝ] ℝ)) y := h0.add (hasFDerivAt_const (L₁ t x) y)
    rw [add_zero] at h01
    exact h01
  have hgx_eq : ∀ t ∈ Icc t₀ t₁, ∀ x y : E, gradX L t x y = g₁ t x := fun t ht x y ↦
    gradX_eq_of_hasFDerivAt (hdx t ht x y)
  have hgy_eq : ∀ t ∈ Icc t₀ t₁, ∀ x y : E, gradY L t x y = g₀ t y := fun t ht x y ↦
    gradY_eq_of_hasFDerivAt (hdy t ht x y)
  have hC1 : IsIntegrandC1On L t₀ t₁ := by
    refine ⟨?_, ?_, ?_, fun t ht x y ↦ (hdx t ht x y).differentiableAt,
        fun t ht x y ↦ (hdy t ht x y).differentiableAt, fun t ht p ↦ ?_⟩
    · have h0 : ContinuousOn (fun p : ℝ × E × E ↦ L₀ p.1 p.2.2) (Icc t₀ t₁ ×ˢ univ) :=
        hL₀_cont.comp (s := Icc t₀ t₁ ×ˢ univ)
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          fun p hp ↦ ⟨hp.1, mem_univ _⟩
      have h1 : ContinuousOn (fun p : ℝ × E × E ↦ L₁ p.1 p.2.1) (Icc t₀ t₁ ×ˢ univ) :=
        hL₁_cont.comp (s := Icc t₀ t₁ ×ˢ univ)
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun p hp ↦ ⟨hp.1, mem_univ _⟩
      exact h0.add h1
    · refine (hL₁x_cont.comp (s := Icc t₀ t₁ ×ˢ univ)
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).congr ?_
      rintro ⟨t, x, y⟩ ⟨ht, -⟩
      dsimp only [Function.comp_apply]
      change gradX L t x y = g₁ t x
      exact hgx_eq t ht x y
    · refine (hL₀y_cont.comp (s := Icc t₀ t₁ ×ˢ univ)
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).congr ?_
      rintro ⟨t, x, y⟩ ⟨ht, -⟩
      dsimp only [Function.comp_apply]
      change gradY L t x y = g₀ t y
      exact hgy_eq t ht x y
    · have hC1_y : ContDiff ℝ 1 (fun y : E ↦ L₀ t y) := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun y ↦ hL₀y_diff t ht y, ?_⟩
        have hfd_eq : (fun y : E ↦ fderiv ℝ (fun y' ↦ L₀ t y') y) =
            fun y : E ↦ (InnerProductSpace.toDual ℝ E) (g₀ t y) := by
          funext y
          ext v
          simp [g₀]
        change Continuous (fun y : E ↦ fderiv ℝ (fun y' ↦ L₀ t y') y)
        rw [hfd_eq]
        exact (InnerProductSpace.toDual ℝ E).continuous.comp
          (continuousOn_univ.1 (hL₀y_cont.comp (s := univ)
            (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨ht, mem_univ y⟩))
      have hC1_x : ContDiff ℝ 1 (fun x : E ↦ L₁ t x) := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun x ↦ hL₁x_diff t ht x, ?_⟩
        have hfd_eq : (fun x : E ↦ fderiv ℝ (fun x' ↦ L₁ t x') x) =
            fun x : E ↦ (InnerProductSpace.toDual ℝ E) (g₁ t x) := by
          funext x
          ext v
          simp [g₁]
        change Continuous (fun x : E ↦ fderiv ℝ (fun x' ↦ L₁ t x') x)
        rw [hfd_eq]
        exact (InnerProductSpace.toDual ℝ E).continuous.comp
          (continuousOn_univ.1 (hL₁x_cont.comp (s := univ)
            (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩))
      exact ((hC1_y.differentiable one_ne_zero p.2).comp p (snd ℝ E E).differentiableAt).add
        ((hC1_x.differentiable one_ne_zero p.1).comp p (fst ℝ E E).differentiableAt)
  have hdxx : ∀ t ∈ Icc t₀ t₁, ∀ x y : E,
      HasFDerivAt (fun x' ↦ gradX L t x' y) (H₁ t x) x := by
    intro t ht x y
    have hfun : (fun x' : E ↦ gradX L t x' y) = g₁ t := by
      funext x'
      exact hgx_eq t ht x' y
    rw [hfun]
    exact (hL₁xx_diff t ht x).hasFDerivAt
  refine ⟨hC1, ?_, fun t ht x y ↦ (hdxx t ht x y).differentiableAt⟩
  refine (hL₁xx_cont.comp (s := Icc t₀ t₁ ×ˢ univ)
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun p hp ↦ ⟨hp.1, mem_univ _⟩)).congr ?_
  rintro ⟨t, x, y⟩ ⟨ht, -⟩
  dsimp only [Function.comp_apply]
  change hessX L t x y = H₁ t x
  exact hessX_eq_of_hasFDerivAt (hdxx t ht x y)

/-- Helper: evaluation of `secondOrderSufficientExpr` for separable integrands with `Q = 0`. -/
private theorem secondOrderSufficientExpr_separable (L₀ L₁ : ℝ → E → ℝ) (xbar : ℝ → E)
    (t θ : ℝ) (ξ η : E) :
    secondOrderSufficientExpr (fun t x y ↦ L₀ t y + L₁ t x) (0 : ℝ → E →L[ℝ] E)
        xbar t θ ξ η =
      weierstrassAlong (fun t _ y ↦ L₀ t y) xbar t ξ +
        (1 / 2 : ℝ) *
          ⟪η, fderiv ℝ (fun x' ↦ gradX (fun s x _ ↦ L₁ s x) t x' 0)
            (xbar t + θ • η) η⟫_ℝ := by
  let L : ℝ → E → E → ℝ := fun t x y ↦ L₀ t y + L₁ t x
  let M₀ : ℝ → E → E → ℝ := fun t _ y ↦ L₀ t y
  let M₁ : ℝ → E → E → ℝ := fun t x _ ↦ L₁ t x
  have hgy : ∀ t : ℝ, ∀ x y : E, gradY L t x y = gradY M₀ t x y := fun t x y ↦ by
    rw [gradY_def, gradY_def]
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ t y' + L₁ t x) y) =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ t y') y)
    rw [fderiv_add_const (L₁ t x)]
  have hw_eq : ∀ t : ℝ, ∀ ξ : E, weierstrassAlong L xbar t ξ = weierstrassAlong M₀ xbar t ξ :=
    fun t ξ ↦ by
      rw [weierstrassAlong_def, weierstrassAlong_def, hgy]
      dsimp [L, M₀]
      ring
  have hgx_eq : ∀ t : ℝ, ∀ x y : E, gradX L t x y = gradX M₁ t x 0 := fun t x y ↦ by
    have hfun : (fun x' : E ↦ L t x' y) = fun x' : E ↦ M₁ t x' 0 + L₀ t y :=
      funext fun x' ↦ add_comm (L₀ t y) (L₁ t x')
    rw [gradX_def, gradX_def, hfun, fderiv_add_const (L₀ t y)]
  have hhx_eq : ∀ t : ℝ, ∀ x y : E,
      hessX L t x y = fderiv ℝ (fun x' ↦ gradX M₁ t x' 0) x := fun t x y ↦ by
    rw [hessX_def]
    congr 1
    funext x'
    exact hgx_eq t x' y
  change secondOrderSufficientExpr L (0 : ℝ → E →L[ℝ] E) xbar t θ ξ η = _
  rw [secondOrderSufficientExpr_def, hw_eq, hgx_eq t (xbar t) (deriv xbar t + ξ),
    hgx_eq t (xbar t) (deriv xbar t), hhx_eq]
  have hzero : (deriv (0 : ℝ → E →L[ℝ] E)) = 0 := deriv_zero
  simp only [Pi.zero_apply, zero_apply, inner_zero_left, sub_self, add_zero, zero_add, hzero]
  rfl

/-- Absolute minimum criterion for separable integrands `L(t, x, y) = L₀(t, y) + L₁(t, x)`:
if `L₀` is `C¹` in `y`, `L₁` is `C²` in `x`, and `xbar ∈ D` is an extremal satisfying the global
Weierstrass condition `weierstrassAlong (fun t _ y ↦ L₀ t y) xbar t ξ ≥ 0` and global state Hessian
convexity `⟪η, fderiv ℝ (fun x' ↦ gradX (fun s x _ ↦ L₁ s x) t x' 0) (xbar t + θ • η) η⟫_ℝ ≥ 0`
away from `τ` for all `θ ∈ (0, 1)` and `ξ, η : E`, then `xbar` is an absolute minimum. -/
theorem isAbsMin_of_separable_weierstrass_convex {L₀ L₁ : ℝ → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hL₁_cont : ContinuousOn (fun p : ℝ × E ↦ L₁ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ L₁ p.1 x') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦ L₁ t x') x)
    (hL₁xx_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ p.1 z) x')) p.2)
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁xx_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ t z) x')) x)
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (fun t x y ↦ L₀ t y + L₁ t x) t₀ t₁ x₀ x₁ xbar)
    (τ : Finset ℝ)
    (hw : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E,
      0 ≤ weierstrassAlong (fun t _ y ↦ L₀ t y) xbar t ξ)
    (hconv : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ η : E,
      0 ≤ ⟪η, fderiv ℝ (fun x' ↦ gradX (fun s x _ ↦ L₁ s x) t x' 0) (xbar t + θ • η) η⟫_ℝ) :
    IsAbsMin (fun t x y ↦ L₀ t y + L₁ t x) t₀ t₁ x₀ x₁ xbar := by
  have hL := isIntegrandC2XOn_of_separable hL₀_cont hL₀y_cont hL₀y_diff
    hL₁_cont hL₁x_cont hL₁x_diff hL₁xx_cont hL₁xx_diff
  refine isAbsMin_of_secondOrder_riccati_ineq ht hL hxbar (hasBoundaryLimitCondition_zero t₀ t₁)
    τ fun t htmem θ hθmem ξ η ↦ ?_
  rw [secondOrderSufficientExpr_separable]
  exact add_nonneg (hw t htmem ξ) (mul_nonneg (by norm_num) (hconv t htmem θ hθmem η))

/-- Strong local minimum criterion for separable integrands `L(t, x, y) = L₀(t, y) + L₁(t, x)`:
if `L₀` is `C¹` in `y`, `L₁` is `C²` in `x`, and `xbar ∈ D` is an extremal satisfying the global
velocity Weierstrass condition `weierstrassAlong (fun t _ y ↦ L₀ t y) xbar t ξ ≥ 0` for all
`ξ : E` and local state Hessian convexity on `η ∈ closedBall 0 δ` (`δ > 0`) away from `τ`, then
`xbar` is a strong local minimum. -/
theorem isStrongLocalMin_of_separable_weierstrass_convex {L₀ L₁ : ℝ → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hL₁_cont : ContinuousOn (fun p : ℝ × E ↦ L₁ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ L₁ p.1 x') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦ L₁ t x') x)
    (hL₁xx_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ p.1 z) x')) p.2)
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁xx_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ t z) x')) x)
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (fun t x y ↦ L₀ t y + L₁ t x) t₀ t₁ x₀ x₁ xbar)
    (τ : Finset ℝ)
    {δ : ℝ} (hδpos : 0 < δ)
    (hw : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E,
      0 ≤ weierstrassAlong (fun t _ y ↦ L₀ t y) xbar t ξ)
    (hconv : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ η ∈ closedBall (0 : E) δ,
        0 ≤ ⟪η, fderiv ℝ (fun x' ↦ gradX (fun s x _ ↦ L₁ s x) t x' 0) (xbar t + θ • η) η⟫_ℝ) :
    IsStrongLocalMin (fun t x y ↦ L₀ t y + L₁ t x) t₀ t₁ x₀ x₁ xbar := by
  have hL := isIntegrandC2XOn_of_separable hL₀_cont hL₀y_cont hL₀y_diff
    hL₁_cont hL₁x_cont hL₁x_diff hL₁xx_cont hL₁xx_diff
  refine isStrongLocalMin_of_secondOrder_riccati_ineq ht hL hxbar
    (hasBoundaryLimitCondition_zero t₀ t₁) τ hδpos fun t htmem θ hθmem ξ η hη ↦ ?_
  rw [secondOrderSufficientExpr_separable]
  exact add_nonneg (hw t htmem ξ) (mul_nonneg (by norm_num) (hconv t htmem θ hθmem η hη))

/-- Weak local minimum criterion for separable integrands `L(t, x, y) = L₀(t, y) + L₁(t, x)`:
if `L₀` is `C¹` in `y`, `L₁` is `C²` in `x`, and `xbar ∈ D` is an extremal satisfying the local
velocity Weierstrass condition `weierstrassAlong (fun t _ y ↦ L₀ t y) xbar t ξ ≥ 0` on
`ξ ∈ closedBall 0 δ` and local state Hessian convexity on `η ∈ closedBall 0 δ` (`δ > 0`) away
from `τ`, then `xbar` is a weak local minimum. -/
theorem isWeakLocalMin_of_separable_weierstrass_convex {L₀ L₁ : ℝ → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hL₁_cont : ContinuousOn (fun p : ℝ × E ↦ L₁ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ L₁ p.1 x') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁x_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦ L₁ t x') x)
    (hL₁xx_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ p.1 z) x')) p.2)
      (Icc t₀ t₁ ×ˢ univ))
    (hL₁xx_diff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, DifferentiableAt ℝ (fun x' ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z ↦ L₁ t z) x')) x)
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (fun t x y ↦ L₀ t y + L₁ t x) t₀ t₁ x₀ x₁ xbar)
    (τ : Finset ℝ)
    {δ : ℝ} (hδpos : 0 < δ)
    (hw : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ ∈ closedBall (0 : E) δ,
      0 ≤ weierstrassAlong (fun t _ y ↦ L₀ t y) xbar t ξ)
    (hconv : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
      ∀ η ∈ closedBall (0 : E) δ,
        0 ≤ ⟪η, fderiv ℝ (fun x' ↦ gradX (fun s x _ ↦ L₁ s x) t x' 0) (xbar t + θ • η) η⟫_ℝ) :
    IsWeakLocalMin (fun t x y ↦ L₀ t y + L₁ t x) t₀ t₁ x₀ x₁ xbar := by
  have hL := isIntegrandC2XOn_of_separable hL₀_cont hL₀y_cont hL₀y_diff
    hL₁_cont hL₁x_cont hL₁x_diff hL₁xx_cont hL₁xx_diff
  refine isWeakLocalMin_of_secondOrder_riccati_ineq ht hL hxbar
    (hasBoundaryLimitCondition_zero t₀ t₁) τ hδpos fun t htmem θ hθmem ξ hξ η hη ↦ ?_
  rw [secondOrderSufficientExpr_separable]
  exact add_nonneg (hw t htmem ξ hξ) (mul_nonneg (by norm_num) (hconv t htmem θ hθmem η hη))

/-- Absolute minimum equivalence for integrands linear in the state variable:
when `L(t, x, y) = L₀(t, y) + ⟪q(t), x⟫_ℝ` with `L₀` `C¹` in `y` and `q` continuous on `[t₀, t₁]`,
an admissible extremal `xbar ∈ D` is an absolute minimum if and only if the global Weierstrass
condition holds along `xbar` away from a finite corner set `τ ⊂ (t₀, t₁)` outside which `xbar` is
differentiable with continuous derivative. -/
theorem isAbsMin_iff_weierstrassAlong_nonneg_of_linearState {L₀ : ℝ → E → ℝ} {q : ℝ → E}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hq_cont : ContinuousOn q (Icc t₀ t₁))
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar) :
    IsAbsMin (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar ↔
      ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
        (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t) ∧
        ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) ∧
        ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ : E,
          0 ≤ weierstrassAlong (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) xbar t ξ := by
  let L : ℝ → E → E → ℝ := fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ
  have hL : IsIntegrandC1On L t₀ t₁ :=
    isIntegrandC1On_of_linearState hL₀_cont hL₀y_cont hL₀y_diff hq_cont
  constructor
  · intro habs
    obtain ⟨τ, hτsub, hdiff, hcont, hw, _⟩ :=
      weierstrassAlong_nonneg_of_isStrongLocalMin ht hL habs.isStrongLocalMin
    exact ⟨τ, hτsub, hdiff, hcont, hw⟩
  · rintro ⟨τ, _, _, _, hw⟩
    exact isAbsMin_of_linearState_weierstrass ht hL₀_cont hL₀y_cont hL₀y_diff hq_cont hxbar
      τ hw

/-- Weak local minimum equivalence for integrands linear in the state variable:
when `L(t, x, y) = L₀(t, y) + ⟪q(t), x⟫_ℝ` with `L₀` `C¹` in `y` and `q` continuous on `[t₀, t₁]`,
an admissible extremal `xbar ∈ D` is a weak local minimum if and only if the local Weierstrass
condition holds along `xbar` away from a finite corner set `τ ⊂ (t₀, t₁)` outside which `xbar` is
differentiable with continuous derivative. -/
theorem isWeakLocalMin_iff_weierstrassAlong_nonneg_of_linearState {L₀ : ℝ → E → ℝ} {q : ℝ → E}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hL₀_cont : ContinuousOn (fun p : ℝ × E ↦ L₀ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_cont : ContinuousOn
      (fun p : ℝ × E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y' ↦ L₀ p.1 y') p.2))
      (Icc t₀ t₁ ×ˢ univ))
    (hL₀y_diff : ∀ t ∈ Icc t₀ t₁, ∀ y : E, DifferentiableAt ℝ (fun y' ↦ L₀ t y') y)
    (hq_cont : ContinuousOn q (Icc t₀ t₁))
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar) :
    IsWeakLocalMin (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) t₀ t₁ x₀ x₁ xbar ↔
      ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
        (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t) ∧
        ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) ∧
        ∃ δ > (0 : ℝ),
          ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), ∀ ξ ∈ closedBall (0 : E) δ,
            0 ≤ weierstrassAlong (fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ) xbar t ξ := by
  let L : ℝ → E → E → ℝ := fun t x y ↦ L₀ t y + ⟪q t, x⟫_ℝ
  have hL : IsIntegrandC1On L t₀ t₁ :=
    isIntegrandC1On_of_linearState hL₀_cont hL₀y_cont hL₀y_diff hq_cont
  constructor
  · intro hweak
    obtain ⟨τ, hτsub, hdiff, hcont, δ, hδpos, hw, _⟩ :=
      weierstrassAlong_nonneg_of_isWeakLocalMin ht hL hweak
    exact ⟨τ, hτsub, hdiff, hcont, δ, hδpos, hw⟩
  · rintro ⟨τ, _, _, _, δ, hδpos, hw⟩
    exact isWeakLocalMin_of_linearState_weierstrass ht hL₀_cont hL₀y_cont hL₀y_diff hq_cont hxbar
      τ hδpos hw

end MainSufficientConditions

section QuadraticAndRiccati

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Homogeneous quadratic integrand
`L(t, x, y) = ⟪A(t) y, y⟫_ℝ + 2 ⟪B(t) y, x⟫_ℝ + ⟪C(t) x, x⟫_ℝ` parameterized by continuous
linear operator families `A, B, C : ℝ → E →L[ℝ] E`. -/
def quadraticLagrangian (A B C : ℝ → E →L[ℝ] E) (t : ℝ) (x y : E) : ℝ :=
  ⟪A t y, y⟫_ℝ + 2 * ⟪B t y, x⟫_ℝ + ⟪C t x, x⟫_ℝ

omit [CompleteSpace E] in
/-- Unfolding lemma for `quadraticLagrangian`. -/
@[simp]
theorem quadraticLagrangian_def (A B C : ℝ → E →L[ℝ] E) (t : ℝ) (x y : E) :
    quadraticLagrangian A B C t x y =
      ⟪A t y, y⟫_ℝ + 2 * ⟪B t y, x⟫_ℝ + ⟪C t x, x⟫_ℝ :=
  rfl

/-- Exact `gradX` of `quadraticLagrangian` when `C t` is symmetric. -/
theorem gradX_quadraticLagrangian {A B C : ℝ → E →L[ℝ] E} {t : ℝ}
    (hC : (C t).IsSymmetric) (x y : E) :
    gradX (quadraticLagrangian A B C) t x y = (2 : ℝ) • B t y + (2 : ℝ) • C t x := by
  refine gradX_eq_of_hasFDerivAt ?_
  have h1 : HasFDerivAt (fun _ : E ↦ ⟪A t y, y⟫_ℝ) (0 : E →L[ℝ] ℝ) x := hasFDerivAt_const _ x
  have h2 : HasFDerivAt (fun x' : E ↦ 2 * ⟪B t y, x'⟫_ℝ) ((2 : ℝ) • innerSL ℝ (B t y)) x := by
    have hf : (fun x' : E ↦ 2 * ⟪B t y, x'⟫_ℝ) = (2 : ℝ) • innerSL ℝ (B t y) := by
      ext x'
      simp
    rw [hf]
    exact ((2 : ℝ) • innerSL ℝ (B t y)).hasFDerivAt
  have h3 : HasFDerivAt (fun x' : E ↦ ⟪C t x', x'⟫_ℝ) (innerSL ℝ ((2 : ℝ) • C t x)) x := by
    refine ((C t).hasFDerivAt.inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext v
    have hCv : ⟪C t v, x⟫_ℝ = ⟪C t x, v⟫_ℝ :=
      (hC v x).trans (real_inner_comm (C t x) v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
      real_inner_smul_left, hCv]
    ring
  refine ((h1.add h2).add h3).congr_fderiv ?_
  simp only [map_add, map_smul, zero_add]

/-- Exact `gradY` of `quadraticLagrangian` when `A t` is symmetric. -/
theorem gradY_quadraticLagrangian {A B C : ℝ → E →L[ℝ] E} {t : ℝ}
    (hA : (A t).IsSymmetric) (x y : E) :
    gradY (quadraticLagrangian A B C) t x y =
      (2 : ℝ) • A t y + (2 : ℝ) • (ContinuousLinearMap.adjoint (B t)) x := by
  refine gradY_eq_of_hasFDerivAt ?_
  have h1 : HasFDerivAt (fun y' : E ↦ ⟪A t y', y'⟫_ℝ) (innerSL ℝ ((2 : ℝ) • A t y)) y := by
    refine ((A t).hasFDerivAt.inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
    ext v
    have hAv : ⟪A t v, y⟫_ℝ = ⟪A t y, v⟫_ℝ :=
      (hA v y).trans (real_inner_comm (A t y) v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
      real_inner_smul_left, hAv]
    ring
  have h2 : HasFDerivAt (fun y' : E ↦ 2 * ⟪B t y', x⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ ((ContinuousLinearMap.adjoint (B t)) x)) y := by
    have hf : (fun y' : E ↦ 2 * ⟪B t y', x⟫_ℝ) =
        (2 : ℝ) • innerSL ℝ ((ContinuousLinearMap.adjoint (B t)) x) := by
      ext y'
      simp [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rw [hf]
    exact ((2 : ℝ) • innerSL ℝ ((ContinuousLinearMap.adjoint (B t)) x)).hasFDerivAt
  have h3 : HasFDerivAt (fun _ : E ↦ ⟪C t x, x⟫_ℝ) (0 : E →L[ℝ] ℝ) y := hasFDerivAt_const _ y
  refine ((h1.add h2).add h3).congr_fderiv ?_
  simp only [map_add, map_smul, add_zero]

/-- Exact `hessX` of `quadraticLagrangian` when `C t` is symmetric. -/
theorem hessX_quadraticLagrangian {A B C : ℝ → E →L[ℝ] E} {t : ℝ}
    (hC : (C t).IsSymmetric) (x y : E) :
    hessX (quadraticLagrangian A B C) t x y = (2 : ℝ) • C t := by
  refine hessX_eq_of_hasFDerivAt ?_
  have hfun : (fun x' : E ↦ gradX (quadraticLagrangian A B C) t x' y) =
      fun x' : E ↦ (2 : ℝ) • B t y + ((2 : ℝ) • C t) x' := by
    funext x'
    exact gradX_quadraticLagrangian hC x' y
  rw [hfun]
  exact (((2 : ℝ) • C t).hasFDerivAt).const_add ((2 : ℝ) • B t y)

/-- Regularity `IsIntegrandC2XOn` for any continuous symmetric quadratic integrand. -/
theorem isIntegrandC2XOn_quadraticLagrangian {A B C : ℝ → E →L[ℝ] E} {t₀ t₁ : ℝ}
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hB_cont : ContinuousOn B (Icc t₀ t₁))
    (hC_cont : ContinuousOn C (Icc t₀ t₁))
    (hA_symm : ∀ t ∈ Icc t₀ t₁, (A t).IsSymmetric)
    (hC_symm : ∀ t ∈ Icc t₀ t₁, (C t).IsSymmetric) :
    IsIntegrandC2XOn (quadraticLagrangian A B C) t₀ t₁ := by
  let L := quadraticLagrangian A B C
  have hC1 : IsIntegrandC1On L t₀ t₁ := by
    refine ⟨?_, ?_, ?_, fun t ht x y ↦ ?_, fun t ht x y ↦ ?_, fun t ht p ↦ ?_⟩
    · have h1 : ContinuousOn (fun p : ℝ × E × E ↦ ⟪A p.1 p.2.2, p.2.2⟫_ℝ) (Icc t₀ t₁ ×ˢ univ) :=
        ((hA_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply
          (continuous_snd.comp continuous_snd).continuousOn).inner
            (continuous_snd.comp continuous_snd).continuousOn
      have h2 : ContinuousOn (fun p : ℝ × E × E ↦ 2 * ⟪B p.1 p.2.2, p.2.1⟫_ℝ)
          (Icc t₀ t₁ ×ˢ univ) :=
        continuousOn_const.mul
          (((hB_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply
            (continuous_snd.comp continuous_snd).continuousOn).inner
              (continuous_fst.comp continuous_snd).continuousOn)
      have h3 : ContinuousOn (fun p : ℝ × E × E ↦ ⟪C p.1 p.2.1, p.2.1⟫_ℝ) (Icc t₀ t₁ ×ˢ univ) :=
        ((hC_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply
          (continuous_fst.comp continuous_snd).continuousOn).inner
            (continuous_fst.comp continuous_snd).continuousOn
      exact (h1.add h2).add h3
    · have hcont_gx : ContinuousOn (fun p : ℝ × E × E ↦
          (2 : ℝ) • B p.1 p.2.2 + (2 : ℝ) • C p.1 p.2.1) (Icc t₀ t₁ ×ˢ univ) :=
        ((continuousOn_const : ContinuousOn (fun _ : ℝ × E × E ↦ (2 : ℝ)) _).smul
          ((hB_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply
            (continuous_snd.comp continuous_snd).continuousOn)).add
          ((continuousOn_const : ContinuousOn (fun _ : ℝ × E × E ↦ (2 : ℝ)) _).smul
            ((hC_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply
              (continuous_fst.comp continuous_snd).continuousOn))
      refine hcont_gx.congr ?_
      rintro ⟨t, x, y⟩ ⟨ht, -⟩
      exact gradX_quadraticLagrangian (A := A) (B := B) (C := C) (hC_symm t ht) x y
    · have hadj : ContinuousOn (fun t : ℝ ↦ ContinuousLinearMap.adjoint (B t)) (Icc t₀ t₁) :=
        (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] E)).continuous.comp_continuousOn
          hB_cont
      have hcont_gy : ContinuousOn (fun p : ℝ × E × E ↦
          (2 : ℝ) • A p.1 p.2.2 + (2 : ℝ) • (ContinuousLinearMap.adjoint (B p.1)) p.2.1)
          (Icc t₀ t₁ ×ˢ univ) :=
        ((continuousOn_const : ContinuousOn (fun _ : ℝ × E × E ↦ (2 : ℝ)) _).smul
          ((hA_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply
            (continuous_snd.comp continuous_snd).continuousOn)).add
          ((continuousOn_const : ContinuousOn (fun _ : ℝ × E × E ↦ (2 : ℝ)) _).smul
            ((hadj.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)).clm_apply
              (continuous_fst.comp continuous_snd).continuousOn))
      refine hcont_gy.congr ?_
      rintro ⟨t, x, y⟩ ⟨ht, -⟩
      exact gradY_quadraticLagrangian (A := A) (B := B) (C := C) (hA_symm t ht) x y
    · have h1 : HasFDerivAt (fun _ : E ↦ ⟪A t y, y⟫_ℝ) (0 : E →L[ℝ] ℝ) x := hasFDerivAt_const _ x
      have h2 : HasFDerivAt (fun x' : E ↦ 2 * ⟪B t y, x'⟫_ℝ)
          ((2 : ℝ) • innerSL ℝ (B t y)) x := by
        have hf : (fun x' : E ↦ 2 * ⟪B t y, x'⟫_ℝ) = (2 : ℝ) • ⇑(innerSL ℝ (B t y)) := by
          ext x'; simp
        rw [hf]
        exact (innerSL ℝ (B t y)).hasFDerivAt.const_smul (2 : ℝ)
      have h3 : HasFDerivAt (fun x' : E ↦ ⟪C t x', x'⟫_ℝ)
          (innerSL ℝ ((2 : ℝ) • C t x)) x := by
        refine ((C t).hasFDerivAt.inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
        ext v
        have hCv : ⟪C t v, x⟫_ℝ = ⟪C t x, v⟫_ℝ :=
          (hC_symm t ht v x).trans (real_inner_comm (C t x) v)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
          real_inner_smul_left, hCv]
        ring
      exact ((h1.add h2).add h3).differentiableAt
    · have h1 : HasFDerivAt (fun y' : E ↦ ⟪A t y', y'⟫_ℝ)
          (innerSL ℝ ((2 : ℝ) • A t y)) y := by
        refine ((A t).hasFDerivAt.inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
        ext v
        have hAv : ⟪A t v, y⟫_ℝ = ⟪A t y, v⟫_ℝ :=
          (hA_symm t ht v y).trans (real_inner_comm (A t y) v)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
          real_inner_smul_left, hAv]
        ring
      have h2 : HasFDerivAt (fun y' : E ↦ 2 * ⟪B t y', x⟫_ℝ)
          ((2 : ℝ) • innerSL ℝ ((ContinuousLinearMap.adjoint (B t)) x)) y := by
        have hf : (fun y' : E ↦ 2 * ⟪B t y', x⟫_ℝ) =
            (2 : ℝ) • ⇑(innerSL ℝ ((ContinuousLinearMap.adjoint (B t)) x)) := by
          ext y'
          simp [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
        rw [hf]
        exact (innerSL ℝ ((ContinuousLinearMap.adjoint (B t)) x)).hasFDerivAt.const_smul (2 : ℝ)
      have h3 : HasFDerivAt (fun _ : E ↦ ⟪C t x, x⟫_ℝ) (0 : E →L[ℝ] ℝ) y := hasFDerivAt_const _ y
      exact ((h1.add h2).add h3).differentiableAt
    · have hp1 : DifferentiableAt ℝ (fun q : E × E ↦ ⟪A t q.2, q.2⟫_ℝ) p :=
        ((A t).differentiableAt.comp p (snd ℝ E E).differentiableAt).inner ℝ
          (snd ℝ E E).differentiableAt
      have hp2 : DifferentiableAt ℝ (fun q : E × E ↦ 2 * ⟪B t q.2, q.1⟫_ℝ) p := by
        have hf : (fun q : E × E ↦ 2 * ⟪B t q.2, q.1⟫_ℝ) =
            (2 : ℝ) • fun q : E × E ↦ ⟪B t q.2, q.1⟫_ℝ := by ext q; simp
        rw [hf]
        exact (((B t).differentiableAt.comp p (snd ℝ E E).differentiableAt).inner ℝ
          (fst ℝ E E).differentiableAt).const_smul (2 : ℝ)
      have hp3 : DifferentiableAt ℝ (fun q : E × E ↦ ⟪C t q.1, q.1⟫_ℝ) p :=
        ((C t).differentiableAt.comp p (fst ℝ E E).differentiableAt).inner ℝ
          (fst ℝ E E).differentiableAt
      exact (hp1.add hp2).add hp3
  refine ⟨hC1, ?_, fun t ht x y ↦ ?_⟩
  · have hcont_hxx : ContinuousOn (fun p : ℝ × E × E ↦ (2 : ℝ) • C p.1) (Icc t₀ t₁ ×ˢ univ) :=
      ((continuousOn_const : ContinuousOn (fun _ : ℝ × E × E ↦ (2 : ℝ)) _).smul
        (hC_cont.comp (s := Icc t₀ t₁ ×ˢ univ) continuousOn_fst (fun _ hp ↦ hp.1)))
    refine hcont_hxx.congr ?_
    rintro ⟨t, x, y⟩ ⟨ht, -⟩
    exact hessX_quadraticLagrangian (A := A) (B := B) (C := C) (hC_symm t ht) x y
  · have hfun : (fun x' : E ↦ gradX L t x' y) =
        fun x' : E ↦ (2 : ℝ) • B t y + ((2 : ℝ) • C t) x' := by
      funext x'
      exact gradX_quadraticLagrangian (hC_symm t ht) x' y
    rw [hfun]
    exact (((2 : ℝ) • C t).differentiableAt).const_add ((2 : ℝ) • B t y)

/-- Exact evaluation of `secondOrderSufficientExpr` for a symmetric quadratic integrand. -/
theorem secondOrderSufficientExpr_quadraticLagrangian
    {A B C Q : ℝ → E →L[ℝ] E} {t : ℝ}
    (hA : (A t).IsSymmetric) (hC : (C t).IsSymmetric)
    (xbar : ℝ → E) (θ : ℝ) (ξ η : E) :
    secondOrderSufficientExpr (quadraticLagrangian A B C) Q xbar t θ ξ η =
      ⟪A t ξ, ξ⟫_ℝ + (⟪Q t η, ξ⟫_ℝ + 2 * ⟪B t ξ, η⟫_ℝ) +
        (1 / 2 : ℝ) * ⟪η, (deriv Q t + (2 : ℝ) • C t) η⟫_ℝ := by
  let L := quadraticLagrangian A B C
  have hweier : weierstrassAlong L xbar t ξ = ⟪A t ξ, ξ⟫_ℝ := by
    rw [weierstrassAlong_def, gradY_quadraticLagrangian hA (xbar t) (deriv xbar t)]
    simp only [L, quadraticLagrangian_def, map_add, inner_add_left, inner_add_right,
      inner_smul_left, ContinuousLinearMap.adjoint_inner_left, conj_trivial]
    have hA_sym : ⟪A t ξ, deriv xbar t⟫_ℝ = ⟪ξ, A t (deriv xbar t)⟫_ℝ := hA ξ (deriv xbar t)
    have h1 : ⟪A t ξ, deriv xbar t⟫_ℝ = ⟪A t (deriv xbar t), ξ⟫_ℝ :=
      hA_sym.trans (real_inner_comm (A t (deriv xbar t)) ξ)
    have h2 : ⟪xbar t, B t ξ⟫_ℝ = ⟪B t ξ, xbar t⟫_ℝ := (real_inner_comm (xbar t) (B t ξ)).symm
    linarith
  have hgx_diff :
      gradX L t (xbar t) (deriv xbar t + ξ) - gradX L t (xbar t) (deriv xbar t) =
        (2 : ℝ) • B t ξ := by
    rw [gradX_quadraticLagrangian hC, gradX_quadraticLagrangian hC]
    simp only [map_add, smul_add]
    abel
  rw [secondOrderSufficientExpr_def, hweier, hgx_diff, hessX_quadraticLagrangian hC]
  simp only [inner_smul_left, conj_trivial]

/-- Riccati operator differential-inequality sufficiency for quadratic variational problems
(derived via operator completion of squares). -/
theorem isAbsMin_of_quadratic_riccati_ineq {A B C Q : ℝ → E →L[ℝ] E} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hB_cont : ContinuousOn B (Icc t₀ t₁))
    (hC_cont : ContinuousOn C (Icc t₀ t₁))
    (hA_symm : ∀ t ∈ Icc t₀ t₁, (A t).IsSymmetric)
    (hC_symm : ∀ t ∈ Icc t₀ t₁, (C t).IsSymmetric)
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (quadraticLagrangian A B C) t₀ t₁ x₀ x₁ xbar)
    (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    (hric : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ),
      (∀ u : E, 0 ≤ ⟪A t u, u⟫_ℝ) ∧
      ∃ M : E →L[ℝ] E,
        A t ∘L M = (1 / 2 : ℝ) • Q t + ContinuousLinearMap.adjoint (B t) ∧
        ∀ η : E, 0 ≤ ⟪η, (deriv Q t + (2 : ℝ) • C t) η⟫_ℝ - 2 * ⟪A t (M η), M η⟫_ℝ) :
    IsAbsMin (quadraticLagrangian A B C) t₀ t₁ x₀ x₁ xbar := by
  have hL : IsIntegrandC2XOn (quadraticLagrangian A B C) t₀ t₁ :=
    isIntegrandC2XOn_quadraticLagrangian hA_cont hB_cont hC_cont hA_symm hC_symm
  refine isAbsMin_of_secondOrder_riccati_ineq ht hL hxbar hQ τ fun t htmem θ _ ξ η ↦ ?_
  have htIcc : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self htmem.1
  have hAt_symm : (A t).IsSymmetric := hA_symm t htIcc
  rw [secondOrderSufficientExpr_quadraticLagrangian hAt_symm (hC_symm t htIcc)]
  obtain ⟨hA_nonneg, M, hAM, hschur⟩ := hric t htmem
  have hAM_app : ∀ η' : E,
      A t (M η') = (1 / 2 : ℝ) • Q t η' + (ContinuousLinearMap.adjoint (B t)) η' :=
    fun η' ↦ DFunLike.congr_fun hAM η'
  have hsq : ⟪A t (ξ + M η), ξ + M η⟫_ℝ =
      ⟪A t ξ, ξ⟫_ℝ + 2 * ⟪A t (M η), ξ⟫_ℝ + ⟪A t (M η), M η⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right]
    have hAt_sym : ⟪A t ξ, M η⟫_ℝ = ⟪ξ, A t (M η)⟫_ℝ := hAt_symm ξ (M η)
    have hsymm_mix : ⟪A t ξ, M η⟫_ℝ = ⟪A t (M η), ξ⟫_ℝ :=
      hAt_sym.trans (real_inner_comm (A t (M η)) ξ)
    linarith
  have hcross : 2 * ⟪A t (M η), ξ⟫_ℝ = ⟪Q t η, ξ⟫_ℝ + 2 * ⟪B t ξ, η⟫_ℝ := by
    rw [hAM_app η]
    simp only [inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      conj_trivial]
    have hBcomm : ⟪η, B t ξ⟫_ℝ = ⟪B t ξ, η⟫_ℝ := (real_inner_comm η (B t ξ)).symm
    linarith
  have hcomplete :
      ⟪A t ξ, ξ⟫_ℝ + (⟪Q t η, ξ⟫_ℝ + 2 * ⟪B t ξ, η⟫_ℝ) +
          (1 / 2 : ℝ) * ⟪η, (deriv Q t + (2 : ℝ) • C t) η⟫_ℝ =
        ⟪A t (ξ + M η), ξ + M η⟫_ℝ +
          (1 / 2 : ℝ) * (⟪η, (deriv Q t + (2 : ℝ) • C t) η⟫_ℝ - 2 * ⟪A t (M η), M η⟫_ℝ) := by
    linarith [hsq, hcross]
  rw [hcomplete]
  exact add_nonneg (hA_nonneg (ξ + M η)) (mul_nonneg (by norm_num) (hschur η))

/-- Riccati operator differential-equation sufficiency: when `W(t) = (1/2) • Q(t)` solves
the Riccati operator equation `deriv Q t + 2 • C t = 2 • ((W t + B t) ∘L A_inv ∘L (W t + B t*))`,
any extremal of `quadraticLagrangian A B C` is an absolute minimum. -/
theorem isAbsMin_of_riccati_eq {A B C Q : ℝ → E →L[ℝ] E} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hA_cont : ContinuousOn A (Icc t₀ t₁)) (hB_cont : ContinuousOn B (Icc t₀ t₁))
    (hC_cont : ContinuousOn C (Icc t₀ t₁))
    (hA_symm : ∀ t ∈ Icc t₀ t₁, (A t).IsSymmetric)
    (hC_symm : ∀ t ∈ Icc t₀ t₁, (C t).IsSymmetric)
    {x₀ x₁ : E} {xbar : ℝ → E}
    (hxbar : IsExtremal (quadraticLagrangian A B C) t₀ t₁ x₀ x₁ xbar)
    (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    (τ : Finset ℝ)
    (hric : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ),
      (∀ u : E, 0 ≤ ⟪A t u, u⟫_ℝ) ∧
      ∃ Ainv : E →L[ℝ] E,
        A t ∘L Ainv = ContinuousLinearMap.id ℝ E ∧
        deriv Q t + (2 : ℝ) • C t =
          (2 : ℝ) • (((1 / 2 : ℝ) • Q t + B t) ∘L Ainv ∘L
            ((1 / 2 : ℝ) • Q t + ContinuousLinearMap.adjoint (B t)))) :
    IsAbsMin (quadraticLagrangian A B C) t₀ t₁ x₀ x₁ xbar := by
  refine isAbsMin_of_quadratic_riccati_ineq ht hA_cont hB_cont hC_cont hA_symm hC_symm hxbar hQ
    τ fun t htmem ↦ ?_
  obtain ⟨hA_nonneg, Ainv, hAAinv, hric_eq⟩ := hric t htmem
  refine ⟨hA_nonneg,
    Ainv ∘L ((1 / 2 : ℝ) • Q t + ContinuousLinearMap.adjoint (B t)), ?_, fun η ↦ ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, hAAinv, ContinuousLinearMap.id_comp]
  · set K : E →L[ℝ] E := (1 / 2 : ℝ) • Q t + ContinuousLinearMap.adjoint (B t)
    set M : E →L[ℝ] E := Ainv ∘L K
    have hAM : A t ∘L M = K := by
      dsimp [M]
      rw [← ContinuousLinearMap.comp_assoc, hAAinv, ContinuousLinearMap.id_comp]
    have hAM_η : A t (M η) = K η := DFunLike.congr_fun hAM η
    have hQt_symm : (Q t).IsSymmetric := hQ.1 t (Ioo_subset_Ico_self htmem.1)
    have hadj_K : ∀ u v : E, ⟪K u, v⟫_ℝ = ⟪u, ((1 / 2 : ℝ) • Q t + B t) v⟫_ℝ := by
      intro u v
      simp only [K, add_apply, smul_apply, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_left, conj_trivial]
      have hQ_uv : ⟪Q t u, v⟫_ℝ = ⟪u, Q t v⟫_ℝ := hQt_symm u v
      rw [hQ_uv]
    have hterm2 : ⟪A t (M η), M η⟫_ℝ = ⟪η, ((1 / 2 : ℝ) • Q t + B t) (Ainv (K η))⟫_ℝ := by
      rw [hAM_η, hadj_K]
      dsimp [M]
    have hterm1 : ⟪η, (deriv Q t + (2 : ℝ) • C t) η⟫_ℝ =
        2 * ⟪η, ((1 / 2 : ℝ) • Q t + B t) (Ainv (K η))⟫_ℝ := by
      rw [hric_eq]
      simp only [K, smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right]
      rfl
    dsimp [M] at hterm2 ⊢
    linarith

end QuadraticAndRiccati

end Papers.arxiv_2512_21918


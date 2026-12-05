module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misir J. Mardanov, Telman K. Melikov, Samin
   T. Malik, "On sufficient conditions in the classical problem of the calculus of variations",
   arXiv:2512.21918, https://arxiv.org/abs/2512.21918. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_21918.NecessaryConditions
public import Papers.arxiv_2512_21918.SetOfIntegrands

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relative Set of Integrands and Functional Increment Formulas

This module formalizes Section 3 of Mardanov, Melikov, and Malik, *"On sufficient conditions in
the classical problem of the calculus of variations"*, `arXiv:2512.21918v1`:

- **Relative set of integrands (`setOfIntegrandsRel`, `HasBoundaryLimitCondition`)**: the relative
  set `Z(L)(xbar) ⊂ Z(L)` parameterized by a symmetric piecewise-`C¹` operator family
  `Q : ℝ → E →L[ℝ] E` on `[t₀, t₁)` satisfying the terminal boundary-limit conditions `(3.2)`,
  together with the improper boundary-limit vanishing identity for
  `∫ t in t₀..t₁, (⟪deriv Δx t, Q t (Δx t)⟫_ℝ + (1/2) * ⟪Δx t, deriv Q t (Δx t)⟫_ℝ)`.
- **Functional increment formulas**: the quadratic-shift increment formula `(3.4)`
  (`action_sub_eq_quadratic_shift`), pointwise first- and second-order Taylor--Weierstrass
  identities (`firstOrder_weierstrass_pointwise`, `secondOrder_weierstrass_pointwise`), the
  first- and second-order Riccati-shifted increment integrands (`firstOrderSufficientExpr`,
  `secondOrderSufficientExpr`), and the integrated Taylor--Weierstrass increment formulas `(3.5)`,
  `\label{3.6}`, `(3.7)`, and `\label{3.8}` with a single scalar Lagrange parameter `θ ∈ (0, 1)`
  (`action_sub_eq_firstOrder_increment`, `action_sub_eq_firstOrderSufficientExpr`,
  `action_sub_eq_secondOrder_increment`, `action_sub_eq_secondOrderSufficientExpr`).

## Main declarations

* `Papers.arxiv_2512_21918.HasBoundaryLimitCondition`: condition `(3.2)` on `[t₀, t₁)`.
* `Papers.arxiv_2512_21918.integral_quadratic_boundary_limit_eq_zero`: boundary-limit vanishing
  identity for quadratic operator shifts.
* `Papers.arxiv_2512_21918.quadraticShiftIntegrand`: shifted integrand defining `Z(L)(xbar)`.
* `Papers.arxiv_2512_21918.setOfIntegrandsRel`: the set `Z(L)(xbar)` in `(3.1)`.
* `Papers.arxiv_2512_21918.setOfIntegrandsRel_subset`: the inclusion `(3.3)`.
* `Papers.arxiv_2512_21918.action_sub_eq_quadratic_shift`: increment formula `(3.4)`.
* `Papers.arxiv_2512_21918.firstOrderSufficientExpr`: integrand of `\label{3.6}` and `(4.1)`.
* `Papers.arxiv_2512_21918.secondOrderSufficientExpr`: integrand of `\label{3.8}` and `(4.2)`.
* `Papers.arxiv_2512_21918.action_sub_eq_firstOrder_increment`: integral increment `(3.5)`.
* `Papers.arxiv_2512_21918.action_sub_eq_firstOrderSufficientExpr`: integral increment
  `\label{3.6}`.
* `Papers.arxiv_2512_21918.action_sub_eq_secondOrder_increment`: integral increment `(3.7)`.
* `Papers.arxiv_2512_21918.action_sub_eq_secondOrderSufficientExpr`: integral increment
  `\label{3.8}`.

## Source correspondence

Formalizes Section 3 (equations `(3.1)`--`(3.5)`, `\label{3.6}`, `(3.7)`, `\label{3.8}`, lines
402--487) of `elsarticle-template_09.tex` (`arXiv:2512.21918v1`).
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval

namespace Papers.arxiv_2512_21918

section BoundaryLimitAndIncrements

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Symmetric operator family on `[t₀, t₁)`: `Q(t)ᵀ = Q(t)` in inner-product form. -/
def IsSymmetricOn (t₀ t₁ : ℝ) (Q : ℝ → E →L[ℝ] E) : Prop :=
  ∀ t ∈ Ico t₀ t₁, ∀ u v : E, ⟪Q t u, v⟫_ℝ = ⟪u, Q t v⟫_ℝ

/-- Piecewise `C¹` regularity on the half-open interval `[t₀, t₁)`: `Q` is continuous on `[t₀, t₁)`
and `TauCeti.IsPiecewiseC1On Q t₀ b` for every `b ∈ (t₀, t₁)`. -/
def IsPiecewiseSmoothHalfOpen (t₀ t₁ : ℝ) (Q : ℝ → E →L[ℝ] E) : Prop :=
  ContinuousOn Q (Ico t₀ t₁) ∧ ∀ b ∈ Ioo t₀ t₁, TauCeti.IsPiecewiseC1On Q t₀ b

/-- Terminal boundary-limit assumption on the operator family `Q : ℝ → E →L[ℝ] E` on `[t₀, t₁)`:
symmetry `Q(t)ᵀ = Q(t)`, piecewise `C¹` regularity on `[t₀, t₁)`, and finite terminal limits along
every zero-boundary curve `Δx ∈ KC¹([t₀, t₁], E)` with `Δx(t₀) = Δx(t₁) = 0`:
- `lim_{t → t₁⁻} ⟪Δx(t), Q(t) Δx(t)⟫_ℝ = 0`,
- `lim_{t → t₁⁻} ⟪deriv Δx(t), Q(t) Δx(t)⟫_ℝ` exists in `ℝ`,
- `lim_{t → t₁⁻} ⟪Δx(t), deriv Q(t) Δx(t)⟫_ℝ` exists in `ℝ`. -/
def HasBoundaryLimitCondition (t₀ t₁ : ℝ) (Q : ℝ → E →L[ℝ] E) : Prop :=
  IsSymmetricOn t₀ t₁ Q ∧
    IsPiecewiseSmoothHalfOpen t₀ t₁ Q ∧
    ∀ dx : ℝ → E, IsAdmissible t₀ t₁ 0 0 dx →
      Tendsto (fun t ↦ ⟪dx t, Q t (dx t)⟫_ℝ) (𝓝[<] t₁) (𝓝 0) ∧
      (∃ l₁ : ℝ, Tendsto (fun t ↦ ⟪deriv dx t, Q t (dx t)⟫_ℝ) (𝓝[<] t₁) (𝓝 l₁)) ∧
      (∃ l₂ : ℝ, Tendsto (fun t ↦ ⟪dx t, deriv Q t (dx t)⟫_ℝ) (𝓝[<] t₁) (𝓝 l₂))

omit [CompleteSpace E] in
/-- The identically zero operator family satisfies `HasBoundaryLimitCondition`. -/
theorem hasBoundaryLimitCondition_zero (t₀ t₁ : ℝ) :
    HasBoundaryLimitCondition t₀ t₁ (0 : ℝ → E →L[ℝ] E) := by
  refine ⟨fun _ _ _ _ ↦ by simp, ⟨continuousOn_const, fun b _ ↦ ?_⟩, fun dx _ ↦ ?_⟩
  · exact TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  · refine ⟨?_, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · simp
    · simp
    · have hzero : (fun t : ℝ ↦ deriv (0 : ℝ → E →L[ℝ] E) t) = 0 := deriv_zero
      simp [hzero]

omit [CompleteSpace E] in
/-- Helper: on `[t₀, b]` (`b < t₁`), the derivative of `t ↦ (1/2) * ⟪dx t, Q t (dx t)⟫_ℝ`
is `t ↦ ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1/2) * ⟪dx t, deriv Q t (dx t)⟫_ℝ` away from the finitely
many interior corner points of `dx` and `Q`. -/
private theorem hasDerivAt_half_quadratic {t₀ t₁ b : ℝ} (hb : b ∈ Ioo t₀ t₁)
    {Q : ℝ → E →L[ℝ] E} (hQsym : IsSymmetricOn t₀ t₁ Q) (hQpc : IsPiecewiseSmoothHalfOpen t₀ t₁ Q)
    {dx : ℝ → E} (hdx : IsPiecewiseSmooth t₀ t₁ dx) :
    ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ b ∧
      (∀ t ∈ Ioo t₀ b \ (τ : Set ℝ),
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪dx s, Q s (dx s)⟫_ℝ)
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) t) ∧
      ContinuousOn
        (fun t ↦ ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)
        (Ioo t₀ b \ (τ : Set ℝ)) := by
  have hsub_uIcc : uIcc t₀ b ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le hb.1.le, uIcc_of_le (hb.1.le.trans hb.2.le)]
    exact Icc_subset_Icc_right hb.2.le
  obtain ⟨τ₁, -, -, hdiff_dx, hcont_dx⟩ :=
    IsPiecewiseSmooth.exists_corners hb.1 (hdx.mono hsub_uIcc)
  obtain ⟨τ₂, -, hC1_Q⟩ := (hQpc.2 b hb).exists_breakpoints
  let τ := (τ₁ ∪ τ₂).filter (· ∈ Ioo t₀ b)
  have hτsub : (τ : Set ℝ) ⊆ Ioo t₀ b := fun t ht ↦
    (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
  have hdiff_Q : ∀ t ∈ Ioo t₀ b \ (τ : Set ℝ), DifferentiableAt ℝ Q t := fun t htmem ↦ by
    obtain ⟨c, d, htcd, hsub, hdisj⟩ :=
      TauCeti.exists_Icc_subset_uIcc_disjoint (a := t₀) (b := b)
        (τ₁ ∪ τ₂).finite_toSet.isClosed
        (by simpa [min_eq_left hb.1.le, max_eq_right hb.1.le] using htmem.1)
        (fun hmem ↦ htmem.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hmem, htmem.1⟩)))
    have hdisj₂ : Disjoint (τ₂ : Set ℝ) (Ioo c d) :=
      hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right)
    have hC1_Qcd : ContDiffOn ℝ 1 Q (Icc c d) := hC1_Q c d hsub hdisj₂
    exact (hC1_Qcd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds htcd.1 htcd.2)
  have hcont_Qderiv : ContinuousOn (deriv Q) (Ioo t₀ b \ (τ : Set ℝ)) := by
    intro t htmem
    obtain ⟨c, d, htcd, hsub, hdisj⟩ :=
      TauCeti.exists_Icc_subset_uIcc_disjoint (a := t₀) (b := b)
        (τ₁ ∪ τ₂).finite_toSet.isClosed
        (by simpa [min_eq_left hb.1.le, max_eq_right hb.1.le] using htmem.1)
        (fun hmem ↦ htmem.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hmem, htmem.1⟩)))
    have hcd' : c < d := htcd.1.trans htcd.2
    have hdisj₂ : Disjoint (τ₂ : Set ℝ) (Ioo c d) :=
      hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right)
    have hC1_Qcd : ContDiffOn ℝ 1 Q (Icc c d) := hC1_Q c d hsub hdisj₂
    have hcontw : ContinuousOn (derivWithin Q (Icc c d)) (Icc c d) :=
      hC1_Qcd.continuousOn_derivWithin
        (uniqueDiffOn_Icc (by simpa [min_eq_left hcd'.le, max_eq_right hcd'.le] using hcd')) le_rfl
    have heq : EqOn (derivWithin Q (Icc c d)) (deriv Q) (Ioo c d) := fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hcat : ContinuousAt (deriv Q) t :=
      ((hcontw.continuousWithinAt (Ioo_subset_Icc_self htcd)).continuousAt
        (Icc_mem_nhds htcd.1 htcd.2)).congr
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds htcd.1 htcd.2) fun s hs ↦ heq hs)
    exact hcat.continuousWithinAt
  have hnot₁ : ∀ t ∈ Ioo t₀ b \ (τ : Set ℝ), t ∈ Ioo t₀ b \ (τ₁ : Set ℝ) := fun t ht ↦
    ⟨ht.1, fun hmem ↦ ht.2 (Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_union_left _ hmem, ht.1⟩))⟩
  have hderiv : ∀ t ∈ Ioo t₀ b \ (τ : Set ℝ),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪dx s, Q s (dx s)⟫_ℝ)
        (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) t := by
    intro t htmem
    have hdx_d : HasDerivAt dx (deriv dx t) t := (hdiff_dx t (hnot₁ t htmem)).hasDerivAt
    have hQ_d : HasDerivAt Q (deriv Q t) t := (hdiff_Q t htmem).hasDerivAt
    have hQdx_d : HasDerivAt (fun s ↦ Q s (dx s))
        (deriv Q t (dx t) + Q t (deriv dx t)) t :=
      hQ_d.clm_apply hdx_d
    have hsym : ⟪dx t, Q t (deriv dx t)⟫_ℝ = ⟪deriv dx t, Q t (dx t)⟫_ℝ :=
      calc
        ⟪dx t, Q t (deriv dx t)⟫_ℝ = ⟪Q t (deriv dx t), dx t⟫_ℝ := real_inner_comm _ _
        _ = ⟪deriv dx t, Q t (dx t)⟫_ℝ :=
          hQsym t ⟨htmem.1.1.le, htmem.1.2.trans hb.2⟩ _ _
    have hinner_d : HasDerivAt (fun s ↦ ⟪dx s, Q s (dx s)⟫_ℝ)
        (2 * ⟪deriv dx t, Q t (dx t)⟫_ℝ + ⟪dx t, deriv Q t (dx t)⟫_ℝ) t := by
      refine (hdx_d.inner ℝ hQdx_d).congr_deriv ?_
      rw [inner_add_right, hsym]
      ring
    exact (hinner_d.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hcont : ContinuousOn
      (fun t ↦ ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)
      (Ioo t₀ b \ (τ : Set ℝ)) := by
    have hsub_ico : Ioo t₀ b \ (τ : Set ℝ) ⊆ Ico t₀ t₁ := fun t ht ↦
      ⟨ht.1.1.le, ht.1.2.trans hb.2⟩
    have hsub_uicc_dx : Ioo t₀ b \ (τ : Set ℝ) ⊆ uIcc t₀ t₁ := by
      rw [uIcc_of_le (hb.1.le.trans hb.2.le)]
      exact fun t ht ↦ ⟨ht.1.1.le, (ht.1.2.trans hb.2).le⟩
    have hcont_dx' : ContinuousOn dx (Ioo t₀ b \ (τ : Set ℝ)) :=
      hdx.continuousOn.mono hsub_uicc_dx
    have hcont_Q : ContinuousOn Q (Ioo t₀ b \ (τ : Set ℝ)) :=
      hQpc.1.mono hsub_ico
    have hcont_Qdx : ContinuousOn (fun t ↦ Q t (dx t)) (Ioo t₀ b \ (τ : Set ℝ)) :=
      hcont_Q.clm_apply hcont_dx'
    have hcont_dQdx : ContinuousOn (fun t ↦ deriv Q t (dx t)) (Ioo t₀ b \ (τ : Set ℝ)) :=
      hcont_Qderiv.clm_apply hcont_dx'
    exact ((hcont_dx.mono (fun t ht ↦ hnot₁ t ht)).inner hcont_Qdx).add
      (continuousOn_const.mul (hcont_dx'.inner hcont_dQdx))
  exact ⟨τ, hτsub, hderiv, hcont⟩

/-- Helper: measure restriction to `Ioc a b` equals measure restriction to `Ioo a b \ τ`
for any finite set `τ`. -/
theorem restrict_Ioc_eq_restrict_Ioo_sdiff {a b : ℝ} (τ : Finset ℝ) :
    volume.restrict (Ioc a b) = volume.restrict (Ioo a b \ (τ : Set ℝ)) := by
  refine Measure.restrict_congr_set ?_
  have hcompl : ((τ ∪ {a, b} : Finset ℝ) : Set ℝ).Countable :=
    (τ ∪ {a, b}).finite_toSet.countable
  filter_upwards [hcompl.ae_notMem volume] with t ht
  rw [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union, mem_insert_iff,
    mem_singleton_iff, not_or, not_or] at ht
  rcases ht with ⟨htτ, _, htb⟩
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨⟨ha, lt_of_le_of_ne hb htb⟩, htτ⟩
  · rintro ⟨⟨ha, hb⟩, -⟩
    exact ⟨ha, hb.le⟩

omit [CompleteSpace E] in
/-- On any compact prefix `[t₀, b]` with `t₀ < b < t₁`, the quadratic derivative is interval-
integrable and integrates to `(1/2) * ⟪dx b, Q b (dx b)⟫_ℝ`. -/
private theorem integral_quadratic_prefix {t₀ t₁ b : ℝ} (hb : b ∈ Ioo t₀ t₁)
    {Q : ℝ → E →L[ℝ] E} (hQsym : IsSymmetricOn t₀ t₁ Q) (hQpc : IsPiecewiseSmoothHalfOpen t₀ t₁ Q)
    {dx : ℝ → E} (hdx0 : dx t₀ = 0) (hdx : IsPiecewiseSmooth t₀ t₁ dx) :
    IntervalIntegrable
      (fun t ↦ ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)
      volume t₀ b ∧
    ∫ t in t₀..b,
      (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) =
      (1 / 2 : ℝ) * ⟪dx b, Q b (dx b)⟫_ℝ := by
  let g : ℝ → ℝ := fun t ↦
    ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ⟪dx t, Q t (dx t)⟫_ℝ
  obtain ⟨τ, -, hderiv, hcont⟩ := hasDerivAt_half_quadratic hb hQsym hQpc hdx
  have hsub_uicc_dx : Icc t₀ b ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le (hb.1.le.trans hb.2.le)]
    exact Icc_subset_Icc_right hb.2.le
  have hsub_ico : Icc t₀ b ⊆ Ico t₀ t₁ := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hcont_φ : ContinuousOn φ (Icc t₀ b) :=
    continuousOn_const.mul ((hdx.continuousOn.mono hsub_uicc_dx).inner
      ((hQpc.1.mono hsub_ico).clm_apply (hdx.continuousOn.mono hsub_uicc_dx)))
  have hbdd_g : Bornology.IsBounded (g '' Icc t₀ b) := by
    have hbdd_dx : Bornology.IsBounded (dx '' Icc t₀ b) :=
      (isCompact_Icc.image_of_continuousOn (hdx.continuousOn.mono hsub_uicc_dx)).isBounded
    have hbdd_Q : Bornology.IsBounded (Q '' Icc t₀ b) :=
      (isCompact_Icc.image_of_continuousOn (hQpc.1.mono hsub_ico)).isBounded
    have hbdd_deriv_dx : Bornology.IsBounded (deriv dx '' Icc t₀ b) := by
      refine hdx.isBounded_image_deriv.subset (image_mono ?_)
      rw [uIcc_of_le (hb.1.le.trans hb.2.le)]
      exact Icc_subset_Icc_right hb.2.le
    have hbdd_deriv_Q : Bornology.IsBounded (deriv Q '' Icc t₀ b) := by
      have hpcQ := hQpc.2 b hb
      refine hpcQ.isBounded_image_deriv.subset (image_mono ?_)
      rw [uIcc_of_le hb.1.le]
    obtain ⟨M₁, hM₁pos, hM₁⟩ := hbdd_dx.exists_pos_norm_le
    obtain ⟨M₂, hM₂pos, hM₂⟩ := hbdd_Q.exists_pos_norm_le
    obtain ⟨M₃, hM₃pos, hM₃⟩ := hbdd_deriv_dx.exists_pos_norm_le
    obtain ⟨M₄, _, hM₄⟩ := hbdd_deriv_Q.exists_pos_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨M₃ * (M₂ * M₁) + (1 / 2 : ℝ) * (M₁ * (M₄ * M₁)), ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have ht1 : ‖dx t‖ ≤ M₁ := hM₁ _ (mem_image_of_mem dx ht)
    have ht2 : ‖Q t‖ ≤ M₂ := hM₂ _ (mem_image_of_mem Q ht)
    have ht3 : ‖deriv dx t‖ ≤ M₃ := hM₃ _ (mem_image_of_mem (deriv dx) ht)
    have ht4 : ‖deriv Q t‖ ≤ M₄ := hM₄ _ (mem_image_of_mem (deriv Q) ht)
    have h1 : ‖⟪deriv dx t, Q t (dx t)⟫_ℝ‖ ≤ M₃ * (M₂ * M₁) := by
      refine (norm_inner_le_norm (deriv dx t) (Q t (dx t))).trans ?_
      exact mul_le_mul ht3 (((Q t).le_opNorm (dx t)).trans
        (mul_le_mul ht2 ht1 (norm_nonneg _) hM₂pos.le)) (norm_nonneg _) hM₃pos.le
    have h2 : ‖(1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ‖ ≤ (1 / 2 : ℝ) * (M₁ * (M₄ * M₁)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
      have h4pos : 0 ≤ M₄ := (norm_nonneg _).trans ht4
      have hinner2 : ‖⟪dx t, deriv Q t (dx t)⟫_ℝ‖ ≤ M₁ * (M₄ * M₁) :=
        (norm_inner_le_norm (dx t) (deriv Q t (dx t))).trans
          (mul_le_mul ht1 (((deriv Q t).le_opNorm (dx t)).trans
            (mul_le_mul ht4 ht1 (norm_nonneg _) h4pos)) (norm_nonneg _) hM₁pos.le)
      exact mul_le_mul_of_nonneg_left hinner2 (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hint_g : IntervalIntegrable g volume t₀ b := by
    obtain ⟨C, _, hC⟩ := hbdd_g.exists_pos_norm_le
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc t₀ b)) := by
      rw [restrict_Ioc_eq_restrict_Ioo_sdiff τ]
      exact hcont.aestronglyMeasurable (isOpen_Ioo.sdiff τ.finite_toSet.isClosed).measurableSet
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
    have hfin : volume (Icc t₀ b) < ⊤ := isCompact_Icc.measure_lt_top
    exact MeasureTheory.IntegrableOn.of_bound
      ((measure_mono Ioc_subset_Icc_self).trans_lt hfin) hmeas C (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t ht
      exact hC _ (mem_image_of_mem g (Ioc_subset_Icc_self ht)))
  have hinteq : ∫ t in t₀..b, g t = φ b - φ t₀ := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
      (Q := fun c d ↦ ∫ t in c..d, g t = φ d - φ c)
      (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) hb.1.le Subset.rfl
    · rcases eq_or_lt_of_le hcd with rfl | _
      · simp
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd (hcont_φ.mono hsub)
        (fun t ht ↦ hderiv t ⟨⟨(hsub (left_mem_Icc.2 hcd)).1.trans_lt ht.1,
          ht.2.trans_le (hsub (right_mem_Icc.2 hcd)).2⟩,
          fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) ht⟩)
        (hint_g.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hb.1.le]; exact hsub))
    · have hint1 : IntervalIntegrable g volume c m :=
        hint_g.mono_set (by
          rw [uIcc_of_le hcm, uIcc_of_le hb.1.le]
          exact (Icc_subset_Icc_right hmd).trans hsub)
      have hint2 : IntervalIntegrable g volume m d :=
        hint_g.mono_set (by
          rw [uIcc_of_le hmd, uIcc_of_le hb.1.le]
          exact (Icc_subset_Icc_left hcm).trans hsub)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h₁, h₂]
      abel
  refine ⟨hint_g, ?_⟩
  rw [hinteq]
  simp [φ, hdx0]

omit [CompleteSpace E] in
/-- Boundary-limit integration identity: under `HasBoundaryLimitCondition` on `Q` and zero boundary
conditions `dx t₀ = dx t₁ = 0`, the function
`t ↦ ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2) * ⟪dx t, deriv Q t (dx t)⟫_ℝ` is interval-integrable on
`[t₀, t₁]` and its integral from `t₀` to `t₁` vanishes. -/
theorem integral_quadratic_boundary_limit_eq_zero {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    {dx : ℝ → E} (hdx : IsAdmissible t₀ t₁ 0 0 dx) :
    IntervalIntegrable
      (fun t ↦ ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)
      volume t₀ t₁ ∧
    ∫ t in t₀..t₁,
      (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) = 0 := by
  obtain ⟨hQsym, hQpc, hlim⟩ := hQ
  obtain ⟨hlim0, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩ := hlim dx hdx
  let g : ℝ → ℝ := fun t ↦
    ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ
  have hlim_g : Tendsto g (𝓝[<] t₁) (𝓝 (l₁ + (1 / 2 : ℝ) * l₂)) :=
    hl₁.add (tendsto_const_nhds.mul hl₂)
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim_g 1 zero_lt_one
  let c := max ((t₀ + t₁) / 2) (t₁ - δ₁ / 2)
  have hct₀ : t₀ < c := lt_max_of_lt_left (by linarith)
  have hct₁ : c < t₁ := max_lt (by linarith) (by linarith)
  have hcδ : t₁ - δ₁ < c := lt_max_of_lt_right (by linarith)
  obtain ⟨hint_c, _⟩ :=
    integral_quadratic_prefix ⟨hct₀, hct₁⟩ hQsym hQpc hdx.left_eq hdx.isPiecewiseSmooth
  have hbound_tail : ∀ t ∈ Ico c t₁, ‖g t‖ ≤ ‖l₁ + (1 / 2 : ℝ) * l₂‖ + 1 := by
    intro t htmem
    have hlt : t < t₁ := htmem.2
    have hdist : dist t t₁ < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hlt)]
      linarith [hcδ.trans_le htmem.1]
    have hball : ‖g t - (l₁ + (1 / 2 : ℝ) * l₂)‖ ≤ 1 := by
      simpa [Real.dist_eq] using (hδ₁ hlt hdist).le
    have htri := norm_add_le (g t - (l₁ + (1 / 2 : ℝ) * l₂)) (l₁ + (1 / 2 : ℝ) * l₂)
    rw [sub_add_cancel] at htri
    linarith
  have hint_full : IntervalIntegrable g volume t₀ t₁ := by
    let bseq : ℕ → ℝ := fun n ↦ t₁ - (t₁ - c) / ((n : ℝ) + 2)
    have hb_mem : ∀ n : ℕ, bseq n ∈ Ioo c t₁ := fun n ↦ by
      have hpos1 : (0 : ℝ) < t₁ - c := sub_pos.2 hct₁
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_lt : (t₁ - c) / ((n : ℝ) + 2) < t₁ - c :=
        div_lt_self hpos1 (by linarith)
      constructor <;> dsimp [bseq] <;> linarith [div_pos hpos1 hpos2]
    let fseq : ℕ → ℝ → ℝ := fun n ↦ (Ioc c (bseq n)).indicator g
    have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (fseq n) (volume.restrict (Ioc c t₁)) := by
      intro n
      obtain ⟨hint_b, _⟩ :=
        integral_quadratic_prefix (⟨hct₀.trans (hb_mem n).1, (hb_mem n).2⟩ : bseq n ∈ Ioo t₀ t₁)
          hQsym hQpc hdx.left_eq hdx.isPiecewiseSmooth
      have hint_cb : IntegrableOn g (Ioc c (bseq n)) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (hb_mem n).1.le]
        exact hint_b.mono_set (by
          rw [uIcc_of_le (hb_mem n).1.le, uIcc_of_le (hct₀.trans (hb_mem n).1).le]
          exact Icc_subset_Icc_left hct₀.le)
      exact (hint_cb.integrable_indicator measurableSet_Ioc).aestronglyMeasurable.restrict
    have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioc c t₁)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop hf_meas ?_
      have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioc c t₁)), t ≠ t₁ := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [(countable_singleton t₁).ae_notMem volume] with t ht _
        exact ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t htIoc hnet1
      have hlt : t < t₁ := lt_of_le_of_ne htIoc.2 hnet1
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hlt) (sub_pos.2 hct₁))
      refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn ↦ ?_
      have hpos_c : (0 : ℝ) < t₁ - c := sub_pos.2 hct₁
      have hpos_M1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hle_MN : (M : ℝ) + 1 ≤ (n : ℝ) + 2 := by
        have : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        linarith
      have hdiv_le : (t₁ - c) / ((n : ℝ) + 2) ≤ (t₁ - c) / ((M : ℝ) + 1) :=
        div_le_div_of_nonneg_left hpos_c.le hpos_M1 hle_MN
      have hdiv_lt : (t₁ - c) / ((M : ℝ) + 1) < t₁ - t := by
        have h1 := mul_lt_mul_of_pos_left hM hpos_c
        rwa [mul_div_cancel₀ _ hpos_c.ne', mul_one_div] at h1
      have ht_le_b : t ≤ bseq n := by
        dsimp [bseq]
        linarith
      simp [fseq, htIoc.1, ht_le_b]
    have hint_tail : IntervalIntegrable g volume c t₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hct₁.le]
      have hfin : volume (Icc c t₁) < ⊤ := isCompact_Icc.measure_lt_top
      refine MeasureTheory.IntegrableOn.of_bound
        ((measure_mono Ioc_subset_Icc_self).trans_lt hfin) hmeas_g
        (‖l₁ + (1 / 2 : ℝ) * l₂‖ + 1) ?_
      have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioc c t₁)), t ≠ t₁ := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [(countable_singleton t₁).ae_notMem volume] with t ht _
        exact ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with t htIoc hnet1
      exact hbound_tail t ⟨htIoc.1.le, lt_of_le_of_ne htIoc.2 hnet1⟩
    exact hint_c.trans hint_tail
  have hint_icc : IntegrableOn g (Icc t₀ t₁) volume := by
    rw [← Ioc_union_left ht.le]
    exact hint_full.1.union (integrableOn_singleton (hx := by rw [Real.volume_singleton]; simp))
  have hcont_prim : ContinuousOn (fun b ↦ ∫ t in Ioc t₀ b, g t) (Icc t₀ t₁) :=
    intervalIntegral.continuousOn_primitive hint_icc
  have hIoo : Ioo t₀ t₁ ∈ 𝓝[<] t₁ :=
    mem_nhdsWithin.2 ⟨Ioi t₀, isOpen_Ioi, ht, fun _ hx ↦ hx⟩
  have htend_lhs : Tendsto (fun b ↦ ∫ t in t₀..b, g t) (𝓝[<] t₁)
      (𝓝 (∫ t in t₀..t₁, g t)) := by
    have hnhds_eq : 𝓝[<] t₁ = 𝓝[Ioo t₀ t₁] t₁ := by
      rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)), Ioi_inter_Iio]
    have htend_ioc : Tendsto (fun b ↦ ∫ t in Ioc t₀ b, g t) (𝓝[<] t₁)
        (𝓝 (∫ t in Ioc t₀ t₁, g t)) :=
      hnhds_eq ▸ ((hcont_prim.continuousWithinAt (right_mem_Icc.2 ht.le)).tendsto.mono_left
        (nhdsWithin_mono t₁ Ioo_subset_Icc_self))
    rw [intervalIntegral.integral_of_le ht.le]
    exact htend_ioc.congr' (Filter.eventuallyEq_of_mem hIoo fun b hb ↦
      (intervalIntegral.integral_of_le hb.1.le).symm)
  have htend_rhs : Tendsto (fun b ↦ ∫ t in t₀..b, g t) (𝓝[<] t₁) (𝓝 0) := by
    have hev : (fun b ↦ (1 / 2 : ℝ) * ⟪dx b, Q b (dx b)⟫_ℝ) =ᶠ[𝓝[<] t₁]
        (fun b ↦ ∫ t in t₀..b, g t) :=
      Filter.eventuallyEq_of_mem hIoo fun b hb ↦
        (integral_quadratic_prefix hb hQsym hQpc hdx.left_eq hdx.isPiecewiseSmooth).2.symm
    exact (by simpa using (tendsto_const_nhds.mul hlim0) :
      Tendsto (fun b ↦ (1 / 2 : ℝ) * ⟪dx b, Q b (dx b)⟫_ℝ) (𝓝[<] t₁) (𝓝 0)).congr' hev
  exact ⟨hint_full, tendsto_nhds_unique htend_lhs htend_rhs⟩

/-- Quadratic-shift integrand associated with an operator family `Q` along `xbar`:
`quadraticShiftIntegrand L Q xbar t x y =
  L t x y + ⟪y - deriv xbar t, Q t (x - xbar t)⟫_ℝ +
    (1 / 2) * ⟪x - xbar t, deriv Q t (x - xbar t)⟫_ℝ`. -/
noncomputable def quadraticShiftIntegrand (L : ℝ → E → E → ℝ) (Q : ℝ → E →L[ℝ] E)
    (xbar : ℝ → E) (t : ℝ) (x y : E) : ℝ :=
  L t x y + ⟪y - deriv xbar t, Q t (x - xbar t)⟫_ℝ +
    (1 / 2 : ℝ) * ⟪x - xbar t, deriv Q t (x - xbar t)⟫_ℝ

omit [CompleteSpace E] in
/-- Unfolding lemma for `quadraticShiftIntegrand`. -/
theorem quadraticShiftIntegrand_def (L : ℝ → E → E → ℝ) (Q : ℝ → E →L[ℝ] E)
    (xbar : ℝ → E) (t : ℝ) (x y : E) :
    quadraticShiftIntegrand L Q xbar t x y =
      L t x y + ⟪y - deriv xbar t, Q t (x - xbar t)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - xbar t, deriv Q t (x - xbar t)⟫_ℝ :=
  rfl

/-- The set of integrands `Z(L)(xbar)` relative to `xbar` generated by symmetric operator families
`Q` satisfying `HasBoundaryLimitCondition` whose resulting shifted integrand belongs to `Z(L)`. -/
def setOfIntegrandsRel (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E)
    (xbar : ℝ → E) : Set (ℝ → E → E → ℝ) :=
  {Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁ |
    ∃ Q : ℝ → E →L[ℝ] E, HasBoundaryLimitCondition t₀ t₁ Q ∧
      Lstar = quadraticShiftIntegrand L Q xbar}

/-- Unfolding lemma for `setOfIntegrandsRel`. -/
theorem mem_setOfIntegrandsRel_iff {L Lstar : ℝ → E → E → ℝ} {t₀ t₁ : ℝ} {x₀ x₁ : E}
    {xbar : ℝ → E} :
    Lstar ∈ setOfIntegrandsRel L t₀ t₁ x₀ x₁ xbar ↔
      Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁ ∧
        ∃ Q : ℝ → E →L[ℝ] E, HasBoundaryLimitCondition t₀ t₁ Q ∧
          Lstar = quadraticShiftIntegrand L Q xbar :=
  Iff.rfl

/-- The relative set of integrands `Z(L)(xbar)` is contained in `Z(L)`. -/
theorem setOfIntegrandsRel_subset (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E)
    (xbar : ℝ → E) :
    setOfIntegrandsRel L t₀ t₁ x₀ x₁ xbar ⊆ setOfIntegrands L t₀ t₁ x₀ x₁ :=
  fun _ hmem ↦ hmem.1

/-- Every `C¹` integrand `L` belongs to `setOfIntegrandsRel L t₀ t₁ x₀ x₁ xbar` (via `Q = 0`). -/
theorem self_mem_setOfIntegrandsRel {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ} {x₀ x₁ : E}
    (hL : IsIntegrandC1On L t₀ t₁) (xbar : ℝ → E) :
    L ∈ setOfIntegrandsRel L t₀ t₁ x₀ x₁ xbar := by
  refine ⟨self_mem_setOfIntegrands hL, 0, hasBoundaryLimitCondition_zero t₀ t₁, ?_⟩
  funext t x y
  have hz : deriv (0 : ℝ → E →L[ℝ] E) = 0 := deriv_zero
  simp [quadraticShiftIntegrand, hz]

/-- Quadratic-shift functional increment identity: for any `C¹` integrand `L`, any operator family
`Q` satisfying `HasBoundaryLimitCondition`, and any admissible curves `x, xbar ∈ D` with
`dx = x - xbar`,
`S(L)(x) - S(L)(xbar) = ∫ t in t₀..t₁,
  [L(t, xbar(t) + dx(t), deriv xbar(t) + deriv dx(t))
    + ⟪deriv dx(t), Q(t) dx(t)⟫_ℝ + (1/2) * ⟪dx(t), deriv Q(t) dx(t)⟫_ℝ
    - L(t, xbar(t), deriv xbar(t))]`. -/
theorem action_sub_eq_quadratic_shift {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    let dx : ℝ → E := fun t ↦ x t - xbar t
    action L t₀ t₁ x - action L t₀ t₁ xbar =
      ∫ t in t₀..t₁,
        (L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
          ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
          L t (xbar t) (deriv xbar t)) := by
  intro dx
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar
  obtain ⟨hint_q, hzero_q⟩ := integral_quadratic_boundary_limit_eq_zero ht hQ hdx_adm
  have hint_Lx : IntervalIntegrable (fun t ↦ L t (x t) (deriv x t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hL.1 hx.1
  have hint_Lxbar : IntervalIntegrable (fun t ↦ L t (xbar t) (deriv xbar t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hL.1 hxbar.1
  obtain ⟨τ, -, -, hdiff_x, _⟩ := hx.1.exists_corners ht
  obtain ⟨τ', -, -, hdiff_xbar, _⟩ := hxbar.1.exists_corners ht
  have hae_eq : ∀ᵐ t ∂volume, t ∈ uIoc t₀ t₁ →
      L t (x t) (deriv x t) = L t (xbar t + dx t) (deriv xbar t + deriv dx t) := by
    have hS : ∀ᵐ t ∂volume, t ∉ ((τ ∪ τ' ∪ {t₁} : Finset ℝ) : Set ℝ) :=
      (τ ∪ τ' ∪ {t₁}).finite_toSet.countable.ae_notMem volume
    rw [uIoc_of_le ht.le]
    filter_upwards [hS] with t htS htIoc
    simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff, not_or] at htS
    have htIoo : t ∈ Ioo t₀ t₁ := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htS.2⟩
    have hdx_d : deriv dx t = deriv x t - deriv xbar t :=
      deriv_sub (hdiff_x t ⟨htIoo, htS.1.1⟩) (hdiff_xbar t ⟨htIoo, htS.1.2⟩)
    simp only [dx, add_sub_cancel, hdx_d]
  have hcongr : (∫ t in t₀..t₁, L t (x t) (deriv x t)) =
      ∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t) :=
    intervalIntegral.integral_congr_ae hae_eq
  have hint_Lx' : IntervalIntegrable
      (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t)) volume t₀ t₁ := by
    refine hint_Lx.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact hae_eq
  rw [action_def, action_def, hcongr]
  have hcomb :
      (∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t)) -
        (∫ t in t₀..t₁, L t (xbar t) (deriv xbar t)) =
      ((∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t)) +
        (∫ t in t₀..t₁,
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ))) -
        (∫ t in t₀..t₁, L t (xbar t) (deriv xbar t)) := by
    rw [hzero_q, add_zero]
  rw [hcomb, ← intervalIntegral.integral_add hint_Lx' hint_q,
    ← intervalIntegral.integral_sub (hint_Lx'.add hint_q) hint_Lxbar]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
  ring

/-- Pointwise first-order Taylor identity with Lagrange remainder: if `x' ↦ L(t, x', y + ξ)` is
differentiable everywhere, then for any `xbar, η, y, ξ : E` there exists `θ ∈ (0, 1)` such that
`L(t, xbar + η, y + ξ) + ⟪ξ, Q₀ η⟫_ℝ + (1/2) * ⟪η, Q₁ η⟫_ℝ - L(t, xbar, y)
  = weierstrassE L t xbar y (y + ξ)
    + (⟪Q₀ η, ξ⟫_ℝ + ⟪gradX L t (xbar + θ • η) (y + ξ) - gradX L t xbar y, η⟫_ℝ)
    + (1/2) * ⟪η, Q₁ η⟫_ℝ
    + (⟪gradX L t xbar y, η⟫_ℝ + ⟪gradY L t xbar y, ξ⟫_ℝ)`. -/
theorem firstOrder_weierstrass_pointwise (L : ℝ → E → E → ℝ) (t : ℝ) (xbar η y ξ : E)
    (hdiff : ∀ x' : E, DifferentiableAt ℝ (fun u ↦ L t u (y + ξ)) x')
    (Q₀ Q₁ : E →L[ℝ] E) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      L t (xbar + η) (y + ξ) + ⟪ξ, Q₀ η⟫_ℝ + (1 / 2 : ℝ) * ⟪η, Q₁ η⟫_ℝ - L t xbar y =
        weierstrassE L t xbar y (y + ξ) +
          (⟪Q₀ η, ξ⟫_ℝ + ⟪gradX L t (xbar + θ • η) (y + ξ) - gradX L t xbar y, η⟫_ℝ) +
          (1 / 2 : ℝ) * ⟪η, Q₁ η⟫_ℝ +
          (⟪gradX L t xbar y, η⟫_ℝ + ⟪gradY L t xbar y, ξ⟫_ℝ) := by
  let g : ℝ → ℝ := fun u ↦ L t (xbar + u • η) (y + ξ)
  have hg : ∀ u : ℝ, HasDerivAt g (⟪gradX L t (xbar + u • η) (y + ξ), η⟫_ℝ) u := by
    intro u
    have hline : HasDerivAt (fun s : ℝ ↦ xbar + s • η) η u := by
      simpa using (hasFDerivAt_id u).smul_const η |>.const_add xbar |>.hasDerivAt
    have hF := (hdiff (xbar + u • η)).hasFDerivAt.comp_hasDerivAt u hline
    rw [inner_gradX_eq_fderiv]
    exact hF
  obtain ⟨θ, hθmem, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun u ↦ ⟪gradX L t (xbar + u • η) (y + ξ), η⟫_ℝ) zero_lt_one
    (fun u _ ↦ (hg u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hg u)
  rw [sub_zero, div_one] at hslope
  have hmvt : L t (xbar + η) (y + ξ) = L t xbar (y + ξ) +
      ⟪gradX L t (xbar + θ • η) (y + ξ), η⟫_ℝ := by
    have hg1 : g 1 = L t (xbar + η) (y + ξ) := by simp [g]
    have hg0 : g 0 = L t xbar (y + ξ) := by simp [g]
    linarith [hslope, hg1, hg0]
  have hq0 : ⟪ξ, Q₀ η⟫_ℝ = ⟪Q₀ η, ξ⟫_ℝ := real_inner_comm (Q₀ η) ξ
  refine ⟨θ, hθmem, ?_⟩
  rw [weierstrassE_def, add_sub_cancel_left, inner_sub_left, hmvt, hq0]
  ring

/-- Pointwise second-order Taylor identity with Lagrange remainder: if `x' ↦ gradX L t x' (y + ξ)`
is differentiable everywhere, then for any `xbar, η, y, ξ : E` there exists `θ ∈ (0, 1)` such that
`L(t, xbar + η, y + ξ) + ⟪ξ, Q₀ η⟫_ℝ + (1/2) * ⟪η, Q₁ η⟫_ℝ - L(t, xbar, y)
  = weierstrassE L t xbar y (y + ξ)
    + (⟪Q₀ η, ξ⟫_ℝ + ⟪gradX L t xbar (y + ξ) - gradX L t xbar y, η⟫_ℝ)
    + (1/2) * ⟪η, (Q₁ + hessX L t (xbar + θ • η) (y + ξ)) η⟫_ℝ
    + (⟪gradX L t xbar y, η⟫_ℝ + ⟪gradY L t xbar y, ξ⟫_ℝ)`. -/
theorem secondOrder_weierstrass_pointwise (L : ℝ → E → E → ℝ) (t : ℝ) (xbar η y ξ : E)
    (hdiff1 : ∀ x' : E, DifferentiableAt ℝ (fun u ↦ L t u (y + ξ)) x')
    (hdiff2 : ∀ x' : E, DifferentiableAt ℝ (fun u ↦ gradX L t u (y + ξ)) x')
    (Q₀ Q₁ : E →L[ℝ] E) :
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      L t (xbar + η) (y + ξ) + ⟪ξ, Q₀ η⟫_ℝ + (1 / 2 : ℝ) * ⟪η, Q₁ η⟫_ℝ - L t xbar y =
        weierstrassE L t xbar y (y + ξ) +
          (⟪Q₀ η, ξ⟫_ℝ + ⟪gradX L t xbar (y + ξ) - gradX L t xbar y, η⟫_ℝ) +
          (1 / 2 : ℝ) * ⟪η, (Q₁ + hessX L t (xbar + θ • η) (y + ξ)) η⟫_ℝ +
          (⟪gradX L t xbar y, η⟫_ℝ + ⟪gradY L t xbar y, ξ⟫_ℝ) := by
  let h : ℝ → ℝ := fun u ↦ L t (xbar + u • η) (y + ξ)
  let h' : ℝ → ℝ := fun u ↦ ⟪gradX L t (xbar + u • η) (y + ξ), η⟫_ℝ
  let h'' : ℝ → ℝ := fun u ↦ ⟪hessX L t (xbar + u • η) (y + ξ) η, η⟫_ℝ
  have hh1 : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ xbar + s • η) η u := by
      simpa using (hasFDerivAt_id u).smul_const η |>.const_add xbar |>.hasDerivAt
    have hF := (hdiff1 (xbar + u • η)).hasFDerivAt.comp_hasDerivAt u hline
    dsimp only [h']
    rw [inner_gradX_eq_fderiv]
    exact hF
  have hh2 : ∀ u : ℝ, HasDerivAt h' (h'' u) u := fun u ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ xbar + s • η) η u := by
      simpa using (hasFDerivAt_id u).smul_const η |>.const_add xbar |>.hasDerivAt
    have hG : HasDerivAt (fun s : ℝ ↦ gradX L t (xbar + s • η) (y + ξ))
        (hessX L t (xbar + u • η) (y + ξ) η) u := by
      rw [hessX_eq_of_hasFDerivAt (hdiff2 (xbar + u • η)).hasFDerivAt]
      exact (hdiff2 (xbar + u • η)).hasFDerivAt.comp_hasDerivAt u hline
    refine (hG.inner ℝ (hasDerivAt_const u η)).congr_deriv ?_
    simp [h'']
  let g₁ : ℝ → ℝ := fun u ↦ h 1 - h u - (1 - u) * h' u
  let g₂ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (1 - u) ^ 2
  have hg₁ : ∀ u : ℝ, HasDerivAt g₁ (-(1 - u) * h'' u) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hprod : HasDerivAt (fun s : ℝ ↦ (1 - s) * h' s)
        ((-1 : ℝ) * h' u + (1 - u) * h'' u) u :=
      hlin.mul (hh2 u)
    have hsub1 : HasDerivAt (fun s : ℝ ↦ h 1 - h s) (-h' u) u := by
      simpa using (hh1 u).const_sub (h 1)
    exact (hsub1.sub hprod).congr_deriv (by ring)
  have hg₂ : ∀ u : ℝ, HasDerivAt g₂ (-(1 - u)) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    exact ((hlin.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  obtain ⟨θ, hθmem, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g₁ (fun u ↦ -(1 - u) * h'' u)
    zero_lt_one (fun u _ ↦ (hg₁ u).continuousAt.continuousWithinAt) (fun u _ ↦ hg₁ u)
    g₂ (fun u ↦ -(1 - u)) (fun u _ ↦ (hg₂ u).continuousAt.continuousWithinAt) (fun u _ ↦ hg₂ u)
  have h1mθ : (0 : ℝ) < 1 - θ := sub_pos.2 hθmem.2
  have htaylor : h 1 - h 0 - h' 0 = (1 / 2 : ℝ) * h'' θ := by
    have hraw : (g₂ 1 - g₂ 0) * (-(1 - θ) * h'' θ) = (g₁ 1 - g₁ 0) * (-(1 - θ)) := hratio
    have hg10 : g₁ 1 - g₁ 0 = -(h 1 - h 0 - h' 0) := by simp [g₁]
    have hg20 : g₂ 1 - g₂ 0 = -(1 / 2 : ℝ) := by simp [g₂]
    rw [hg10, hg20] at hraw
    have h1mθ_ne : 1 - θ ≠ 0 := h1mθ.ne'
    have h2 : (1 / 2 : ℝ) * h'' θ = h 1 - h 0 - h' 0 := by
      calc
        (1 / 2 : ℝ) * h'' θ =
            (-(1 / 2 : ℝ) * (-(1 - θ) * h'' θ)) / (1 - θ) := by field_simp
        _ = (-(h 1 - h 0 - h' 0) * (-(1 - θ))) / (1 - θ) := by rw [hraw]
        _ = h 1 - h 0 - h' 0 := by field_simp
    exact h2.symm
  have h2_eq : ⟪η, (Q₁ + hessX L t (xbar + θ • η) (y + ξ)) η⟫_ℝ =
      ⟪η, Q₁ η⟫_ℝ + h'' θ := by
    rw [add_apply, inner_add_right, real_inner_comm (hessX L t (xbar + θ • η) (y + ξ) η) η]
  have hmvt : L t (xbar + η) (y + ξ) = L t xbar (y + ξ) +
      ⟪gradX L t xbar (y + ξ), η⟫_ℝ + (1 / 2 : ℝ) * h'' θ := by
    have hh1_val : h 1 = L t (xbar + η) (y + ξ) := by simp [h]
    have hh0_val : h 0 = L t xbar (y + ξ) := by simp [h]
    have hhp_val : h' 0 = ⟪gradX L t xbar (y + ξ), η⟫_ℝ := by simp [h']
    linarith [htaylor, hh1_val, hh0_val, hhp_val]
  have hq0 : ⟪ξ, Q₀ η⟫_ℝ = ⟪Q₀ η, ξ⟫_ℝ := real_inner_comm (Q₀ η) ξ
  refine ⟨θ, hθmem, ?_⟩
  rw [weierstrassE_def, add_sub_cancel_left, inner_sub_left, hmvt, hq0, h2_eq]
  ring

/-- First-order Riccati-shifted increment integrand along `xbar`:
`E(L)(t, xbar(t), deriv xbar(t), deriv xbar(t) + ξ)
  + ⟪Q(t) η, ξ⟫_ℝ + ⟪gradX L t (xbar(t) + θ • η) (deriv xbar(t) + ξ) -
      gradX L t (xbar(t)) (deriv xbar(t)), η⟫_ℝ
  + (1/2) * ⟪η, deriv Q t η⟫_ℝ`. -/
noncomputable def firstOrderSufficientExpr (L : ℝ → E → E → ℝ) (Q : ℝ → E →L[ℝ] E)
    (xbar : ℝ → E) (t θ : ℝ) (ξ η : E) : ℝ :=
  weierstrassAlong L xbar t ξ +
    (⟪Q t η, ξ⟫_ℝ + ⟪gradX L t (xbar t + θ • η) (deriv xbar t + ξ) -
      gradX L t (xbar t) (deriv xbar t), η⟫_ℝ) +
    (1 / 2 : ℝ) * ⟪η, deriv Q t η⟫_ℝ

/-- Unfolding lemma for `firstOrderSufficientExpr`. -/
theorem firstOrderSufficientExpr_def (L : ℝ → E → E → ℝ) (Q : ℝ → E →L[ℝ] E)
    (xbar : ℝ → E) (t θ : ℝ) (ξ η : E) :
    firstOrderSufficientExpr L Q xbar t θ ξ η =
      weierstrassAlong L xbar t ξ +
        (⟪Q t η, ξ⟫_ℝ + ⟪gradX L t (xbar t + θ • η) (deriv xbar t + ξ) -
          gradX L t (xbar t) (deriv xbar t), η⟫_ℝ) +
        (1 / 2 : ℝ) * ⟪η, deriv Q t η⟫_ℝ :=
  rfl

/-- Second-order Riccati-shifted increment integrand along `xbar`:
`E(L)(t, xbar(t), deriv xbar(t), deriv xbar(t) + ξ)
  + ⟪Q(t) η, ξ⟫_ℝ + ⟪gradX L t (xbar(t)) (deriv xbar(t) + ξ) -
      gradX L t (xbar(t)) (deriv xbar(t)), η⟫_ℝ
  + (1/2) * ⟪η, (deriv Q t + hessX L t (xbar(t) + θ • η) (deriv xbar(t) + ξ)) η⟫_ℝ`. -/
noncomputable def secondOrderSufficientExpr (L : ℝ → E → E → ℝ) (Q : ℝ → E →L[ℝ] E)
    (xbar : ℝ → E) (t θ : ℝ) (ξ η : E) : ℝ :=
  weierstrassAlong L xbar t ξ +
    (⟪Q t η, ξ⟫_ℝ + ⟪gradX L t (xbar t) (deriv xbar t + ξ) -
      gradX L t (xbar t) (deriv xbar t), η⟫_ℝ) +
    (1 / 2 : ℝ) * ⟪η, (deriv Q t + hessX L t (xbar t + θ • η) (deriv xbar t + ξ)) η⟫_ℝ

/-- Unfolding lemma for `secondOrderSufficientExpr`. -/
theorem secondOrderSufficientExpr_def (L : ℝ → E → E → ℝ) (Q : ℝ → E →L[ℝ] E)
    (xbar : ℝ → E) (t θ : ℝ) (ξ η : E) :
    secondOrderSufficientExpr L Q xbar t θ ξ η =
      weierstrassAlong L xbar t ξ +
        (⟪Q t η, ξ⟫_ℝ + ⟪gradX L t (xbar t) (deriv xbar t + ξ) -
          gradX L t (xbar t) (deriv xbar t), η⟫_ℝ) +
        (1 / 2 : ℝ) * ⟪η, (deriv Q t + hessX L t (xbar t + θ • η) (deriv xbar t + ξ)) η⟫_ℝ :=
  rfl

omit [CompleteSpace E] in
/-- Helper: interval integrability and uniform norm bound for `G(t, xbar(t) + s • dx(t), ycurve(t))`
when `xbar, dx` are piecewise smooth (`ycurve = deriv xbar + deriv dx`). -/
private theorem intervalIntegrable_and_bound_along_stateShift {V : Type*}
    [NormedAddCommGroup V] {G : ℝ → E → E → V} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hG : ContinuousOn (fun p : ℝ × E × E ↦ G p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ))
    {xbar dx : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar) (hdx : IsPiecewiseSmooth t₀ t₁ dx) :
    (∀ s : ℝ, IntervalIntegrable
      (fun t ↦ G t (xbar t + s • dx t) (deriv xbar t + deriv dx t)) volume t₀ t₁) ∧
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-1 : ℝ) 2,
      ‖G t (xbar t + s • dx t) (deriv xbar t + deriv dx t)‖ ≤ C := by
  obtain ⟨τ₁, -, hC1_1, _, hcont_xbar⟩ := hxbar.exists_corners ht
  obtain ⟨τ₂, -, hC1_2, _, hcont_dx⟩ := hdx.exists_corners ht
  let τ : Finset ℝ := τ₁ ∪ τ₂
  have hcont_xb_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.continuousOn
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.continuousOn
  have hpt : ∀ t ∈ Icc t₀ t₁, ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 2,
      ‖G t (xbar t + s • dx t) (deriv xbar t + deriv dx t)‖ ≤ C := fun t htIcc ↦ by
    have hcs : ContinuousOn
        (fun s : ℝ ↦ G t (xbar t + s • dx t) (deriv xbar t + deriv dx t)) (Icc (-1 : ℝ) 2) :=
      hG.comp (continuousOn_const.prodMk
        ((continuousOn_const.add (continuousOn_id.smul continuousOn_const)).prodMk
          continuousOn_const))
        fun _ _ ↦ ⟨htIcc, mem_univ _⟩
    obtain ⟨C, hCp, hC⟩ :=
      (isCompact_Icc.image_of_continuousOn hcs).isBounded.exists_pos_norm_le
    exact ⟨C, hCp.le, fun s hs ↦ hC _ (mem_image_of_mem _ hs)⟩
  have hbdd : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-1 : ℝ) 2,
      ‖G t (xbar t + s • dx t) (deriv xbar t + deriv dx t)‖ ≤ C := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
      (Q := fun c d ↦ ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc c d, ∀ s ∈ Icc (-1 : ℝ) 2,
        ‖G t (xbar t + s • dx t) (deriv xbar t + deriv dx t)‖ ≤ C)
      (fun c d hcd hsub hdisj ↦ ?_) (fun c m d _ _ _ h₁ h₂ ↦ ?_) ht.le Subset.rfl
    · obtain ⟨Cc, hCc0, hCc⟩ := hpt c (hsub (left_mem_Icc.2 hcd))
      obtain ⟨Cd, _, hCd⟩ := hpt d (hsub (right_mem_Icc.2 hcd))
      rcases eq_or_lt_of_le hcd with rfl | hcd'
      · exact ⟨Cc, hCc0, fun t ht' s hs ↦ by rw [le_antisymm ht'.2 ht'.1]; exact hCc s hs⟩
      have hC1a := hC1_1 c d hsub (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_left))
      have hC1b := hC1_2 c d hsub (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right))
      have hu : UniqueDiffOn ℝ (Icc c d) :=
        uniqueDiffOn_Icc (by simpa [min_eq_left hcd'.le, max_eq_right hcd'.le] using hcd')
      have hdx1 := hC1a.continuousOn_derivWithin hu le_rfl
      have hdx2 := hC1b.continuousOn_derivWithin hu le_rfl
      have hcont_K : ContinuousOn
          (fun q : ℝ × ℝ ↦ G q.2 (xbar q.2 + q.1 • dx q.2)
            (derivWithin xbar (Icc c d) q.2 + derivWithin dx (Icc c d) q.2))
          (Icc (-1 : ℝ) 2 ×ˢ Icc c d) :=
        hG.comp (continuousOn_snd.prodMk
          (((hC1a.continuousOn.comp continuousOn_snd
              (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2)).add
            (continuousOn_fst.smul
              (hC1b.continuousOn.comp continuousOn_snd
                (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2)))).prodMk
            ((hdx1.comp continuousOn_snd (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2)).add
              (hdx2.comp continuousOn_snd (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2)))))
          fun (q : ℝ × ℝ) hq ↦ ⟨hsub (mem_prod.1 hq).2, mem_univ _⟩
      obtain ⟨Ccd, hCcd0, hCcd⟩ :=
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          hcont_K).isBounded.exists_pos_norm_le
      refine ⟨max Ccd (max Cc Cd), le_max_of_le_left hCcd0.le, fun t htIcc s hs ↦ ?_⟩
      rcases eq_or_lt_of_le htIcc.1 with rfl | hlt1
      · exact (hCc s hs).trans (le_max_of_le_right (le_max_left _ _))
      · rcases eq_or_lt_of_le htIcc.2 with rfl | hlt2
        · exact (hCd s hs).trans (le_max_of_le_right (le_max_right _ _))
        · rw [(derivWithin_of_mem_nhds (Icc_mem_nhds hlt1 hlt2)).symm,
            (derivWithin_of_mem_nhds (f := dx) (Icc_mem_nhds hlt1 hlt2)).symm]
          exact (hCcd _ (mem_image_of_mem _ (mk_mem_prod hs htIcc))).trans (le_max_left _ _)
    · obtain ⟨C₁, hC₁0, hC₁⟩ := h₁
      obtain ⟨C₂, _, hC₂⟩ := h₂
      refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun t htIcc s hs ↦ ?_⟩
      rcases le_or_gt t m with htm | hmt
      · exact (hC₁ t ⟨htIcc.1, htm⟩ s hs).trans (le_max_left _ _)
      · exact (hC₂ t ⟨hmt.le, htIcc.2⟩ s hs).trans (le_max_right _ _)
  refine ⟨fun s ↦ ?_, hbdd⟩
  let gs : ℝ → V := fun t ↦ G t (xbar t + s • dx t) (deriv xbar t + deriv dx t)
  have hsub : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hcont_gs : ContinuousOn gs (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
    have hjet : ContinuousOn
        (fun t ↦ (t, xbar t + s • dx t, deriv xbar t + deriv dx t))
        (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      continuousOn_id.prodMk
        (((hcont_xb_icc.mono hsub).add (continuousOn_const.smul (hcont_dx_icc.mono hsub))).prodMk
          ((hcont_xbar.mono fun t (ht' : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)) ↦
              ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ h)⟩).add
            (hcont_dx.mono fun t (ht' : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)) ↦
              ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_right _ h)⟩)))
    exact hG.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩
  have hbdd_gs : Bornology.IsBounded (gs '' Icc t₀ t₁) := by
    obtain ⟨C, _, hC⟩ : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc t₀ t₁, ‖gs t‖ ≤ C := by
      refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
        (Q := fun c d ↦ ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc c d, ‖gs t‖ ≤ C)
        (fun c d hcd hsub_cd hdisj ↦ ?_) (fun c m d _ _ _ h₁ h₂ ↦ ?_) ht.le Subset.rfl
      · rcases eq_or_lt_of_le hcd with rfl | hcd'
        · exact ⟨‖gs c‖, norm_nonneg _, fun t ht' ↦ by rw [le_antisymm ht'.2 ht'.1]⟩
        have hC1a := hC1_1 c d hsub_cd
          (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_left))
        have hC1b := hC1_2 c d hsub_cd
          (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right))
        have hu : UniqueDiffOn ℝ (Icc c d) :=
          uniqueDiffOn_Icc (by simpa [min_eq_left hcd'.le, max_eq_right hcd'.le] using hcd')
        have hcont_cd : ContinuousOn
            (fun t ↦ G t (xbar t + s • dx t)
              (derivWithin xbar (Icc c d) t + derivWithin dx (Icc c d) t)) (Icc c d) :=
          hG.comp (continuousOn_id.prodMk
            ((hC1a.continuousOn.add (continuousOn_const.smul hC1b.continuousOn)).prodMk
              ((hC1a.continuousOn_derivWithin hu le_rfl).add
                (hC1b.continuousOn_derivWithin hu le_rfl))))
            fun t ht' ↦ ⟨hsub_cd ht', mem_univ _⟩
        obtain ⟨Ccd, hCcd0, hCcd⟩ :=
          (isCompact_Icc.image_of_continuousOn hcont_cd).isBounded.exists_pos_norm_le
        refine ⟨max Ccd (max ‖gs c‖ ‖gs d‖), le_max_of_le_left hCcd0.le, fun t htIcc ↦ ?_⟩
        rcases eq_or_lt_of_le htIcc.1 with rfl | hlt1
        · exact le_max_of_le_right (le_max_left _ _)
        · rcases eq_or_lt_of_le htIcc.2 with rfl | hlt2
          · exact le_max_of_le_right (le_max_right _ _)
          · dsimp only [gs]
            rw [(derivWithin_of_mem_nhds (Icc_mem_nhds hlt1 hlt2)).symm,
              (derivWithin_of_mem_nhds (f := dx) (Icc_mem_nhds hlt1 hlt2)).symm]
            exact (hCcd _ (mem_image_of_mem _ htIcc)).trans (le_max_left _ _)
      · obtain ⟨C₁, hC₁0, hC₁⟩ := h₁
        obtain ⟨C₂, _, hC₂⟩ := h₂
        refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun t htIcc ↦ ?_⟩
        rcases le_or_gt t m with htm | hmt
        · exact (hC₁ t ⟨htIcc.1, htm⟩).trans (le_max_left _ _)
        · exact (hC₂ t ⟨hmt.le, htIcc.2⟩).trans (le_max_right _ _)
    exact isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨t, ht', rfl⟩; exact hC t ht'⟩
  obtain ⟨C, _, hC⟩ := hbdd_gs.exists_pos_norm_le
  have hmeas : AEStronglyMeasurable gs (volume.restrict (Ioc t₀ t₁)) := by
    rw [restrict_Ioc_eq_restrict_Ioo_sdiff τ]
    exact hcont_gs.aestronglyMeasurable (isOpen_Ioo.sdiff τ.finite_toSet.isClosed).measurableSet
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  exact MeasureTheory.IntegrableOn.of_bound
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top) hmeas C (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht' ↦
        hC _ (mem_image_of_mem gs (Ioc_subset_Icc_self ht')))

/-- Helper: interval integrability of the state-shifted `gradX L` inner product along `xbar, dx`. -/
private theorem intervalIntegrable_gradX_stateShift {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {xbar dx : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar) (hdx : IsPiecewiseSmooth t₀ t₁ dx)
    (u : ℝ) :
    IntervalIntegrable
      (fun t ↦ ⟪gradX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ)
      volume t₀ t₁ := by
  obtain ⟨hgx_vec, _⟩ := intervalIntegrable_and_bound_along_stateShift ht hL.2.1 hxbar hdx
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.continuousOn
  obtain ⟨Ndx, _, hNdx⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_dx_icc).isBounded.exists_pos_norm_le
  obtain ⟨τ₁, -, _, _, hcont_xb⟩ := hxbar.exists_corners ht
  obtain ⟨τ₂, -, _, _, hcont_dx'⟩ := hdx.exists_corners ht
  let τ := τ₁ ∪ τ₂
  have hsub : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hcont_xb_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.continuousOn
  have hjet : ContinuousOn
      (fun t ↦ (t, xbar t + u • dx t, deriv xbar t + deriv dx t))
      (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    continuousOn_id.prodMk
      (((hcont_xb_icc.mono hsub).add (continuousOn_const.smul (hcont_dx_icc.mono hsub))).prodMk
        ((hcont_xb.mono fun t (ht' : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)) ↦
            ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ h)⟩).add
          (hcont_dx'.mono fun t (ht' : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)) ↦
            ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_right _ h)⟩)))
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ⟪gradX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ)
      (volume.restrict (Ioc t₀ t₁)) := by
    rw [restrict_Ioc_eq_restrict_Ioo_sdiff τ]
    exact ((hL.2.1.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩).inner
      (hcont_dx_icc.mono hsub)).aestronglyMeasurable
      (isOpen_Ioo.sdiff τ.finite_toSet.isClosed).measurableSet
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  exact MeasureTheory.Integrable.mono' ((hgx_vec u).1.norm.mul_const Ndx) hmeas (by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t htIoc ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (hNdx _ (mem_image_of_mem dx (Ioc_subset_Icc_self htIoc))) (norm_nonneg _)))

/-- Helper: interval integrability of
`t ↦ ⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ`. -/
private theorem intervalIntegrable_hessX_stateShift {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {xbar dx : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar) (hdx : IsPiecewiseSmooth t₀ t₁ dx)
    (u : ℝ) :
    IntervalIntegrable
      (fun t ↦ ⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ)
      volume t₀ t₁ := by
  obtain ⟨hhx_op, _⟩ := intervalIntegrable_and_bound_along_stateShift ht hL.2.1 hxbar hdx
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.continuousOn
  obtain ⟨Ndx, hNdxpos, hNdx⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_dx_icc).isBounded.exists_pos_norm_le
  obtain ⟨τ₁, -, _, _, hcont_xb⟩ := hxbar.exists_corners ht
  obtain ⟨τ₂, -, _, _, hcont_dx'⟩ := hdx.exists_corners ht
  let τ := τ₁ ∪ τ₂
  have hsub : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hcont_xb_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.continuousOn
  have hjet : ContinuousOn
      (fun t ↦ (t, xbar t + u • dx t, deriv xbar t + deriv dx t))
      (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    continuousOn_id.prodMk
      (((hcont_xb_icc.mono hsub).add (continuousOn_const.smul (hcont_dx_icc.mono hsub))).prodMk
        ((hcont_xb.mono fun t (ht' : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)) ↦
            ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ h)⟩).add
          (hcont_dx'.mono fun t (ht' : t ∈ Ioo t₀ t₁ \ (τ : Set ℝ)) ↦
            ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_right _ h)⟩)))
  have hcont_in : ContinuousOn
      (fun t ↦ ⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ)
      (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    ((hL.2.1.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩).clm_apply
      (hcont_dx_icc.mono hsub)).inner (hcont_dx_icc.mono hsub)
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ)
      (volume.restrict (Ioc t₀ t₁)) := by
    rw [restrict_Ioc_eq_restrict_Ioo_sdiff τ]
    exact hcont_in.aestronglyMeasurable (isOpen_Ioo.sdiff τ.finite_toSet.isClosed).measurableSet
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  exact MeasureTheory.Integrable.mono' ((hhx_op u).1.norm.mul_const (Ndx * Ndx)) hmeas (by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t htIoc ↦ ?_
    have hdx_le : ‖dx t‖ ≤ Ndx := hNdx _ (mem_image_of_mem dx (Ioc_subset_Icc_self htIoc))
    have hop := (hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t)).le_opNorm (dx t)
    calc
      ‖⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ‖ ≤
          ‖hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t)‖ * ‖dx t‖ :=
        norm_inner_le_norm _ _
      _ ≤ (‖hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t)‖ * Ndx) * Ndx :=
        mul_le_mul (hop.trans (mul_le_mul_of_nonneg_left hdx_le (norm_nonneg _)))
          hdx_le (norm_nonneg _) (mul_nonneg (norm_nonneg _) hNdxpos.le)
      _ = ‖hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t)‖ * (Ndx * Ndx) :=
        mul_assoc _ _ _)

/-- Helper: first derivative of the state-shifted action integral
`u ↦ ∫ t in t₀..t₁, L t (xbar t + u • dx t) (deriv xbar t + deriv dx t)` on `[0, 1]`. -/
private theorem hasDerivAt_integral_stateShift {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {xbar dx : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar) (hdx : IsPiecewiseSmooth t₀ t₁ dx)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun s ↦ ∫ t in t₀..t₁, L t (xbar t + s • dx t) (deriv xbar t + deriv dx t))
      (∫ t in t₀..t₁, ⟪gradX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ) u := by
  obtain ⟨hF_int, _⟩ := intervalIntegrable_and_bound_along_stateShift ht hL.1 hxbar hdx
  obtain ⟨_, Cgx, hCgx0, hCgx⟩ := intervalIntegrable_and_bound_along_stateShift ht hL.2.1 hxbar hdx
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.continuousOn
  obtain ⟨Ndx, _, hNdx⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_dx_icc).isBounded.exists_pos_norm_le
  have hball_sub : ∀ s ∈ Metric.ball u (1 / 2 : ℝ), s ∈ Icc (-1 : ℝ) 2 := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hs.2]⟩
  have hF_meas : ∀ᶠ s in 𝓝 u, AEStronglyMeasurable
      (fun t ↦ L t (xbar t + s • dx t) (deriv xbar t + deriv dx t))
      (volume.restrict (Ι t₀ t₁)) :=
    Filter.Eventually.of_forall fun s ↦ uIoc_of_le ht.le ▸ (hF_int s).1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun t ↦ ⟪gradX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ)
      (volume.restrict (Ι t₀ t₁)) :=
    uIoc_of_le ht.le ▸
      (intervalIntegrable_gradX_stateShift ht hL hxbar hdx u).1.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball u (1 / 2 : ℝ),
      ‖⟪gradX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ‖ ≤ Cgx * Ndx := by
    rw [uIoc_of_le ht.le]
    refine Filter.Eventually.of_forall fun t htIoc s hs ↦ ?_
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hCgx t (Ioc_subset_Icc_self htIoc) s (hball_sub s hs))
        (hNdx _ (mem_image_of_mem dx (Ioc_subset_Icc_self htIoc))) (norm_nonneg _) hCgx0)
  have hderiv_pt : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball u (1 / 2 : ℝ),
      HasDerivAt (fun r ↦ L t (xbar t + r • dx t) (deriv xbar t + deriv dx t))
        ⟪gradX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ s := by
    rw [uIoc_of_le ht.le]
    refine Filter.Eventually.of_forall fun t htIoc s _ ↦ ?_
    have hline : HasDerivAt (fun r : ℝ ↦ xbar t + r • dx t) (dx t) s := by
      simpa using ((hasFDerivAt_id s).smul_const (dx t)).const_add (xbar t) |>.hasDerivAt
    rw [inner_gradX_eq_fderiv]
    exact (hL.2.2.2.1 t (Ioc_subset_Icc_self htIoc) (xbar t + s • dx t)
      (deriv xbar t + deriv dx t)).hasFDerivAt.comp_hasDerivAt s hline
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u (by norm_num)) hF_meas (hF_int u) hF'_meas hbound
    intervalIntegrable_const hderiv_pt).2

/-- Helper: derivative of `u ↦ ∫ t in t₀..t₁, ⟪gradX L t (xbar t + u • dx t) (...), dx t⟫_ℝ`
on `[0, 1]` under `IsIntegrandC2XOn`. -/
private theorem hasDerivAt_integral_gradX_stateShift {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {xbar dx : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar) (hdx : IsPiecewiseSmooth t₀ t₁ dx)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun s ↦ ∫ t in t₀..t₁, ⟪gradX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ)
      (∫ t in t₀..t₁,
        ⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ) u := by
  obtain ⟨_, Chx, hChx0, hChx⟩ := intervalIntegrable_and_bound_along_stateShift ht hL.2.1 hxbar hdx
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.continuousOn
  obtain ⟨Ndx, hNdxpos, hNdx⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_dx_icc).isBounded.exists_pos_norm_le
  have hball_sub : ∀ s ∈ Metric.ball u (1 / 2 : ℝ), s ∈ Icc (-1 : ℝ) 2 := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hs.2]⟩
  have hG_int := intervalIntegrable_gradX_stateShift ht hL.1 hxbar hdx
  have hG_meas : ∀ᶠ s in 𝓝 u, AEStronglyMeasurable
      (fun t ↦ ⟪gradX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ)
      (volume.restrict (Ι t₀ t₁)) :=
    Filter.Eventually.of_forall fun s ↦ uIoc_of_le ht.le ▸ (hG_int s).1.aestronglyMeasurable
  have hG'_meas : AEStronglyMeasurable
      (fun t ↦ ⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ)
      (volume.restrict (Ι t₀ t₁)) :=
    uIoc_of_le ht.le ▸
      (intervalIntegrable_hessX_stateShift ht hL hxbar hdx u).1.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball u (1 / 2 : ℝ),
      ‖⟪hessX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ‖ ≤
        Chx * Ndx * Ndx := by
    rw [uIoc_of_le ht.le]
    refine Filter.Eventually.of_forall fun t htIoc s hs ↦ ?_
    have hdx_le : ‖dx t‖ ≤ Ndx := hNdx _ (mem_image_of_mem dx (Ioc_subset_Icc_self htIoc))
    have hop := (hessX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t)).le_opNorm (dx t)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hop.trans (mul_le_mul (hChx t (Ioc_subset_Icc_self htIoc) s (hball_sub s hs))
        hdx_le (norm_nonneg _) hChx0)) hdx_le (norm_nonneg _) (mul_nonneg hChx0 hNdxpos.le))
  have hderiv_pt : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball u (1 / 2 : ℝ),
      HasDerivAt (fun r ↦ ⟪gradX L t (xbar t + r • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ)
        ⟪hessX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ s := by
    rw [uIoc_of_le ht.le]
    refine Filter.Eventually.of_forall fun t htIoc s _ ↦ ?_
    have hline : HasDerivAt (fun r : ℝ ↦ xbar t + r • dx t) (dx t) s := by
      simpa using ((hasFDerivAt_id s).smul_const (dx t)).const_add (xbar t) |>.hasDerivAt
    have hdiff2 := hL.2.2 t (Ioc_subset_Icc_self htIoc) (xbar t + s • dx t)
      (deriv xbar t + deriv dx t)
    have hG_d : HasDerivAt (fun r ↦ gradX L t (xbar t + r • dx t) (deriv xbar t + deriv dx t))
        (hessX L t (xbar t + s • dx t) (deriv xbar t + deriv dx t) (dx t)) s := by
      rw [hessX_eq_of_hasFDerivAt hdiff2.hasFDerivAt]
      exact hdiff2.hasFDerivAt.comp_hasDerivAt s hline
    exact (hG_d.inner ℝ (hasDerivAt_const s (dx t))).congr_deriv (by simp)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u (by norm_num)) hG_meas (hG_int u) hG'_meas hbound
    intervalIntegrable_const hderiv_pt).2

/-- First-order Taylor functional increment formula with Lagrange remainder: for any `C¹`
integrand `L`, any operator family `Q` satisfying `HasBoundaryLimitCondition`, and any admissible
curves `x, xbar ∈ D` (`dx = x - xbar`), there exists a scalar `θ ∈ (0, 1)` such that
`action L t₀ t₁ x - action L t₀ t₁ xbar = ∫ t in t₀..t₁,
  [L(t, xbar(t), deriv xbar(t) + deriv dx(t)) - L(t, xbar(t), deriv xbar(t))
    + ⟪gradX L t (xbar(t) + θ • dx(t)) (deriv xbar(t) + deriv dx(t)) + Q(t) (deriv dx(t)), dx(t)⟫_ℝ
    + (1/2) * ⟪dx(t), deriv Q(t) dx(t)⟫_ℝ]`. -/
theorem action_sub_eq_firstOrder_increment {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    let dx : ℝ → E := fun t ↦ x t - xbar t
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable
        (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
          ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
          (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) volume t₀ t₁ ∧
      action L t₀ t₁ x - action L t₀ t₁ xbar =
        ∫ t in t₀..t₁,
          (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
            ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t),
              dx t⟫_ℝ +
            (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) := by
  intro dx
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar
  obtain ⟨hint_q, _⟩ := integral_quadratic_boundary_limit_eq_zero ht hQ hdx_adm
  obtain ⟨hF_int, _⟩ := intervalIntegrable_and_bound_along_stateShift ht hL.1 hxbar.1 hdx_adm.1
  have hint_L0 : IntervalIntegrable
      (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t)) volume t₀ t₁ := by simpa using hF_int 0
  have hint_Lxbar : IntervalIntegrable (fun t ↦ L t (xbar t) (deriv xbar t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hL.1 hxbar.1
  let g : ℝ → ℝ := fun u ↦ ∫ t in t₀..t₁, L t (xbar t + u • dx t) (deriv xbar t + deriv dx t)
  let g' : ℝ → ℝ := fun u ↦
    ∫ t in t₀..t₁, ⟪gradX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ
  have hg_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u :=
    fun u hu ↦ hasDerivAt_integral_stateShift ht hL hxbar.1 hdx_adm.1 hu
  obtain ⟨θ, hθmem, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hg_deriv u (Ioo_subset_Icc_self hu))
  rw [sub_zero, div_one] at hslope
  have hmvt : (∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t)) =
      (∫ t in t₀..t₁, L t (xbar t) (deriv xbar t + deriv dx t)) + g' θ := by
    have hg1 : g 1 = ∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t) := by simp [g]
    have hg0 : g 0 = ∫ t in t₀..t₁, L t (xbar t) (deriv xbar t + deriv dx t) := by simp [g]
    linarith [hslope, hg1, hg0]
  have hint_gxθ := intervalIntegrable_gradX_stateShift ht hL hxbar.1 hdx_adm.1 θ
  have hsym_ae : ∀ᵐ t ∂(volume.restrict (Ι t₀ t₁)),
      ⟪Q t (deriv dx t), dx t⟫_ℝ = ⟪deriv dx t, Q t (dx t)⟫_ℝ := by
    rw [uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(countable_singleton t₁).ae_notMem volume] with t htne htIoc
    exact hQ.1 t ⟨htIoc.1.le, lt_of_le_of_ne htIoc.2 htne⟩ _ _
  have hint_target : IntervalIntegrable
      (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
        ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) volume t₀ t₁ := by
    refine (((hint_L0.sub hint_Lxbar).add hint_gxθ).add hint_q).congr_ae ?_
    filter_upwards [hsym_ae] with t hsym
    rw [inner_add_left, hsym]
    ring
  refine ⟨θ, hθmem, hint_target, ?_⟩
  have hshift := action_sub_eq_quadratic_shift ht hL hQ hx hxbar
  dsimp only at hshift
  have hint_L1 : IntervalIntegrable
      (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t)) volume t₀ t₁ := by
    simpa using hF_int 1
  have hsplit1 :
      (∫ t in t₀..t₁,
        (L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
          ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
          L t (xbar t) (deriv xbar t))) =
      (∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t)) +
        (∫ t in t₀..t₁,
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
        ∫ t in t₀..t₁, L t (xbar t) (deriv xbar t) := by
    have heq :
        (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
          ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
          L t (xbar t) (deriv xbar t)) =
        fun t ↦ (L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
          L t (xbar t) (deriv xbar t) := funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_sub (hint_L1.add hint_q) hint_Lxbar,
      intervalIntegral.integral_add hint_L1 hint_q]
  rw [hshift, hsplit1, hmvt]
  have hmerge :
      ((∫ t in t₀..t₁, L t (xbar t) (deriv xbar t + deriv dx t)) + g' θ) +
        (∫ t in t₀..t₁,
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
        (∫ t in t₀..t₁, L t (xbar t) (deriv xbar t)) =
      ∫ t in t₀..t₁,
        ((L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t)) +
          ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ +
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) := by
    dsimp only [g']
    rw [intervalIntegral.integral_add ((hint_L0.sub hint_Lxbar).add hint_gxθ) hint_q,
      intervalIntegral.integral_add (hint_L0.sub hint_Lxbar) hint_gxθ,
      intervalIntegral.integral_sub hint_L0 hint_Lxbar]
    ring
  rw [hmerge]
  refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hsym_ae] with t hsym
  rw [inner_add_left, hsym]
  ring

/-- First-order Weierstrass functional increment formula along an extremal `xbar`: under
`HasBoundaryLimitCondition` on `Q` and `IsExtremal` on `xbar`, for every admissible `x ∈ D`
(`dx = x - xbar`) there exists a scalar `θ ∈ (0, 1)` such that
`action L t₀ t₁ x - action L t₀ t₁ xbar =
  ∫ t in t₀..t₁, firstOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t)`. -/
theorem action_sub_eq_firstOrderSufficientExpr {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar) :
    let dx : ℝ → E := fun t ↦ x t - xbar t
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable
        (fun t ↦ firstOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t)) volume t₀ t₁ ∧
      action L t₀ t₁ x - action L t₀ t₁ xbar =
        ∫ t in t₀..t₁, firstOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
  intro dx
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar.1
  obtain ⟨θ, hθmem, hint_inc, heq_inc⟩ :=
    action_sub_eq_firstOrder_increment ht hL hQ hx hxbar.1
  change IntervalIntegrable
    (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
      ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
      (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) volume t₀ t₁ at hint_inc
  change action L t₀ t₁ x - action L t₀ t₁ xbar =
    ∫ t in t₀..t₁, (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
      ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
      (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) at heq_inc
  have hint_fv := intervalIntegrable_firstVariation ht hL hxbar.1.1 hdx_adm.1
  have hfv0 : firstVariation L t₀ t₁ xbar dx = 0 := hxbar.2 dx hdx_adm
  have hsym_ae : ∀ᵐ t ∂(volume.restrict (Ι t₀ t₁)),
      ⟪Q t (deriv dx t), dx t⟫_ℝ = ⟪Q t (dx t), deriv dx t⟫_ℝ := by
    rw [uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(countable_singleton t₁).ae_notMem volume] with t htne htIoc
    exact (hQ.1 t ⟨htIoc.1.le, lt_of_le_of_ne htIoc.2 htne⟩ _ _).trans (real_inner_comm _ _)
  have hae_diff : ∀ᵐ t ∂(volume.restrict (Ι t₀ t₁)),
      (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
        ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) -
        (⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
          ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ) =
      firstOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
    filter_upwards [hsym_ae] with t hsym
    rw [firstOrderSufficientExpr_def, weierstrassAlong_def, inner_add_left,
      inner_sub_left (gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t))
        (gradX L t (xbar t) (deriv xbar t)) (dx t), hsym]
    ring
  refine ⟨θ, hθmem, (hint_inc.sub hint_fv).congr_ae hae_diff, ?_⟩
  calc
    action L t₀ t₁ x - action L t₀ t₁ xbar =
        (∫ t in t₀..t₁,
          (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
            ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t),
              dx t⟫_ℝ +
            (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
        firstVariation L t₀ t₁ xbar dx := by rw [heq_inc, hfv0, sub_zero]
    _ = ∫ t in t₀..t₁,
          ((L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
            ⟪gradX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) + Q t (deriv dx t),
              dx t⟫_ℝ +
            (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ) -
          (⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
            ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ)) := by
      rw [firstVariation_def, ← intervalIntegral.integral_sub hint_inc hint_fv]
    _ = ∫ t in t₀..t₁, firstOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rwa [← ae_restrict_iff' measurableSet_uIoc]

/-- Second-order Taylor functional increment formula with Lagrange remainder: under
`IsIntegrandC2XOn` on `L` and `HasBoundaryLimitCondition` on `Q`, for any admissible curves
`x, xbar ∈ D` (`dx = x - xbar`) there exists a scalar `θ ∈ (0, 1)` such that
`action L t₀ t₁ x - action L t₀ t₁ xbar = ∫ t in t₀..t₁,
  [L(t, xbar(t), deriv xbar(t) + deriv dx(t)) - L(t, xbar(t), deriv xbar(t))
    + ⟪gradX L t (xbar(t)) (deriv xbar(t) + deriv dx(t)) + Q(t) (deriv dx(t)), dx(t)⟫_ℝ
    + (1/2) * ⟪dx(t), (deriv Q(t) + hessX L t (xbar(t) + θ • dx(t))
        (deriv xbar(t) + deriv dx(t))) dx(t)⟫_ℝ]`. -/
theorem action_sub_eq_secondOrder_increment {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    let dx : ℝ → E := fun t ↦ x t - xbar t
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable
        (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
          ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
          (1 / 2 : ℝ) * ⟪dx t,
            (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t)) (dx t)⟫_ℝ)
        volume t₀ t₁ ∧
      action L t₀ t₁ x - action L t₀ t₁ xbar =
        ∫ t in t₀..t₁,
          (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
            ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
            (1 / 2 : ℝ) * ⟪dx t,
              (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t))
                (dx t)⟫_ℝ) := by
  intro dx
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar
  obtain ⟨hint_q, _⟩ := integral_quadratic_boundary_limit_eq_zero ht hQ hdx_adm
  obtain ⟨hF_int, _⟩ := intervalIntegrable_and_bound_along_stateShift ht hL.1.1 hxbar.1 hdx_adm.1
  have hint_L0 : IntervalIntegrable
      (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t)) volume t₀ t₁ := by
    simpa using hF_int 0
  have hint_Lxbar : IntervalIntegrable (fun t ↦ L t (xbar t) (deriv xbar t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hL.1.1 hxbar.1
  let h : ℝ → ℝ := fun u ↦ ∫ t in t₀..t₁, L t (xbar t + u • dx t) (deriv xbar t + deriv dx t)
  let h' : ℝ → ℝ := fun u ↦
    ∫ t in t₀..t₁, ⟪gradX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t), dx t⟫_ℝ
  let h'' : ℝ → ℝ := fun u ↦
    ∫ t in t₀..t₁, ⟪hessX L t (xbar t + u • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ
  have hh1 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' u) u :=
    fun u hu ↦ hasDerivAt_integral_stateShift ht hL.1 hxbar.1 hdx_adm.1 hu
  have hh2 : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt h' (h'' u) u :=
    fun u hu ↦ hasDerivAt_integral_gradX_stateShift ht hL hxbar.1 hdx_adm.1 hu
  let g₁ : ℝ → ℝ := fun u ↦ h 1 - h u - (1 - u) * h' u
  let g₂ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (1 - u) ^ 2
  have hg₁ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g₁ (-(1 - u) * h'' u) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hprod : HasDerivAt (fun s : ℝ ↦ (1 - s) * h' s)
        ((-1 : ℝ) * h' u + (1 - u) * h'' u) u :=
      hlin.mul (hh2 u hu)
    have hsub1 : HasDerivAt (fun s : ℝ ↦ h 1 - h s) (-h' u) u := by
      simpa using (hh1 u hu).const_sub (h 1)
    exact (hsub1.sub hprod).congr_deriv (by ring)
  have hg₂ : ∀ u : ℝ, HasDerivAt g₂ (-(1 - u)) u := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    exact ((hlin.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  obtain ⟨θ, hθmem, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g₁
    (fun u ↦ -(1 - u) * h'' u) zero_lt_one
    (fun u hu ↦ (hg₁ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hg₁ u (Ioo_subset_Icc_self hu))
    g₂ (fun u ↦ -(1 - u))
    (fun u _ ↦ (hg₂ u).continuousAt.continuousWithinAt)
    (fun u _ ↦ hg₂ u)
  have h1mθ : (0 : ℝ) < 1 - θ := sub_pos.2 hθmem.2
  have htaylor : h 1 = h 0 + h' 0 + (1 / 2 : ℝ) * h'' θ := by
    have hraw : (g₂ 1 - g₂ 0) * (-(1 - θ) * h'' θ) = (g₁ 1 - g₁ 0) * (-(1 - θ)) := hratio
    have hg10 : g₁ 1 - g₁ 0 = -(h 1 - h 0 - h' 0) := by simp [g₁]
    have hg20 : g₂ 1 - g₂ 0 = -(1 / 2 : ℝ) := by simp [g₂]
    rw [hg10, hg20] at hraw
    have h1mθ_ne : 1 - θ ≠ 0 := h1mθ.ne'
    have h2 : (1 / 2 : ℝ) * h'' θ = h 1 - h 0 - h' 0 := by
      calc
        (1 / 2 : ℝ) * h'' θ =
            (-(1 / 2 : ℝ) * (-(1 - θ) * h'' θ)) / (1 - θ) := by field_simp
        _ = (-(h 1 - h 0 - h' 0) * (-(1 - θ))) / (1 - θ) := by rw [hraw]
        _ = h 1 - h 0 - h' 0 := by field_simp
    linarith
  have hmvt : (∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t)) =
      (∫ t in t₀..t₁, L t (xbar t) (deriv xbar t + deriv dx t)) +
        (∫ t in t₀..t₁, ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t), dx t⟫_ℝ) +
        (1 / 2 : ℝ) * h'' θ := by
    have hh1_val : h 1 = ∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t) := by
      simp [h]
    have hh0_val : h 0 = ∫ t in t₀..t₁, L t (xbar t) (deriv xbar t + deriv dx t) := by
      simp [h]
    have hhp_val : h' 0 =
        ∫ t in t₀..t₁, ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t), dx t⟫_ℝ := by
      simp [h']
    linarith [htaylor, hh1_val, hh0_val, hhp_val]
  have hint_gx0 : IntervalIntegrable
      (fun t ↦ ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t), dx t⟫_ℝ) volume t₀ t₁ := by
    simpa using intervalIntegrable_gradX_stateShift ht hL.1 hxbar.1 hdx_adm.1 0
  have hint_hxθ : IntervalIntegrable
      (fun t ↦ ⟪hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ)
      volume t₀ t₁ :=
    intervalIntegrable_hessX_stateShift ht hL hxbar.1 hdx_adm.1 θ
  have hsym_ae : ∀ᵐ t ∂(volume.restrict (Ι t₀ t₁)),
      ⟪Q t (deriv dx t), dx t⟫_ℝ = ⟪deriv dx t, Q t (dx t)⟫_ℝ := by
    rw [uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(countable_singleton t₁).ae_notMem volume] with t htne htIoc
    exact hQ.1 t ⟨htIoc.1.le, lt_of_le_of_ne htIoc.2 htne⟩ _ _
  have hint_target : IntervalIntegrable
      (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
        ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dx t,
          (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t)) (dx t)⟫_ℝ)
      volume t₀ t₁ := by
    refine ((((hint_L0.sub hint_Lxbar).add hint_gx0).add
      (hint_hxθ.const_mul (1 / 2 : ℝ))).add hint_q).congr_ae ?_
    filter_upwards [hsym_ae] with t hsym
    rw [inner_add_left, add_apply, inner_add_right, hsym,
      real_inner_comm (hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) (dx t)) (dx t)]
    ring
  refine ⟨θ, hθmem, hint_target, ?_⟩
  have hshift := action_sub_eq_quadratic_shift ht hL.1 hQ hx hxbar
  dsimp only at hshift
  have hint_L1 : IntervalIntegrable
      (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t)) volume t₀ t₁ := by
    simpa using hF_int 1
  have hsplit1 :
      (∫ t in t₀..t₁,
        (L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
          ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
          L t (xbar t) (deriv xbar t))) =
      (∫ t in t₀..t₁, L t (xbar t + dx t) (deriv xbar t + deriv dx t)) +
        (∫ t in t₀..t₁,
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
        ∫ t in t₀..t₁, L t (xbar t) (deriv xbar t) := by
    have heq :
        (fun t ↦ L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
          ⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ -
          L t (xbar t) (deriv xbar t)) =
        fun t ↦ (L t (xbar t + dx t) (deriv xbar t + deriv dx t) +
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
          L t (xbar t) (deriv xbar t) := funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_sub (hint_L1.add hint_q) hint_Lxbar,
      intervalIntegral.integral_add hint_L1 hint_q]
  rw [hshift, hsplit1, hmvt]
  have hmerge :
      ((∫ t in t₀..t₁, L t (xbar t) (deriv xbar t + deriv dx t)) +
        (∫ t in t₀..t₁, ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t), dx t⟫_ℝ) +
        (1 / 2 : ℝ) * h'' θ) +
        (∫ t in t₀..t₁,
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) -
        (∫ t in t₀..t₁, L t (xbar t) (deriv xbar t)) =
      ∫ t in t₀..t₁,
        ((L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t)) +
          ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t), dx t⟫_ℝ +
          (1 / 2 : ℝ) * ⟪hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) (dx t), dx t⟫_ℝ +
          (⟪deriv dx t, Q t (dx t)⟫_ℝ + (1 / 2 : ℝ) * ⟪dx t, deriv Q t (dx t)⟫_ℝ)) := by
    dsimp only [h'']
    rw [intervalIntegral.integral_add
        (((hint_L0.sub hint_Lxbar).add hint_gx0).add (hint_hxθ.const_mul (1 / 2 : ℝ))) hint_q,
      intervalIntegral.integral_add
        ((hint_L0.sub hint_Lxbar).add hint_gx0) (hint_hxθ.const_mul (1 / 2 : ℝ)),
      intervalIntegral.integral_add (hint_L0.sub hint_Lxbar) hint_gx0,
      intervalIntegral.integral_sub hint_L0 hint_Lxbar,
      intervalIntegral.integral_const_mul]
    ring
  rw [hmerge]
  refine intervalIntegral.integral_congr_ae ?_
  rw [← ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hsym_ae] with t hsym
  rw [inner_add_left, add_apply, inner_add_right, hsym,
    real_inner_comm (hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t) (dx t)) (dx t)]
  ring

/-- Second-order Weierstrass functional increment formula along an extremal `xbar`: under
`IsIntegrandC2XOn` on `L`, `HasBoundaryLimitCondition` on `Q`, and `IsExtremal` on `xbar`, for
every admissible `x ∈ D` (`dx = x - xbar`) there exists a scalar `θ ∈ (0, 1)` such that
`action L t₀ t₁ x - action L t₀ t₁ xbar =
  ∫ t in t₀..t₁, secondOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t)`. -/
theorem action_sub_eq_secondOrderSufficientExpr {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC2XOn L t₀ t₁)
    {Q : ℝ → E →L[ℝ] E} (hQ : HasBoundaryLimitCondition t₀ t₁ Q)
    {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar) :
    let dx : ℝ → E := fun t ↦ x t - xbar t
    ∃ θ ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable
        (fun t ↦ secondOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t)) volume t₀ t₁ ∧
      action L t₀ t₁ x - action L t₀ t₁ xbar =
        ∫ t in t₀..t₁, secondOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
  intro dx
  have hdx_adm : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar.1
  obtain ⟨θ, hθmem, hint_inc, heq_inc⟩ :=
    action_sub_eq_secondOrder_increment ht hL hQ hx hxbar.1
  change IntervalIntegrable
    (fun t ↦ L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
      ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
      (1 / 2 : ℝ) * ⟪dx t,
        (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t)) (dx t)⟫_ℝ)
    volume t₀ t₁ at hint_inc
  change action L t₀ t₁ x - action L t₀ t₁ xbar =
    ∫ t in t₀..t₁, (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
      ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
      (1 / 2 : ℝ) * ⟪dx t,
        (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t)) (dx t)⟫_ℝ)
    at heq_inc
  have hint_fv := intervalIntegrable_firstVariation ht hL.1 hxbar.1.1 hdx_adm.1
  have hfv0 : firstVariation L t₀ t₁ xbar dx = 0 := hxbar.2 dx hdx_adm
  have hsym_ae : ∀ᵐ t ∂(volume.restrict (Ι t₀ t₁)),
      ⟪Q t (deriv dx t), dx t⟫_ℝ = ⟪Q t (dx t), deriv dx t⟫_ℝ := by
    rw [uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(countable_singleton t₁).ae_notMem volume] with t htne htIoc
    exact (hQ.1 t ⟨htIoc.1.le, lt_of_le_of_ne htIoc.2 htne⟩ _ _).trans (real_inner_comm _ _)
  have hae_diff : ∀ᵐ t ∂(volume.restrict (Ι t₀ t₁)),
      (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
        ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dx t,
          (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t)) (dx t)⟫_ℝ) -
        (⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
          ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ) =
      secondOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
    filter_upwards [hsym_ae] with t hsym
    rw [secondOrderSufficientExpr_def, weierstrassAlong_def, inner_add_left,
      inner_sub_left (gradX L t (xbar t) (deriv xbar t + deriv dx t))
        (gradX L t (xbar t) (deriv xbar t)) (dx t), hsym]
    ring
  refine ⟨θ, hθmem, (hint_inc.sub hint_fv).congr_ae hae_diff, ?_⟩
  calc
    action L t₀ t₁ x - action L t₀ t₁ xbar =
        (∫ t in t₀..t₁,
          (L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
            ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
            (1 / 2 : ℝ) * ⟪dx t,
              (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t)) (dx t)⟫_ℝ)) -
        firstVariation L t₀ t₁ xbar dx := by
      rw [heq_inc, hfv0, sub_zero]
    _ = ∫ t in t₀..t₁,
          ((L t (xbar t) (deriv xbar t + deriv dx t) - L t (xbar t) (deriv xbar t) +
            ⟪gradX L t (xbar t) (deriv xbar t + deriv dx t) + Q t (deriv dx t), dx t⟫_ℝ +
            (1 / 2 : ℝ) * ⟪dx t,
              (deriv Q t + hessX L t (xbar t + θ • dx t) (deriv xbar t + deriv dx t)) (dx t)⟫_ℝ) -
          (⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
            ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ)) := by
      rw [firstVariation_def, ← intervalIntegral.integral_sub hint_inc hint_fv]
    _ = ∫ t in t₀..t₁, secondOrderSufficientExpr L Q xbar t θ (deriv dx t) (dx t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rwa [← ae_restrict_iff' measurableSet_uIoc]

end BoundaryLimitAndIncrements

end Papers.arxiv_2512_21918

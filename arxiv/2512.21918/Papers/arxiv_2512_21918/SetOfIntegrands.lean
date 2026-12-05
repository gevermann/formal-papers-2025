module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misir J. Mardanov, Telman K. Melikov, Samin
   T. Malik, "On sufficient conditions in the classical problem of the calculus of variations",
   arXiv:2512.21918, https://arxiv.org/abs/2512.21918. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_21918.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Set of Integrands

This module formalizes Section 2 of Mardanov, Melikov, and Malik, *"On sufficient conditions in
the classical problem of the calculus of variations"*, `arXiv:2512.21918v1`:

- **Set of integrands (`setOfIntegrands`)**: the set `Z(L)` of `C¹` integrands `L*` that agree with
  `L` on the action functional `S(L*)(x) = S(L)(x)` across all admissible trajectories `x ∈ D`.
- **Null-Lagrangian total derivatives**: piecewise smooth null-Lagrangian integral vanishing
  (`integral_totalDeriv_piecewiseSmooth_eq_zero`), total-derivative members
  `L*(t, x, y) = L(t, x, y) + d/dt ⟪q(t), x - xbar(t)⟫` (`totalDerivShift_mem_setOfIntegrands`),
  and nontriviality `Z(L) \ {L} ≠ ∅` (`setOfIntegrands_diff_singleton_nonempty`).
- **Extremal and minimum invariance**: coincidence of admissible extremals across `Z(L)`
  (`isExtremal_iff_of_mem_setOfIntegrands`), the action-dominance equivalence `(2.2)`
  (`isAbsMin_iff_forall_mem_setOfIntegrands`), and the pointwise almost-everywhere dominance
  sufficiency criterion `(2.4)` (`isAbsMin_of_ae_ge_in_setOfIntegrands`).

## Main declarations

* `Papers.arxiv_2512_21918.setOfIntegrands`: the set `Z(L)` of action-equivalent integrands.
* `Papers.arxiv_2512_21918.totalDerivShift`: shifted integrand `L + d/dt ⟪q(t), x - xbar(t)⟫`.
* `Papers.arxiv_2512_21918.integral_totalDeriv_piecewiseSmooth_eq_zero`: `KC¹` null-Lagrangian
  integral vanishing on `[t₀, t₁]`.
* `Papers.arxiv_2512_21918.totalDerivShift_mem_setOfIntegrands`: membership of total-derivative
  shifts in `Z(L)`.
* `Papers.arxiv_2512_21918.setOfIntegrands_diff_singleton_nonempty`: `Z(L) \ {L} ≠ ∅`.
* `Papers.arxiv_2512_21918.isExtremal_iff_of_mem_setOfIntegrands`: coincidence of extremals
  across `Z(L)`.
* `Papers.arxiv_2512_21918.isAbsMin_iff_forall_mem_setOfIntegrands`: criterion `(2.2)`.
* `Papers.arxiv_2512_21918.isAbsMin_of_ae_ge_in_setOfIntegrands`: criterion `(2.4)`.

## Source correspondence

Formalizes Section 2 (Definition 2.1, equations `(2.1)`--`(2.4)`, lines 317--369) of
`elsarticle-template_09.tex` (`arXiv:2512.21918v1`).
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval

namespace Papers.arxiv_2512_21918

section SetOfIntegrands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The set `Z(L)` of `C¹` integrands `L*` on `[t₀, t₁] × E × E` whose action functional agrees
with `S(L)` on every admissible curve `x ∈ D`. -/
def setOfIntegrands (L : ℝ → E → E → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : E) :
    Set (ℝ → E → E → ℝ) :=
  {Lstar | IsIntegrandC1On Lstar t₀ t₁ ∧
    ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x → action Lstar t₀ t₁ x = action L t₀ t₁ x}

/-- Unfolding lemma for `setOfIntegrands`. -/
theorem mem_setOfIntegrands_iff {L Lstar : ℝ → E → E → ℝ} {t₀ t₁ : ℝ} {x₀ x₁ : E} :
    Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁ ↔
      IsIntegrandC1On Lstar t₀ t₁ ∧
        ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x → action Lstar t₀ t₁ x = action L t₀ t₁ x :=
  Iff.rfl

/-- Every `C¹` integrand `L` belongs to its own set of integrands `Z(L)`. -/
theorem self_mem_setOfIntegrands {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ} {x₀ x₁ : E}
    (hL : IsIntegrandC1On L t₀ t₁) :
    L ∈ setOfIntegrands L t₀ t₁ x₀ x₁ :=
  ⟨hL, fun _ _ ↦ rfl⟩

/-- Null-Lagrangian total-derivative shift
`L*(t, x, y) = L(t, x, y) + ⟪deriv q t, x - xbar t⟫_ℝ + ⟪q t, y - deriv xbar t⟫_ℝ`. -/
noncomputable def totalDerivShift (L : ℝ → E → E → ℝ) (q xbar : ℝ → E)
    (t : ℝ) (x y : E) : ℝ :=
  L t x y + ⟪deriv q t, x - xbar t⟫_ℝ + ⟪q t, y - deriv xbar t⟫_ℝ

omit [CompleteSpace E] in
/-- Unfolding lemma for `totalDerivShift`. -/
theorem totalDerivShift_def (L : ℝ → E → E → ℝ) (q xbar : ℝ → E)
    (t : ℝ) (x y : E) :
    totalDerivShift L q xbar t x y =
      L t x y + ⟪deriv q t, x - xbar t⟫_ℝ + ⟪q t, y - deriv xbar t⟫_ℝ :=
  rfl

/-- Whenever `q` and `xbar` are `C¹` on `ℝ` and `L` is `C¹` on `[t₀, t₁] × E × E`, the total-
derivative shift `totalDerivShift L q xbar` belongs to `Z(L)`. -/
theorem totalDerivShift_mem_setOfIntegrands {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ} {x₀ x₁ : E}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {q xbar : ℝ → E} (hq : ContDiff ℝ 1 q) (hxbar_c1 : ContDiff ℝ 1 xbar)
    (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    totalDerivShift L q xbar ∈ setOfIntegrands L t₀ t₁ x₀ x₁ := by
  have hdiff_q : ∀ t, DifferentiableAt ℝ q t :=
    fun t ↦ (hq.differentiable one_ne_zero).differentiableAt
  have hdiff_dq : Continuous (deriv q) :=
    (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiff_dxbar : Continuous (deriv xbar) :=
    (hxbar_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hderiv_shift : ∀ t ∈ Icc t₀ t₁, ∀ x y,
      HasFDerivAt (fun x' ↦ totalDerivShift L q xbar t x' y)
        (fderiv ℝ (fun x' ↦ L t x' y) x + innerSL ℝ (deriv q t)) x ∧
      HasFDerivAt (fun y' ↦ totalDerivShift L q xbar t x y')
        (fderiv ℝ (fun y' ↦ L t x y') y + innerSL ℝ (q t)) y := by
    intro t htIcc x y
    constructor
    · have h1 : HasFDerivAt (fun x' ↦ L t x' y) (fderiv ℝ (fun x' ↦ L t x' y) x) x :=
        (hL.2.2.2.1 t htIcc x y).hasFDerivAt
      have h2 : HasFDerivAt (fun x' ↦ ⟪deriv q t, x' - xbar t⟫_ℝ) (innerSL ℝ (deriv q t)) x := by
        have hid : HasFDerivAt (fun x' : E ↦ x' - xbar t) (ContinuousLinearMap.id ℝ E) x :=
          (hasFDerivAt_id x).sub_const (xbar t)
        exact (innerSL ℝ (deriv q t)).hasFDerivAt.comp x hid
      exact (h1.add h2).add_const _
    · have h1 : HasFDerivAt (fun y' ↦ L t x y') (fderiv ℝ (fun y' ↦ L t x y') y) y :=
        (hL.2.2.2.2.1 t htIcc x y).hasFDerivAt
      have h2 : HasFDerivAt (fun y' ↦ ⟪q t, y' - deriv xbar t⟫_ℝ) (innerSL ℝ (q t)) y := by
        have hid : HasFDerivAt (fun y' : E ↦ y' - deriv xbar t) (ContinuousLinearMap.id ℝ E) y :=
          (hasFDerivAt_id y).sub_const (deriv xbar t)
        exact (innerSL ℝ (q t)).hasFDerivAt.comp y hid
      exact (h1.add_const _).add h2
  have hC1_star : IsIntegrandC1On (totalDerivShift L q xbar) t₀ t₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hcont_q : ContinuousOn (fun p : ℝ × E × E ↦ q p.1) (Icc t₀ t₁ ×ˢ univ) :=
        (hq.continuous.comp continuous_fst).continuousOn
      have hcont_dq : ContinuousOn (fun p : ℝ × E × E ↦ deriv q p.1) (Icc t₀ t₁ ×ˢ univ) :=
        (hdiff_dq.comp continuous_fst).continuousOn
      have hcont_x : ContinuousOn (fun p : ℝ × E × E ↦ p.2.1 - xbar p.1) (Icc t₀ t₁ ×ˢ univ) :=
        (continuous_fst.comp continuous_snd).continuousOn.sub
          (hxbar_c1.continuous.comp continuous_fst).continuousOn
      have hcont_y : ContinuousOn (fun p : ℝ × E × E ↦ p.2.2 - deriv xbar p.1)
          (Icc t₀ t₁ ×ˢ univ) :=
        (continuous_snd.comp continuous_snd).continuousOn.sub
          (hdiff_dxbar.comp continuous_fst).continuousOn
      exact (hL.1.add (hcont_dq.inner hcont_x)).add (hcont_q.inner hcont_y)
    · refine (hL.2.1.add (hdiff_dq.comp continuous_fst).continuousOn).congr ?_
      rintro ⟨t, x, y⟩ ⟨htIcc, -⟩
      apply ext_inner_right ℝ
      intro v
      dsimp only [Pi.add_apply, Function.comp_apply]
      rw [inner_gradX_eq_fderiv, (hderiv_shift t htIcc x y).1.fderiv,
        add_apply, innerSL_apply_apply, ← inner_gradX_eq_fderiv, ← inner_add_left]
    · refine (hL.2.2.1.add (hq.continuous.comp continuous_fst).continuousOn).congr ?_
      rintro ⟨t, x, y⟩ ⟨htIcc, -⟩
      apply ext_inner_right ℝ
      intro v
      dsimp only [Pi.add_apply, Function.comp_apply]
      rw [inner_gradY_eq_fderiv, (hderiv_shift t htIcc x y).2.fderiv,
        add_apply, innerSL_apply_apply, ← inner_gradY_eq_fderiv, ← inner_add_left]
    · intro t htIcc x y
      exact (hderiv_shift t htIcc x y).1.differentiableAt
    · intro t htIcc x y
      exact (hderiv_shift t htIcc x y).2.differentiableAt
    · intro t htIcc p
      have h1 : DifferentiableAt ℝ (fun q' : E × E ↦ L t q'.1 q'.2) p :=
        hL.2.2.2.2.2 t htIcc p
      have h2 : DifferentiableAt ℝ (fun q' : E × E ↦ ⟪deriv q t, q'.1 - xbar t⟫_ℝ) p :=
        ((innerSL ℝ (deriv q t)).hasFDerivAt.comp p
          ((fst ℝ E E).hasFDerivAt.sub_const (xbar t))).differentiableAt
      have h3 : DifferentiableAt ℝ (fun q' : E × E ↦ ⟪q t, q'.2 - deriv xbar t⟫_ℝ) p :=
        ((innerSL ℝ (q t)).hasFDerivAt.comp p
          ((snd ℝ E E).hasFDerivAt.sub_const (deriv xbar t))).differentiableAt
      exact (h1.add h2).add h3
  refine ⟨hC1_star, fun x hx ↦ ?_⟩
  rw [action_def, action_def]
  have hint_L : IntervalIntegrable (fun t ↦ L t (x t) (deriv x t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hL.1 hx.1
  have hint_star : IntervalIntegrable
      (fun t ↦ totalDerivShift L q xbar t (x t) (deriv x t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth ht hC1_star.1 hx.1
  have hint_diff : IntervalIntegrable
      (fun t ↦ ⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) volume t₀ t₁ := by
    have heq : (fun t ↦ ⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) =
        fun t ↦ totalDerivShift L q xbar t (x t) (deriv x t) - L t (x t) (deriv x t) := by
      funext t
      simp only [totalDerivShift]
      ring
    rw [heq]
    exact hint_star.sub hint_L
  have hzero : ∫ t in t₀..t₁,
      (⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) = 0 := by
    let dx : ℝ → E := fun t ↦ x t - xbar t
    obtain ⟨τ, -, -, hdiff_dx, _⟩ := (hx.1.sub hxbar.1).exists_corners ht
    have hdx_deriv : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ),
        HasDerivAt (fun s ↦ ⟪q s, dx s⟫_ℝ)
          (⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) t := by
      intro t htmem
      have hdx_at : DifferentiableAt ℝ dx t := hdiff_dx t htmem
      have hx_at : DifferentiableAt ℝ x t := by
        have heq : x = fun s ↦ dx s + xbar s := by
          funext s
          simp [dx]
        rw [heq]
        exact hdx_at.add (hxbar_c1.differentiable one_ne_zero t)
      have hderiv_sub : deriv dx t = deriv x t - deriv xbar t :=
        deriv_sub hx_at (hxbar_c1.differentiable one_ne_zero t)
      have hprod := (hdiff_q t).hasDerivAt.inner ℝ hdx_at.hasDerivAt
      convert hprod using 1
      dsimp only [dx]
      rw [hderiv_sub, add_comm]
    have hcont_inner : ContinuousOn (fun s ↦ ⟪q s, dx s⟫_ℝ) (Icc t₀ t₁) :=
      hq.continuous.continuousOn.inner ((uIcc_of_le ht.le) ▸ (hx.1.sub hxbar.1).continuousOn)
    have hint_eq : ∫ t in t₀..t₁,
        (⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) =
        ⟪q t₁, dx t₁⟫_ℝ - ⟪q t₀, dx t₀⟫_ℝ := by
      refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
        (Q := fun c d ↦ ∫ t in c..d,
          (⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) =
          ⟪q d, dx d⟫_ℝ - ⟪q c, dx c⟫_ℝ)
        (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) ht.le Subset.rfl
      · rcases eq_or_lt_of_le hcd with rfl | _
        · simp
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd (hcont_inner.mono hsub)
          (fun t ht' ↦ hdx_deriv t ⟨⟨(hsub (left_mem_Icc.2 hcd)).1.trans_lt ht'.1,
            ht'.2.trans_le (hsub (right_mem_Icc.2 hcd)).2⟩,
            fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) ht'⟩)
          (hint_diff.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le ht.le]; exact hsub))
      · have hint1 := hint_diff.mono_set
          (by rw [uIcc_of_le hcm, uIcc_of_le ht.le]; exact (Icc_subset_Icc_right hmd).trans hsub)
        have hint2 := hint_diff.mono_set
          (by rw [uIcc_of_le hmd, uIcc_of_le ht.le]; exact (Icc_subset_Icc_left hcm).trans hsub)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h₁, h₂]
        abel
    rw [hint_eq]
    simp [dx, hx.left_eq, hxbar.left_eq, hx.right_eq, hxbar.right_eq]
  have hadd : (fun t ↦ totalDerivShift L q xbar t (x t) (deriv x t)) =
      fun t ↦ L t (x t) (deriv x t) +
        (⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) := by
    funext t
    simp only [totalDerivShift]
    ring
  rw [hadd, intervalIntegral.integral_add hint_L hint_diff, hzero, add_zero]

omit [CompleteSpace E] in
/-- For any piecewise smooth multiplier `q ∈ KC¹([t₀, t₁], E)` and any two admissible curves
`x, xbar ∈ D`, the null-Lagrangian total-derivative expression
`t ↦ ⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ` is interval-integrable on
`[t₀, t₁]` and its integral from `t₀` to `t₁` vanishes. -/
theorem integral_totalDeriv_piecewiseSmooth_eq_zero {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {q : ℝ → E} (hq : IsPiecewiseSmooth t₀ t₁ q)
    {x₀ x₁ : E} {x xbar : ℝ → E}
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    IntervalIntegrable
      (fun t ↦ ⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) volume t₀ t₁ ∧
    ∫ t in t₀..t₁,
      (⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ) = 0 := by
  let dx : ℝ → E := fun t ↦ x t - xbar t
  have hdx : IsAdmissible t₀ t₁ 0 0 dx := hx.sub_admissible_zero hxbar
  obtain ⟨τq, -, _, hdiff_q, hcont_dq⟩ := hq.exists_corners ht
  obtain ⟨τx, -, _, hdiff_x, hcont_dx1⟩ := hx.1.exists_corners ht
  obtain ⟨τxb, -, _, hdiff_xb, hcont_dxb⟩ := hxbar.1.exists_corners ht
  let τ : Finset ℝ := τq ∪ τx ∪ τxb
  let g : ℝ → ℝ := fun t ↦ ⟪deriv q t, x t - xbar t⟫_ℝ + ⟪q t, deriv x t - deriv xbar t⟫_ℝ
  have hcont_q : ContinuousOn q (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hq.continuousOn
  have hcont_dx : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.1.continuousOn
  have hsub_icc : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hcont_g : ContinuousOn g (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
    have h1 : ContinuousOn (deriv q) (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      hcont_dq.mono fun t ht' ↦
        ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
    have h2 : ContinuousOn (deriv x) (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      hcont_dx1.mono fun t ht' ↦
        ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
    have h3 : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      hcont_dxb.mono fun t ht' ↦ ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_right _ h)⟩
    exact (h1.inner (hcont_dx.mono hsub_icc)).add ((hcont_q.mono hsub_icc).inner (h2.sub h3))
  have hbdd_g : Bornology.IsBounded (g '' Icc t₀ t₁) := by
    obtain ⟨Mq, hMqpos, hMq⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont_q).isBounded.exists_pos_norm_le
    obtain ⟨Mdx, _, hMdx⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont_dx).isBounded.exists_pos_norm_le
    obtain ⟨Mdq, hMdqpos, hMdq⟩ :=
      (uIcc_of_le ht.le ▸ hq.isBounded_image_deriv).exists_pos_norm_le
    obtain ⟨Mdx1, _, hMdx1⟩ :=
      (uIcc_of_le ht.le ▸ hx.1.isBounded_image_deriv).exists_pos_norm_le
    obtain ⟨Mdxb, _, hMdxb⟩ :=
      (uIcc_of_le ht.le ▸ hxbar.1.isBounded_image_deriv).exists_pos_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨Mdq * Mdx + Mq * (Mdx1 + Mdxb), ?_⟩
    rintro _ ⟨t, htIcc, rfl⟩
    have ht1 : ‖⟪deriv q t, x t - xbar t⟫_ℝ‖ ≤ Mdq * Mdx :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hMdq _ (mem_image_of_mem (deriv q) htIcc))
        (hMdx _ (mem_image_of_mem dx htIcc)) (norm_nonneg _) hMdqpos.le)
    have ht2 : ‖⟪q t, deriv x t - deriv xbar t⟫_ℝ‖ ≤ Mq * (Mdx1 + Mdxb) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hMq _ (mem_image_of_mem q htIcc))
        ((norm_sub_le _ _).trans (add_le_add (hMdx1 _ (mem_image_of_mem (deriv x) htIcc))
          (hMdxb _ (mem_image_of_mem (deriv xbar) htIcc)))) (norm_nonneg _) hMqpos.le)
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have hint_g : IntervalIntegrable g volume t₀ t₁ := by
    obtain ⟨C, _, hC⟩ := hbdd_g.exists_pos_norm_le
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioc t₀ t₁)) := by
      have hcongr : volume.restrict (Ioc t₀ t₁) = volume.restrict (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
        refine Measure.restrict_congr_set ?_
        filter_upwards [(τ ∪ {t₀, t₁} : Finset ℝ).finite_toSet.countable.ae_notMem volume]
          with t ht'
        simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union,
          mem_insert_iff, mem_singleton_iff, not_or] at ht'
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_of_le_of_ne h2 ht'.2.2⟩, ht'.1⟩,
          fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2.le⟩⟩
      rw [hcongr]
      exact hcont_g.aestronglyMeasurable (isOpen_Ioo.sdiff τ.finite_toSet.isClosed).measurableSet
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact MeasureTheory.IntegrableOn.of_bound
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top) hmeas C (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht' ↦
          hC _ (mem_image_of_mem g (Ioc_subset_Icc_self ht')))
  have hderiv : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), HasDerivAt (fun s ↦ ⟪q s, dx s⟫_ℝ) (g t) t := by
    intro t htmem
    have hq_d : DifferentiableAt ℝ q t :=
      hdiff_q t ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
    have hx_d : DifferentiableAt ℝ x t :=
      hdiff_x t ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
    have hxb_d : DifferentiableAt ℝ xbar t :=
      hdiff_xb t ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_right _ h)⟩
    have hdx_d : HasDerivAt dx (deriv x t - deriv xbar t) t :=
      hx_d.hasDerivAt.sub hxb_d.hasDerivAt
    exact (hq_d.hasDerivAt.inner ℝ hdx_d).congr_deriv (add_comm _ _)
  have hint_eq : ∫ t in t₀..t₁, g t = ⟪q t₁, dx t₁⟫_ℝ - ⟪q t₀, dx t₀⟫_ℝ := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
      (Q := fun c d ↦ ∫ t in c..d, g t = ⟪q d, dx d⟫_ℝ - ⟪q c, dx c⟫_ℝ)
      (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h₁ h₂ ↦ ?_) ht.le Subset.rfl
    · rcases eq_or_lt_of_le hcd with rfl | _
      · simp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
        ((hcont_q.inner hcont_dx).mono hsub)
        (fun t ht' ↦ hderiv t ⟨⟨(hsub (left_mem_Icc.2 hcd)).1.trans_lt ht'.1,
          ht'.2.trans_le (hsub (right_mem_Icc.2 hcd)).2⟩,
          fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) ht'⟩)
        (hint_g.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le ht.le]; exact hsub))
    · have hint1 := hint_g.mono_set
        (by rw [uIcc_of_le hcm, uIcc_of_le ht.le]; exact (Icc_subset_Icc_right hmd).trans hsub)
      have hint2 := hint_g.mono_set
        (by rw [uIcc_of_le hmd, uIcc_of_le ht.le]; exact (Icc_subset_Icc_left hcm).trans hsub)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h₁, h₂]
      abel
  refine ⟨hint_g, ?_⟩
  rw [hint_eq, hdx.left_eq, hdx.right_eq]
  simp

/-- In any nontrivial Hilbert space `E`, `Z(L) \ {L}` is nonempty whenever `t₀ < t₁` and `L` is
`C¹` on `[t₀, t₁] × E × E`. -/
theorem setOfIntegrands_diff_singleton_nonempty [Nontrivial E] {L : ℝ → E → E → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁) (x₀ x₁ : E) :
    (setOfIntegrands L t₀ t₁ x₀ x₁ \ {L}).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let xbar : ℝ → E := fun t ↦ x₀ + ((t - t₀) / (t₁ - t₀)) • (x₁ - x₀)
  have hxbar_c1 : ContDiff ℝ 1 xbar :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).div_const (t₁ - t₀)).smul contDiff_const)
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 ht.ne'
  have hxbar_adm : IsAdmissible t₀ t₁ x₀ x₁ xbar :=
    ⟨IsPiecewiseSmooth.of_contDiffOn hxbar_c1.contDiffOn,
      by simp [xbar], by simp [xbar, div_self hne]⟩
  let q : ℝ → E := fun _ ↦ v
  let Lstar := totalDerivShift L q xbar
  have hmem : Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁ :=
    totalDerivShift_mem_setOfIntegrands ht hL contDiff_const hxbar_c1 hxbar_adm
  refine ⟨Lstar, hmem, ?_⟩
  intro heq
  rw [mem_singleton_iff] at heq
  have hdq : deriv q t₀ = 0 := deriv_const t₀ v
  have hval := congrArg (fun M : ℝ → E → E → ℝ ↦ M t₀ x₀ (deriv xbar t₀ + v)) heq
  dsimp only [Lstar, totalDerivShift, q] at hval
  rw [hdq, inner_zero_left, add_zero, add_sub_cancel_left] at hval
  have hv0 : ⟪v, v⟫_ℝ = 0 := by linarith
  exact hv (inner_self_eq_zero.1 hv0)

/-- Helper: differentiating the action `s ↦ action M t₀ t₁ (xbar + s • dx)` at `s = 0` yields
`firstVariation M t₀ t₁ xbar dx` for any `C¹` integrand `M` and piecewise smooth `xbar, dx`. -/
private theorem hasDerivAt_action_zero {M : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hM : IsIntegrandC1On M t₀ t₁)
    {xbar dx : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar)
    (hdx : IsPiecewiseSmooth t₀ t₁ dx) :
    HasDerivAt (fun s : ℝ ↦ action M t₀ t₁ (fun t ↦ xbar t + s • dx t))
      (firstVariation M t₀ t₁ xbar dx) (0 : ℝ) := by
  obtain ⟨τ₁, -, hC1_1, hdiff_xbar, hcont_xbar⟩ := hxbar.exists_corners ht
  obtain ⟨τ₂, -, hC1_2, hdiff_dx, hcont_dx⟩ := hdx.exists_corners ht
  let τ : Finset ℝ := τ₁ ∪ τ₂
  have hcont_xbar_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.continuousOn
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.continuousOn
  obtain ⟨Mdx, _, hMdx⟩ :=
    (uIcc_of_le ht.le ▸ hdx.isBounded_image_deriv).exists_pos_norm_le
  obtain ⟨Nx, _, hNx⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont_dx_icc).isBounded.exists_pos_norm_le
  have hparam_bdd : ∀ {G : ℝ → E → E → E},
      ContinuousOn (fun p : ℝ × E × E ↦ G p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ) →
      ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-1 : ℝ) 1,
        ‖G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)‖ ≤ C := by
    intro G hG
    have hpt : ∀ t ∈ Icc t₀ t₁, ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
        ‖G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)‖ ≤ C := fun t htIcc ↦ by
      have hcs : ContinuousOn
          (fun s : ℝ ↦ G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t))
          (Icc (-1 : ℝ) 1) :=
        hG.comp (continuousOn_const.prodMk
          ((continuousOn_const.add (continuousOn_id.smul continuousOn_const)).prodMk
            (continuousOn_const.add (continuousOn_id.smul continuousOn_const))))
          fun _ _ ↦ ⟨htIcc, mem_univ _⟩
      obtain ⟨C, hCp, hC⟩ :=
        (isCompact_Icc.image_of_continuousOn hcs).isBounded.exists_pos_norm_le
      exact ⟨C, hCp.le, fun s hs ↦ hC _ (mem_image_of_mem _ hs)⟩
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
      (Q := fun c d ↦ ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc c d, ∀ s ∈ Icc (-1 : ℝ) 1,
        ‖G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)‖ ≤ C)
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
            (derivWithin xbar (Icc c d) q.2 + q.1 • derivWithin dx (Icc c d) q.2))
          (Icc (-1 : ℝ) 1 ×ˢ Icc c d) :=
        hG.comp (continuousOn_snd.prodMk
          (((hC1a.continuousOn.comp continuousOn_snd
              (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2)).add
            (continuousOn_fst.smul
              (hC1b.continuousOn.comp continuousOn_snd
                (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2)))).prodMk
            ((hdx1.comp continuousOn_snd (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2)).add
              (continuousOn_fst.smul
                (hdx2.comp continuousOn_snd (fun (q : ℝ × ℝ) hq ↦ (mem_prod.1 hq).2))))))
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
  obtain ⟨Cx, hCx0, hCx⟩ := hparam_bdd hM.2.1
  obtain ⟨Cy, hCy0, hCy⟩ := hparam_bdd hM.2.2.1
  let F : ℝ → ℝ → ℝ := fun s t ↦ M t (xbar t + s • dx t) (deriv (fun u ↦ xbar u + s • dx u) t)
  let F' : ℝ → ℝ → ℝ := fun s t ↦
    ⟪gradX M t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), dx t⟫_ℝ +
      ⟪gradY M t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), deriv dx t⟫_ℝ
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (volume.restrict (Ι t₀ t₁)) :=
    Filter.Eventually.of_forall fun s ↦ uIoc_of_le ht.le ▸
      (intervalIntegrable_along_piecewiseSmooth ht hM.1 (hxbar.add (hdx.smul s))).1.1
  have hF_int : IntervalIntegrable (F 0) volume t₀ t₁ := by
    have hF0 : F 0 = fun t ↦ M t (xbar t) (deriv xbar t) := funext fun t ↦ by simp [F]
    exact hF0 ▸ intervalIntegrable_along_piecewiseSmooth ht hM.1 hxbar
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ι t₀ t₁)) := by
    have hsub : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
    have hjet : ContinuousOn (fun t ↦ (t, xbar t, deriv xbar t)) (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      continuousOn_id.prodMk ((hcont_xbar_icc.mono hsub).prodMk
        (hcont_xbar.mono fun t ht' ↦ ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ h)⟩))
    have hcont_F'0 : ContinuousOn (F' 0) (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
      have h1 : ContinuousOn (fun t ↦ gradX M t (xbar t) (deriv xbar t))
          (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
        hM.2.1.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩
      have h2 : ContinuousOn (fun t ↦ gradY M t (xbar t) (deriv xbar t))
          (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
        hM.2.2.1.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩
      have h3 := (h1.inner (𝕜 := ℝ) (hcont_dx_icc.mono hsub)).add
        (h2.inner (𝕜 := ℝ)
          (hcont_dx.mono fun t ht' ↦ ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_right _ h)⟩))
      exact h3.congr fun t _ ↦ by simp [F']
    have hcongr_meas : volume.restrict (Ι t₀ t₁) = volume.restrict (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
      rw [uIoc_of_le ht.le]
      refine Measure.restrict_congr_set ?_
      filter_upwards [(τ ∪ {t₀, t₁} : Finset ℝ).finite_toSet.countable.ae_notMem volume] with t ht'
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, mem_union,
        mem_insert_iff, mem_singleton_iff, not_or] at ht'
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_of_le_of_ne h2 ht'.2.2⟩, ht'.1⟩,
        fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2.le⟩⟩
    rw [hcongr_meas]
    exact hcont_F'0.aestronglyMeasurable (isOpen_Ioo.sdiff τ.finite_toSet.isClosed).measurableSet
  let bound : ℝ → ℝ := fun _ ↦ Cx * Nx + Cy * Mdx + 1
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s t‖ ≤ bound t := by
    rw [uIoc_of_le ht.le]
    refine Filter.Eventually.of_forall fun t htIoc s hsball ↦ ?_
    have htIcc : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self htIoc
    have hsicc : s ∈ Icc (-1 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hsball
      exact ⟨hsball.1.le, hsball.2.le⟩
    have h1 : ‖⟪gradX M t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), dx t⟫_ℝ‖ ≤
        Cx * Nx :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul (hCx t htIcc s hsicc) (hNx _ (mem_image_of_mem dx htIcc))
          (norm_nonneg _) hCx0)
    have h2 : ‖⟪gradY M t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), deriv dx t⟫_ℝ‖ ≤
        Cy * Mdx :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul (hCy t htIcc s hsicc) (hMdx _ (mem_image_of_mem (deriv dx) htIcc))
          (norm_nonneg _) hCy0)
    dsimp only [F', bound]
    exact (norm_add_le _ _).trans (by linarith)
  have hderiv_at : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun u ↦ F u t) (F' s t) s := by
    rw [uIoc_of_le ht.le]
    filter_upwards [(τ ∪ {t₁} : Finset ℝ).finite_toSet.countable.ae_notMem volume]
      with t htnot htIoc s _
    simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff,
      not_or] at htnot
    have htIoo : t ∈ Ioo t₀ t₁ := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htnot.2⟩
    have hxbar_at := hdiff_xbar t ⟨htIoo, fun h ↦ htnot.1 (Finset.mem_union_left _ h)⟩
    have hdx_at := hdiff_dx t ⟨htIoo, fun h ↦ htnot.1 (Finset.mem_union_right _ h)⟩
    have hFu_eq : (fun u ↦ F u t) = fun u ↦
        M t (xbar t + u • dx t) (deriv xbar t + u • deriv dx t) := funext fun u ↦ by
      dsimp [F]
      have h1 : deriv (fun v ↦ xbar v + u • dx v) t =
          deriv xbar t + deriv (fun v ↦ u • dx v) t :=
        deriv_fun_add hxbar_at (hdx_at.const_smul u)
      have h2 : deriv (fun v ↦ u • dx v) t = u • deriv dx t := deriv_const_smul u hdx_at
      rw [h1, h2]
    rw [hFu_eq]
    have hxcurve : HasDerivAt (fun u : ℝ ↦ xbar t + u • dx t) (dx t) s := by
      simpa using ((hasFDerivAt_id s).smul_const (dx t)).const_add (xbar t) |>.hasDerivAt
    have hycurve : HasDerivAt (fun u : ℝ ↦ deriv xbar t + u • deriv dx t) (deriv dx t) s := by
      simpa using
        ((hasFDerivAt_id s).smul_const (deriv dx t)).const_add (deriv xbar t) |>.hasDerivAt
    have htotal := hM.hasFDerivAt_prod (Ioc_subset_Icc_self htIoc)
      (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)
    have hcomp := htotal.comp_hasDerivAt s
      (hxcurve.hasFDerivAt.prodMk hycurve.hasFDerivAt).hasDerivAt
    convert hcomp using 1
    · rfl
    · simp [F', inner_gradX_eq_fderiv, inner_gradY_eq_fderiv]
  obtain ⟨_, hderiv_int⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF_int hF'_meas hbound intervalIntegrable_const hderiv_at
  have hact_eq : (fun s : ℝ ↦ action M t₀ t₁ (fun t ↦ xbar t + s • dx t)) =
      fun s : ℝ ↦ ∫ t in t₀..t₁, F s t := funext fun s ↦ action_def M t₀ t₁ _
  have hfv_eq : ∫ t in t₀..t₁, F' 0 t = firstVariation M t₀ t₁ xbar dx := by
    rw [firstVariation_def]
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ by simp [F'])
  exact hact_eq ▸ hfv_eq ▸ hderiv_int

/-- Replacing `L` by any element `Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁` preserves the set of
admissible extremals (`IsExtremal`). -/
theorem isExtremal_iff_of_mem_setOfIntegrands {L Lstar : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    {x₀ x₁ : E} {xbar : ℝ → E} (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    (hmem : Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁) :
    IsExtremal Lstar t₀ t₁ x₀ x₁ xbar ↔ IsExtremal L t₀ t₁ x₀ x₁ xbar := by
  have hfv_eq : ∀ {xbar' dx : ℝ → E}, IsAdmissible t₀ t₁ x₀ x₁ xbar' →
      IsAdmissible t₀ t₁ 0 0 dx →
      firstVariation Lstar t₀ t₁ xbar' dx = firstVariation L t₀ t₁ xbar' dx := by
    intro xbar' dx hxbar' hdx
    have hd1 := hasDerivAt_action_zero ht hmem.1 hxbar'.1 hdx.1
    have hd2 := hasDerivAt_action_zero ht hL hxbar'.1 hdx.1
    have hfun : (fun s ↦ action Lstar t₀ t₁ (fun t ↦ xbar' t + s • dx t)) =
        fun s ↦ action L t₀ t₁ (fun t ↦ xbar' t + s • dx t) := funext fun s ↦
      hmem.2 _ ⟨hxbar'.1.add (hdx.1.smul s),
        by simp [hxbar'.left_eq, hdx.left_eq], by simp [hxbar'.right_eq, hdx.right_eq]⟩
    exact hd1.unique (hfun ▸ hd2)
  exact ⟨fun ⟨hadm, hext⟩ ↦ ⟨hadm, fun dx hdx ↦ (hfv_eq hadm hdx).symm.trans (hext dx hdx)⟩,
    fun ⟨hadm, hext⟩ ↦ ⟨hadm, fun dx hdx ↦ (hfv_eq hadm hdx).trans (hext dx hdx)⟩⟩

/-- An admissible curve `xbar ∈ D` is an absolute minimum for `S(L)` if and only if
`S(L*)(x) ≥ S(L)(xbar)` for all `x ∈ D` and all `L* ∈ Z(L)`. -/
theorem isAbsMin_iff_forall_mem_setOfIntegrands {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    {x₀ x₁ : E} {xbar : ℝ → E} (hL : IsIntegrandC1On L t₀ t₁)
    (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    IsAbsMin L t₀ t₁ x₀ x₁ xbar ↔
      ∀ Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁,
        ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x →
          action Lstar t₀ t₁ x ≥ action L t₀ t₁ xbar := by
  constructor
  · intro hmin Lstar hmem x hx
    rw [hmem.2 x hx]
    exact hmin.2 x hx
  · intro hall
    exact ⟨hxbar, fun x hx ↦ hall L (self_mem_setOfIntegrands hL) x hx⟩

/-- Pointwise almost-everywhere dominance criterion: if there exists `L* ∈ Z(L)` such that for
every admissible `x ∈ D`, `L*(t, x(t), deriv x(t)) ≥ L(t, xbar(t), deriv xbar(t))` for almost every
`t ∈ (t₀, t₁]`, then `xbar` is an absolute minimum of `S(L)`. -/
theorem isAbsMin_of_ae_ge_in_setOfIntegrands {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    {x₀ x₁ : E} {xbar : ℝ → E} (ht : t₀ ≤ t₁) (hL : IsIntegrandC1On L t₀ t₁)
    (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar)
    (hdom : ∃ Lstar ∈ setOfIntegrands L t₀ t₁ x₀ x₁,
      ∀ x : ℝ → E, IsAdmissible t₀ t₁ x₀ x₁ x →
        ∀ᵐ t ∂(volume.restrict (Ioc t₀ t₁)),
          Lstar t (x t) (deriv x t) ≥ L t (xbar t) (deriv xbar t)) :
    IsAbsMin L t₀ t₁ x₀ x₁ xbar := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact ⟨hxbar, fun x _ ↦ by simp⟩
  obtain ⟨Lstar, hLstar, hpt⟩ := hdom
  refine ⟨hxbar, fun x hx ↦ ?_⟩
  rw [← hLstar.2 x hx, action_def, action_def]
  have hint1 : IntervalIntegrable (fun t ↦ L t (xbar t) (deriv xbar t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth hlt hL.1 hxbar.1
  have hint2 : IntervalIntegrable (fun t ↦ Lstar t (x t) (deriv x t)) volume t₀ t₁ :=
    intervalIntegrable_along_piecewiseSmooth hlt hLstar.1.1 hx.1
  have hle_ioc : ∀ᵐ t ∂(volume.restrict (Ioc t₀ t₁)),
      L t (xbar t) (deriv xbar t) ≤ Lstar t (x t) (deriv x t) := hpt x hx
  have hmeas_eq : volume.restrict (Ioc t₀ t₁) = volume.restrict (Icc t₀ t₁) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  exact intervalIntegral.integral_mono_ae_restrict hlt.le hint1 hint2 (hmeas_eq ▸ hle_ioc)

end SetOfIntegrands

end Papers.arxiv_2512_21918

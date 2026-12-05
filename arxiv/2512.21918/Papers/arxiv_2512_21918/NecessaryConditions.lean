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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical First-Order Necessary Conditions and Corner Conditions

This module formalizes the first-order necessary conditions and corner conditions of Section 1 of
Mardanov, Melikov, and Malik, *"On sufficient conditions in the classical problem of the calculus
of variations"*, `arXiv:2512.21918v1`:

- Equation `(1.3)`: vanishing of the first variation `firstVariation L t₀ t₁ xbar dx = 0` at a weak
  local minimum (`firstVariation_eq_zero_of_isWeakLocalMin`,
  `firstVariation_sub_eq_zero_of_isWeakLocalMin`, `isExtremal_of_isWeakLocalMin`);
- Equation `(1.4)` and extremal characterization `(1.3) ↔ (1.4)`: the Euler--Lagrange equation in
  integral form (`exists_const_integral_euler`, `exists_const_integral_euler_of_isWeakLocalMin`,
  `isExtremal_of_exists_const_integral_euler`, `isExtremal_iff_exists_const_integral_euler`);
- Equation `(1.5)` (first equality): continuity of canonical momentum `gradY` across corners
  `τ₀ ∈ τ` for extremals and weak local minima (`weierstrassErdmann_momentum_of_isExtremal`,
  `weierstrassErdmann_momentum_of_isWeakLocalMin`; the second Hamiltonian equality for strong local
  minima is in `Papers.arxiv_2512_21918.WeierstrassLegendre`).

## Main declarations

* `Papers.arxiv_2512_21918.firstVariation_eq_zero_of_isWeakLocalMin`: equation `(1.3)`.
* `Papers.arxiv_2512_21918.isExtremal_of_isWeakLocalMin`: every weak local minimum is an
  extremal.
* `Papers.arxiv_2512_21918.exists_const_integral_euler`: equation `(1.4)` from `(1.3)`.
* `Papers.arxiv_2512_21918.exists_const_integral_euler_of_isWeakLocalMin`: equation `(1.4)` for
  weak local minima with certified corner set `τ`.
* `Papers.arxiv_2512_21918.isExtremal_of_exists_const_integral_euler`: converse `(1.4) → (1.3)`.
* `Papers.arxiv_2512_21918.isExtremal_iff_exists_const_integral_euler`: equivalence
  `(1.3) ↔ (1.4)`.
* `Papers.arxiv_2512_21918.weierstrassErdmann_momentum_of_isExtremal`: first Weierstrass--Erdmann
  condition `(1.5)` for extremals.
* `Papers.arxiv_2512_21918.weierstrassErdmann_momentum_of_isWeakLocalMin`: first
  Weierstrass--Erdmann condition `(1.5)` for weak local minima.

## Source correspondence

Formalizes Section 1 necessary conditions `(1.3)`, `(1.4)`, `(1.3) ↔ (1.4)` (line 255), and the
first equality of `(1.5)` of `elsarticle-template_09.tex`
(`arXiv:2512.21918v1`).

## Formalization notes

See `README.md#formalization-notes` for the classical distinction between weak and strong local
minima in the second Weierstrass--Erdmann corner condition in `(1.5)`.
-/

@[expose] public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval

namespace Papers.arxiv_2512_21918

section FirstOrderNecessaryConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Helper: scaling property of `supNormOn`. -/
theorem supNormOn_smul {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (s : ℝ) {f : ℝ → E}
    (hf : ContinuousOn f (Icc t₀ t₁)) :
    supNormOn t₀ t₁ (fun t ↦ s • f t) = |s| * supNormOn t₀ t₁ f := by
  have hcont_s : ContinuousOn (fun t ↦ s • f t) (Icc t₀ t₁) := continuousOn_const.smul hf
  apply le_antisymm
  · rw [supNormOn_le_iff ht hcont_s]
    intro t htmem
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_supNormOn hf htmem) (abs_nonneg s)
  · by_cases hs : s = 0
    · subst hs
      simp [supNormOn_nonneg ht _]
    · have hspos : 0 < |s| := abs_pos.2 hs
      have hle : supNormOn t₀ t₁ f ≤ |s|⁻¹ * supNormOn t₀ t₁ (fun t ↦ s • f t) := by
        rw [supNormOn_le_iff ht hf]
        intro t htmem
        have hpt := norm_le_supNormOn hcont_s htmem
        rw [norm_smul, Real.norm_eq_abs] at hpt
        calc
          ‖f t‖ = |s|⁻¹ * (|s| * ‖f t‖) := by field_simp
          _ ≤ |s|⁻¹ * supNormOn t₀ t₁ (fun t ↦ s • f t) :=
            mul_le_mul_of_nonneg_left hpt (inv_nonneg.2 hspos.le)
      calc
        |s| * supNormOn t₀ t₁ f ≤ |s| * (|s|⁻¹ * supNormOn t₀ t₁ (fun t ↦ s • f t)) :=
          mul_le_mul_of_nonneg_left hle hspos.le
        _ = supNormOn t₀ t₁ (fun t ↦ s • f t) := by field_simp

omit [CompleteSpace E] in
/-- Boundedness of `t ↦ G t (x t) (deriv x t)` on `[t₀, t₁]` for continuous `G` and piecewise
smooth `x` in an arbitrary normed space. -/
theorem isBounded_along_piecewiseSmooth {V : Type*} [NormedAddCommGroup V]
    {G : ℝ → E → E → V} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hG : ContinuousOn (fun p : ℝ × E × E ↦ G p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ))
    {x : ℝ → E} (hx : IsPiecewiseSmooth t₀ t₁ x) :
    Bornology.IsBounded ((fun t ↦ G t (x t) (deriv x t)) '' Icc t₀ t₁) := by
  let f : ℝ → V := fun t ↦ G t (x t) (deriv x t)
  change Bornology.IsBounded (f '' Icc t₀ t₁)
  obtain ⟨τ, -, hC1, -⟩ := hx.exists_corners ht
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
    (Q := fun c d ↦ Bornology.IsBounded (f '' Icc c d))
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd _ h₁ h₂ ↦ ?_) ht.le Subset.rfl
  · rcases eq_or_lt_of_le hcd with rfl | hcd'
    · simp [f]
    have hC1cd : ContDiffOn ℝ 1 x (Icc c d) := hC1 c d hsub hdisj
    have hu : UniqueDiffOn ℝ (Icc c d) :=
      uniqueDiffOn_Icc (by simpa [min_eq_left hcd'.le, max_eq_right hcd'.le] using hcd')
    have hjet : ContinuousOn (fun t ↦ (t, x t, derivWithin x (Icc c d) t)) (Icc c d) :=
      continuousOn_id.prodMk (hC1cd.continuousOn.prodMk (hC1cd.continuousOn_derivWithin hu le_rfl))
    have hbdd_cd : Bornology.IsBounded
        ((fun t ↦ G t (x t) (derivWithin x (Icc c d) t)) '' Icc c d) :=
      (isCompact_Icc.image_of_continuousOn
        (hG.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩)).isBounded
    have hbdd_end : Bornology.IsBounded (f '' ({c, d} : Set ℝ)) :=
      ((Set.toFinite ({c, d} : Set ℝ)).image f).isBounded
    refine (hbdd_cd.union hbdd_end).subset ?_
    rintro _ ⟨t, htIcc, rfl⟩
    rcases eq_or_lt_of_le htIcc.1 with rfl | hlt1
    · exact Or.inr (mem_image_of_mem f (by simp))
    · rcases eq_or_lt_of_le htIcc.2 with rfl | hlt2
      · exact Or.inr (mem_image_of_mem f (by simp))
      · have hdw : deriv x t = derivWithin x (Icc c d) t :=
          (derivWithin_of_mem_nhds (Icc_mem_nhds hlt1 hlt2)).symm
        exact Or.inl ⟨t, htIcc, by simp [f, hdw]⟩
  · rw [← Icc_union_Icc_eq_Icc hcm hmd, image_union]
    exact h₁.union h₂

omit [CompleteSpace E] in
/-- Parametric boundedness of `G : ℝ → E → E → V` along
`(xbar t + s • dx t, deriv xbar t + s • deriv dx t)` for `(s, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc t₀ t₁`. -/
private theorem exists_norm_le_param_piecewiseSmooth {V : Type*} [NormedAddCommGroup V]
    {G : ℝ → E → E → V} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hG : ContinuousOn (fun p : ℝ × E × E ↦ G p.1 p.2.1 p.2.2) (Icc t₀ t₁ ×ˢ univ))
    {xbar dx : ℝ → E} (hxbar : IsPiecewiseSmooth t₀ t₁ xbar) (hdx : IsPiecewiseSmooth t₀ t₁ dx) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)‖ ≤ C := by
  obtain ⟨τ₁, -, hC1_1, -⟩ := hxbar.exists_corners ht
  obtain ⟨τ₂, -, hC1_2, -⟩ := hdx.exists_corners ht
  let τ := τ₁ ∪ τ₂
  have hpoint : ∀ t ∈ Icc t₀ t₁, ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)‖ ≤ C := by
    intro t htIcc
    have hcont_s : ContinuousOn
        (fun s : ℝ ↦ G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)) (Icc (-1 : ℝ) 1) :=
      hG.comp (continuousOn_const.prodMk
        ((continuousOn_const.add (continuousOn_id.smul continuousOn_const)).prodMk
          (continuousOn_const.add (continuousOn_id.smul continuousOn_const))))
        fun s _ ↦ ⟨htIcc, mem_univ _⟩
    obtain ⟨C, hCpos, hC⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont_s).isBounded.exists_pos_norm_le
    exact ⟨C, hCpos.le, fun s hs ↦ hC _ (mem_image_of_mem _ hs)⟩
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
    (Q := fun c d ↦ ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc c d, ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖G t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)‖ ≤ C)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd _ h₁ h₂ ↦ ?_) ht.le Subset.rfl
  · obtain ⟨Cc, hCc0, hCc⟩ := hpoint c (hsub (left_mem_Icc.2 hcd))
    obtain ⟨Cd, hCd0, hCd⟩ := hpoint d (hsub (right_mem_Icc.2 hcd))
    rcases eq_or_lt_of_le hcd with rfl | hcd'
    · exact ⟨Cc, hCc0, fun t ht' s hs ↦ by rw [le_antisymm ht'.2 ht'.1]; exact hCc s hs⟩
    have hC1a := hC1_1 c d hsub (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_left))
    have hC1b := hC1_2 c d hsub (hdisj.mono_left (Finset.coe_subset.2 Finset.subset_union_right))
    have hu : UniqueDiffOn ℝ (Icc c d) :=
      uniqueDiffOn_Icc (by simpa [min_eq_left hcd'.le, max_eq_right hcd'.le] using hcd')
    have hdx1 : ContinuousOn (derivWithin xbar (Icc c d)) (Icc c d) :=
      hC1a.continuousOn_derivWithin hu le_rfl
    have hdx2 : ContinuousOn (derivWithin dx (Icc c d)) (Icc c d) :=
      hC1b.continuousOn_derivWithin hu le_rfl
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
      · have hdw1 : deriv xbar t = derivWithin xbar (Icc c d) t :=
          (derivWithin_of_mem_nhds (Icc_mem_nhds hlt1 hlt2)).symm
        have hdw2 : deriv dx t = derivWithin dx (Icc c d) t :=
          (derivWithin_of_mem_nhds (Icc_mem_nhds hlt1 hlt2)).symm
        rw [hdw1, hdw2]
        exact (hCcd _ (mem_image_of_mem _ (mk_mem_prod hs htIcc))).trans (le_max_left _ _)
  · obtain ⟨C₁, hC₁0, hC₁⟩ := h₁
    obtain ⟨C₂, hC₂0, hC₂⟩ := h₂
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun t htIcc s hs ↦ ?_⟩
    rcases le_or_gt t m with htm | hmt
    · exact (hC₁ t ⟨htIcc.1, htm⟩ s hs).trans (le_max_left _ _)
    · exact (hC₂ t ⟨hmt.le, htIcc.2⟩ s hs).trans (le_max_right _ _)

/-- Helper: restriction of `volume` to `Ioc a b` equals restriction to `Ioo a b \ τ`. -/
private theorem restrict_Ioc_eq_Ioo_sdiff {a b : ℝ} (τ : Finset ℝ) :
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

/-- Helper: any bounded function continuous on `Ioo t₀ t₁ \ τ` is interval-integrable on
`[t₀, t₁]`. -/
theorem intervalIntegrable_of_bounded_continuousOn_sdiff {F : Type*}
    [NormedAddCommGroup F] {t₀ t₁ : ℝ} (ht : t₀ < t₁) (τ : Finset ℝ) {f : ℝ → F}
    (hbdd : Bornology.IsBounded (f '' Icc t₀ t₁))
    (hcont : ContinuousOn f (Ioo t₀ t₁ \ (τ : Set ℝ))) :
    IntervalIntegrable f volume t₀ t₁ := by
  obtain ⟨C, _, hC⟩ := hbdd.exists_pos_norm_le
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc t₀ t₁)) := by
    rw [restrict_Ioc_eq_Ioo_sdiff τ]
    exact hcont.aestronglyMeasurable (isOpen_Ioo.sdiff τ.finite_toSet.isClosed).measurableSet
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  exact MeasureTheory.IntegrableOn.of_bound
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top) hmeas C (by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht' ↦
      hC _ (mem_image_of_mem f (Ioc_subset_Icc_self ht')))

/-- Helper: the first-variation integrand is interval-integrable on `[t₀, t₁]`. -/
theorem intervalIntegrable_firstVariation {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁) {xbar dx : ℝ → E}
    (hxbar : IsPiecewiseSmooth t₀ t₁ xbar) (hdx : IsPiecewiseSmooth t₀ t₁ dx) :
    IntervalIntegrable
      (fun t ↦ ⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
        ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ) volume t₀ t₁ := by
  obtain ⟨τ₁, -, -, _, hcont_xbar⟩ := hxbar.exists_corners ht
  obtain ⟨τ₂, -, -, _, hcont_dx⟩ := hdx.exists_corners ht
  let τ := τ₁ ∪ τ₂
  have hcont_xbar_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.continuousOn
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.continuousOn
  have hcont_fv : ContinuousOn
      (fun t ↦ ⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
        ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ) (Ioo t₀ t₁ \ (τ : Set ℝ)) := by
    have hsub : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
    have hjet : ContinuousOn (fun t ↦ (t, xbar t, deriv xbar t)) (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      continuousOn_id.prodMk ((hcont_xbar_icc.mono hsub).prodMk
        (hcont_xbar.mono fun t ht' ↦ ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ h)⟩))
    have hgx : ContinuousOn (fun t ↦ gradX L t (xbar t) (deriv xbar t))
        (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      hL.2.1.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩
    have hgy : ContinuousOn (fun t ↦ gradY L t (xbar t) (deriv xbar t))
        (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
      hL.2.2.1.comp hjet fun t ht' ↦ ⟨hsub ht', mem_univ _⟩
    exact (hgx.inner (hcont_dx_icc.mono hsub)).add
      (hgy.inner (hcont_dx.mono fun t ht' ↦ ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_right _ h)⟩))
  have hbdd_fv : Bornology.IsBounded
      ((fun t ↦ ⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
        ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ) '' Icc t₀ t₁) := by
    obtain ⟨Gx, hGxpos, hGx⟩ :=
      (isBounded_along_piecewiseSmooth ht hL.2.1 hxbar).exists_pos_norm_le
    obtain ⟨Gy, hGypos, hGy⟩ :=
      (isBounded_along_piecewiseSmooth ht hL.2.2.1 hxbar).exists_pos_norm_le
    obtain ⟨Nx, _, hNx⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont_dx_icc).isBounded.exists_pos_norm_le
    obtain ⟨Ny, _, hNy⟩ := (uIcc_of_le ht.le ▸ hdx.isBounded_image_deriv).exists_pos_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨Gx * Nx + Gy * Ny, ?_⟩
    rintro _ ⟨t, htIcc, rfl⟩
    have h1 : ‖⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ‖ ≤ Gx * Nx :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hGx _ (mem_image_of_mem _ htIcc))
        (hNx _ (mem_image_of_mem dx htIcc)) (norm_nonneg _) hGxpos.le)
    have h2 : ‖⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ‖ ≤ Gy * Ny :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hGy _ (mem_image_of_mem _ htIcc))
        (hNy _ (mem_image_of_mem (deriv dx) htIcc)) (norm_nonneg _) hGypos.le)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact intervalIntegrable_of_bounded_continuousOn_sdiff ht τ hbdd_fv hcont_fv

/-- If `xbar` is a weak local minimum of a `C¹` variational problem on `[t₀, t₁]`, then the first
variation vanishes along every zero-boundary piecewise smooth variation `dx`. -/
theorem firstVariation_eq_zero_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar)
    {dx : ℝ → E} (hdx : IsAdmissible t₀ t₁ 0 0 dx) :
    firstVariation L t₀ t₁ xbar dx = 0 := by
  obtain ⟨hxbar_adm, δ, hδpos, hmin⟩ := hxbar
  obtain ⟨τ₁, -, _, hdiff_xbar, hcont_xbar⟩ := hxbar_adm.1.exists_corners ht
  obtain ⟨τ₂, -, _, hdiff_dx, hcont_dx⟩ := hdx.1.exists_corners ht
  let τ := τ₁ ∪ τ₂
  let φ : ℝ → ℝ := fun s ↦ action L t₀ t₁ (fun t ↦ xbar t + s • dx t)
  obtain ⟨Mdx, _, hMdx⟩ := hdx.1.isBounded_image_deriv.exists_pos_norm_le
  obtain ⟨Mxbar, _, hMxbar⟩ := hxbar_adm.1.isBounded_image_deriv.exists_pos_norm_le
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.1.continuousOn
  have hcont_xbar_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar_adm.1.continuousOn
  let Nx := supNormOn t₀ t₁ dx
  have hNx_nonneg : 0 ≤ Nx := supNormOn_nonneg ht.le dx
  let S := Nx + Mdx + 1
  have hSpos : 0 < S := by linarith
  let r₀ := min (1 : ℝ) (δ / S)
  have hr₀pos : 0 < r₀ := lt_min zero_lt_one (div_pos hδpos hSpos)
  have hlocmin : IsLocalMin φ 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr₀pos) fun s hsball ↦ ?_
    have hsabs : |s| ≤ r₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hsball
      exact hsball.le
    have hxs_adm : IsAdmissible t₀ t₁ x₀ x₁ (fun t ↦ xbar t + s • dx t) := by
      refine ⟨hxbar_adm.1.add (hdx.1.smul s), ?_, ?_⟩
      · simp [hxbar_adm.left_eq, hdx.left_eq]
      · simp [hxbar_adm.right_eq, hdx.right_eq]
    have hsup_le : supNormOn t₀ t₁ (fun t ↦ (xbar t + s • dx t) - xbar t) ≤ δ := by
      have heq : (fun t ↦ (xbar t + s • dx t) - xbar t) = fun t ↦ s • dx t := by
        funext t
        abel
      rw [heq, supNormOn_smul ht.le s hcont_dx_icc]
      have hs1 : |s| ≤ δ / S := hsabs.trans (min_le_right _ _)
      calc
        |s| * Nx ≤ (δ / S) * Nx := mul_le_mul_of_nonneg_right hs1 hNx_nonneg
        _ ≤ (δ / S) * S := mul_le_mul_of_nonneg_left (by linarith) (div_pos hδpos hSpos).le
        _ = δ := by field_simp
    have hess_le :
        essSupNormOn t₀ t₁ (fun t ↦ deriv (fun u ↦ xbar u + s • dx u) t - deriv xbar t) ≤ δ := by
      let diffDeriv : ℝ → E := fun t ↦ deriv (fun u ↦ xbar u + s • dx u) t - deriv xbar t
      change essSupNormOn t₀ t₁ diffDeriv ≤ δ
      have hxs_pc := hxbar_adm.1.add (hdx.1.smul s)
      obtain ⟨τ₃, -, _, _, hcont_xs⟩ := hxs_pc.exists_corners ht
      let τall := τ ∪ τ₃
      have hcont_diff : ContinuousOn diffDeriv (Ioo t₀ t₁ \ (τall : Set ℝ)) := by
        have h1 : ContinuousOn (fun t ↦ deriv (fun u ↦ xbar u + s • dx u) t)
            (Ioo t₀ t₁ \ (τall : Set ℝ)) :=
          hcont_xs.mono fun t ht' ↦ ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_right _ h)⟩
        have h2 : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τall : Set ℝ)) :=
          hcont_xbar.mono fun t ht' ↦
            ⟨ht'.1, fun h ↦ ht'.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
        exact h1.sub h2
      have hbdd_diff : Bornology.IsBounded (diffDeriv '' Icc t₀ t₁) := by
        have h1 : Bornology.IsBounded
            ((fun t ↦ deriv (fun u ↦ xbar u + s • dx u) t) '' Icc t₀ t₁) :=
          uIcc_of_le ht.le ▸ hxs_pc.isBounded_image_deriv
        have h2 : Bornology.IsBounded (deriv xbar '' Icc t₀ t₁) :=
          uIcc_of_le ht.le ▸ hxbar_adm.1.isBounded_image_deriv
        obtain ⟨A, _, hA⟩ := h1.exists_pos_norm_le
        obtain ⟨B, _, hB⟩ := h2.exists_pos_norm_le
        refine isBounded_iff_forall_norm_le.2 ⟨A + B, ?_⟩
        rintro _ ⟨t, htmem, rfl⟩
        exact (norm_sub_le _ _).trans
          (add_le_add (hA _ (mem_image_of_mem _ htmem)) (hB _ (mem_image_of_mem _ htmem)))
      rw [essSupNormOn_le_iff_of_piecewiseContinuous hδpos.le τall hbdd_diff hcont_diff]
      intro t htmem
      have ht1 : t ∈ Ioo t₀ t₁ \ (τ₁ : Set ℝ) :=
        ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
      have ht2 : t ∈ Ioo t₀ t₁ \ (τ₂ : Set ℝ) :=
        ⟨htmem.1, fun h ↦ htmem.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
      have hd_eq : diffDeriv t = s • deriv dx t := by
        dsimp [diffDeriv]
        have h1 : deriv (fun u ↦ xbar u + s • dx u) t = deriv xbar t + deriv (fun u ↦ s • dx u) t :=
          deriv_fun_add (hdiff_xbar t ht1) ((hdiff_dx t ht2).const_smul s)
        have h2 : deriv (fun u ↦ s • dx u) t = s • deriv dx t := deriv_const_smul s (hdiff_dx t ht2)
        rw [h1, h2]
        abel
      rw [hd_eq, norm_smul, Real.norm_eq_abs]
      have hle_dx : ‖deriv dx t‖ ≤ Mdx :=
        hMdx _ (mem_image_of_mem (deriv dx) (uIcc_of_le ht.le ▸ Ioo_subset_Icc_self htmem.1))
      have hs1 : |s| ≤ δ / S := hsabs.trans (min_le_right _ _)
      calc
        |s| * ‖deriv dx t‖ ≤ (δ / S) * Mdx :=
          mul_le_mul hs1 hle_dx (norm_nonneg _) (div_pos hδpos hSpos).le
        _ ≤ (δ / S) * S := mul_le_mul_of_nonneg_left (by linarith) (div_pos hδpos hSpos).le
        _ = δ := by field_simp
    have h0 : φ 0 = action L t₀ t₁ xbar := by
      simp [φ]
    rw [h0]
    exact hmin (fun t ↦ xbar t + s • dx t) hxs_adm (max_le hsup_le hess_le)
  let F : ℝ → ℝ → ℝ := fun s t ↦
    L t (xbar t + s • dx t) (deriv (fun u ↦ xbar u + s • dx u) t)
  let F' : ℝ → ℝ → ℝ := fun s t ↦
    ⟪gradX L t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), dx t⟫_ℝ +
      ⟪gradY L t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), deriv dx t⟫_ℝ
  obtain ⟨Cx, hCx_nonneg, hCx⟩ :=
    exists_norm_le_param_piecewiseSmooth ht hL.2.1 hxbar_adm.1 hdx.1
  obtain ⟨Cy, hCy_nonneg, hCy⟩ :=
    exists_norm_le_param_piecewiseSmooth ht hL.2.2.1 hxbar_adm.1 hdx.1
  let bound : ℝ → ℝ := fun _ ↦ Cx * Nx + Cy * Mdx + 1
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (volume.restrict (Ι t₀ t₁)) :=
    Filter.Eventually.of_forall fun s ↦
      uIoc_of_le ht.le ▸
        (intervalIntegrable_along_piecewiseSmooth ht hL.1 (hxbar_adm.1.add (hdx.1.smul s))).1.1
  have hF_int : IntervalIntegrable (F 0) volume t₀ t₁ := by
    have hF0 : F 0 = fun t ↦ L t (xbar t) (deriv xbar t) := by
      funext t
      simp [F]
    rw [hF0]
    exact intervalIntegrable_along_piecewiseSmooth ht hL.1 hxbar_adm.1
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ι t₀ t₁)) := by
    have hF'0 : F' 0 = fun t ↦
        ⟪gradX L t (xbar t) (deriv xbar t), dx t⟫_ℝ +
          ⟪gradY L t (xbar t) (deriv xbar t), deriv dx t⟫_ℝ := by
      funext t
      simp [F']
    rw [hF'0, uIoc_of_le ht.le]
    exact (intervalIntegrable_firstVariation ht hL hxbar_adm.1 hdx.1).1.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖F' s t‖ ≤ bound t := by
    rw [uIoc_of_le ht.le]
    refine Filter.Eventually.of_forall fun t htIoc s hsball ↦ ?_
    have htIcc : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self htIoc
    have hsicc : s ∈ Icc (-1 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hsball
      exact ⟨hsball.1.le, hsball.2.le⟩
    have hterm1 : ‖⟪gradX L t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), dx t⟫_ℝ‖ ≤
        Cx * Nx :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul (hCx t htIcc s hsicc) (norm_le_supNormOn hcont_dx_icc htIcc)
          (norm_nonneg _) hCx_nonneg)
    have hterm2 :
        ‖⟪gradY L t (xbar t + s • dx t) (deriv xbar t + s • deriv dx t), deriv dx t⟫_ℝ‖ ≤
          Cy * Mdx :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul (hCy t htIcc s hsicc)
          (hMdx _ (mem_image_of_mem (deriv dx) (uIcc_of_le ht.le ▸ htIcc)))
          (norm_nonneg _) hCy_nonneg)
    dsimp only [F', bound]
    exact (norm_add_le _ _).trans (by linarith)
  have hbound_int : IntervalIntegrable bound volume t₀ t₁ := intervalIntegrable_const
  have hderiv_at : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ → ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun u ↦ F u t) (F' s t) s := by
    have hae_not : ∀ᵐ t ∂volume, t ∉ ((τ ∪ {t₁} : Finset ℝ) : Set ℝ) :=
      (τ ∪ {t₁}).finite_toSet.countable.ae_notMem volume
    rw [uIoc_of_le ht.le]
    filter_upwards [hae_not] with t htnot htIoc s _
    simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff,
      not_or] at htnot
    have htIoo : t ∈ Ioo t₀ t₁ := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htnot.2⟩
    have hxbar_at : DifferentiableAt ℝ xbar t :=
      hdiff_xbar t ⟨htIoo, fun h ↦ htnot.1 (Finset.mem_union_left _ h)⟩
    have hdx_at : DifferentiableAt ℝ dx t :=
      hdiff_dx t ⟨htIoo, fun h ↦ htnot.1 (Finset.mem_union_right _ h)⟩
    have hFu_eq : (fun u ↦ F u t) = fun u ↦
        L t (xbar t + u • dx t) (deriv xbar t + u • deriv dx t) := by
      funext u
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
    have htotal := hL.hasFDerivAt_prod (Ioc_subset_Icc_self htIoc)
      (xbar t + s • dx t) (deriv xbar t + s • deriv dx t)
    have hcomp := htotal.comp_hasDerivAt s (hxcurve.prodMk hycurve)
    convert hcomp using 1
    · rfl
    · simp [F']
  obtain ⟨_, hderiv_int⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hderiv_at
  have hφ_eq : φ = fun s ↦ ∫ t in t₀..t₁, F s t := funext fun s ↦ action_def L t₀ t₁ _
  have hfderiv0 : fderiv ℝ (fun s ↦ ∫ t in t₀..t₁, F s t) 0 = 0 :=
    IsLocalMin.fderiv_eq_zero (hφ_eq ▸ hlocmin)
  have hzero : ∫ t in t₀..t₁, F' 0 t = 0 := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hderiv_int.hasFDerivAt.fderiv.symm.trans hfderiv0)
    simpa [F'] using h
  rw [firstVariation_def]
  refine hzero.symm ▸ intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
  simp [F']

/-- Vanishing of the first variation along admissible trajectory differences `x - xbar` for any
weak local minimum `xbar` of a `C¹` variational problem. -/
theorem firstVariation_sub_eq_zero_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar x : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar)
    (hx : IsAdmissible t₀ t₁ x₀ x₁ x) :
    firstVariation L t₀ t₁ xbar (fun t ↦ x t - xbar t) = 0 :=
  firstVariation_eq_zero_of_isWeakLocalMin ht hL hxbar (hx.sub_admissible_zero hxbar.1)

/-- Every weak local minimum of a `C¹` variational problem is an admissible extremal. -/
theorem isExtremal_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar) :
    IsExtremal L t₀ t₁ x₀ x₁ xbar :=
  ⟨hxbar.1, fun _ hdx ↦ firstVariation_eq_zero_of_isWeakLocalMin ht hL hxbar hdx⟩

/-- Unit piecewise-linear tent peak supported on `[a, b]` with peak `1` at `m`. -/
noncomputable def tentPeak (a m b t : ℝ) : ℝ :=
  if t ≤ a then 0
  else if t ≤ m then (t - a) / (m - a)
  else if t ≤ b then (b - t) / (b - m)
  else 0

/-- `tentPeak a m b` is everywhere nonnegative when `a < m < b`. -/
theorem tentPeak_nonneg {a m b : ℝ} (ham : a < m) (hmb : m < b) (t : ℝ) :
    0 ≤ tentPeak a m b t := by
  unfold tentPeak
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact div_nonneg (sub_nonneg.2 (lt_of_not_ge h1).le) (sub_pos.2 ham).le
  · exact div_nonneg (sub_nonneg.2 h3) (sub_pos.2 hmb).le
  · exact le_rfl

/-- `tentPeak a m b` is bounded above by `1` everywhere when `a < m < b`. -/
theorem tentPeak_le_one {a m b : ℝ} (ham : a < m) (hmb : m < b) (t : ℝ) :
    tentPeak a m b t ≤ 1 := by
  unfold tentPeak
  split_ifs with h1 h2 h3
  · exact zero_le_one
  · rw [div_le_one (sub_pos.2 ham)]
    linarith
  · rw [div_le_one (sub_pos.2 hmb)]
    linarith [lt_of_not_ge h2]
  · exact zero_le_one

/-- `tentPeak a m b t` vanishes for all `t ≤ a`. -/
theorem tentPeak_eq_zero_of_le {a m b t : ℝ} (ht : t ≤ a) :
    tentPeak a m b t = 0 := by
  simp [tentPeak, ht]

/-- `tentPeak a m b t` vanishes for all `t ≥ b` when `m < b`. -/
theorem tentPeak_eq_zero_of_ge {a m b t : ℝ} (hmb : m < b) (ht : b ≤ t) :
    tentPeak a m b t = 0 := by
  unfold tentPeak
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    linarith
  · have htb : t = b := le_antisymm h3 ht
    subst htb
    simp
  · rfl

/-- Derivative of `tentPeak a m b` on the rising open segment `(a, m)` is `1 / (m - a)`. -/
theorem hasDerivAt_tentPeak_left {a m b t : ℝ} (ht : t ∈ Ioo a m) :
    HasDerivAt (tentPeak a m b) (1 / (m - a)) t := by
  have hev : tentPeak a m b =ᶠ[𝓝 t] fun s ↦ (s - a) / (m - a) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp [tentPeak, not_le.2 hs.1, hs.2.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simpa using ((hasDerivAt_id t).sub_const a).div_const (m - a)

/-- Derivative of `tentPeak a m b` on the falling open segment `(m, b)` is `-1 / (b - m)`. -/
theorem hasDerivAt_tentPeak_right {a m b t : ℝ} (ham : a < m) (ht : t ∈ Ioo m b) :
    HasDerivAt (tentPeak a m b) (-1 / (b - m)) t := by
  have hev : tentPeak a m b =ᶠ[𝓝 t] fun s ↦ (b - s) / (b - m) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hsa : ¬ s ≤ a := not_le.2 (ham.trans hs.1)
    have hsm : ¬ s ≤ m := not_le.2 hs.1
    simp [tentPeak, hsa, hsm, hs.2.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simpa [neg_div] using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - m)

/-- Derivative of `tentPeak a m b` strictly to the left of `a` vanishes. -/
theorem hasDerivAt_tentPeak_below {a m b t : ℝ} (ht : t < a) :
    HasDerivAt (tentPeak a m b) 0 t := by
  have hev : tentPeak a m b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact tentPeak_eq_zero_of_le (le_of_lt hs)
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- Derivative of `tentPeak a m b` strictly to the right of `b` vanishes when `m < b`. -/
theorem hasDerivAt_tentPeak_above {a m b t : ℝ} (hmb : m < b) (ht : b < t) :
    HasDerivAt (tentPeak a m b) 0 t := by
  have hev : tentPeak a m b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact tentPeak_eq_zero_of_ge hmb (le_of_lt hs)
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

omit [CompleteSpace E] in
/-- Scaling `tentPeak a m b` by a vector `v : E` yields a zero-boundary piecewise smooth variation
on `[t₀, t₁]` whenever `t₀ ≤ a < m < b ≤ t₁`. -/
theorem isAdmissible_tentPeak_smul {t₀ a m b t₁ : ℝ}
    (ht₀a : t₀ ≤ a) (ham : a < m) (hmb : m < b) (hbt₁ : b ≤ t₁) (v : E) :
    IsAdmissible t₀ t₁ 0 0 (fun t ↦ tentPeak a m b t • v) := by
  let p₃ : ℝ → ℝ := fun t ↦ if t ≤ b then (b - t) / (b - m) else 0
  let p₂ : ℝ → ℝ := fun t ↦ if t ≤ m then (t - a) / (m - a) else p₃ t
  let p₁ : ℝ → ℝ := fun t ↦ if t ≤ a then 0 else p₂ t
  have hp₃ : IsPiecewiseSmooth m t₁ p₃ := by
    refine IsPiecewiseSmooth.if_le ?_ ?_ hmb.le hbt₁ (by simp)
    · exact IsPiecewiseSmooth.of_contDiffOn
        ((contDiff_const.sub contDiff_id).div_const _).contDiffOn
    · exact IsPiecewiseSmooth.of_contDiffOn contDiffOn_const
  have hp₂ : IsPiecewiseSmooth a t₁ p₂ := by
    refine IsPiecewiseSmooth.if_le ?_ hp₃ ham.le (hmb.le.trans hbt₁) ?_
    · exact IsPiecewiseSmooth.of_contDiffOn
        ((contDiff_id.sub contDiff_const).div_const _).contDiffOn
    · have hbm_ne : b - m ≠ 0 := sub_ne_zero.2 hmb.ne'
      have hma_ne : m - a ≠ 0 := sub_ne_zero.2 ham.ne'
      simp [p₃, hmb.le, hbm_ne, hma_ne]
  have hp₁ : IsPiecewiseSmooth t₀ t₁ p₁ := by
    refine IsPiecewiseSmooth.if_le ?_ hp₂ ht₀a (ham.le.trans (hmb.le.trans hbt₁)) ?_
    · exact IsPiecewiseSmooth.of_contDiffOn contDiffOn_const
    · simp [p₂, ham.le]
  have htent_eq : tentPeak a m b = p₁ := rfl
  have hsmul : IsPiecewiseSmooth t₀ t₁ (fun t ↦ tentPeak a m b t • v) := by
    rw [htent_eq]
    exact ((contDiff_id.smul_const v).contDiffOn (s := univ)).comp_isPiecewiseC1On
      hp₁ (mapsTo_univ _ _)
  refine ⟨hsmul, ?_, ?_⟩
  · simp [tentPeak_eq_zero_of_le ht₀a]
  · simp [tentPeak_eq_zero_of_ge hmb hbt₁]

/-- Euler--Lagrange equation in integral form along any admissible extremal `xbar` with finite
corner set `τ ⊂ (t₀, t₁)`:
`gradY L t (xbar t) (deriv xbar t) - ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν) = c`
for all `t ∈ (t₀, t₁) \ τ`, together with the corresponding one-sided endpoint limits at `t₀⁺` and
`t₁⁻`. -/
theorem exists_const_integral_euler {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {τ : Finset ℝ}
    (hcont : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ))) :
    ∃ c : E,
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ),
        gradY L t (xbar t) (deriv xbar t) - ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν) = c) ∧
      Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t) -
        ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν)) (𝓝[>] t₀) (𝓝 c) ∧
      Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t) -
        ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν)) (𝓝[<] t₁) (𝓝 c) := by
  let lx : ℝ → E := fun t ↦ gradX L t (xbar t) (deriv xbar t)
  let ly : ℝ → E := fun t ↦ gradY L t (xbar t) (deriv xbar t)
  have hcont_xbar_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.1.1.continuousOn
  have hopen_sdiff : IsOpen (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    isOpen_Ioo.sdiff τ.finite_toSet.isClosed
  have hsub_icc : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hjet : ContinuousOn (fun t ↦ (t, xbar t, deriv xbar t)) (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    continuousOn_id.prodMk ((hcont_xbar_icc.mono hsub_icc).prodMk hcont)
  have hlx_cont : ContinuousOn lx (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    hL.2.1.comp hjet fun t ht' ↦ ⟨hsub_icc ht', mem_univ _⟩
  have hly_cont : ContinuousOn ly (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    hL.2.2.1.comp hjet fun t ht' ↦ ⟨hsub_icc ht', mem_univ _⟩
  have hint_lx : IntervalIntegrable lx volume t₀ t₁ :=
    intervalIntegrable_of_bounded_continuousOn_sdiff ht τ
      (isBounded_along_piecewiseSmooth ht hL.2.1 hxbar.1.1) hlx_cont
  have hint_ly : IntervalIntegrable ly volume t₀ t₁ :=
    intervalIntegrable_of_bounded_continuousOn_sdiff ht τ
      (isBounded_along_piecewiseSmooth ht hL.2.2.1 hxbar.1.1) hly_cont
  let F : ℝ → E := fun t ↦ ∫ ν in t₀..t, lx ν
  have hint_lx_icc : IntegrableOn lx (Icc t₀ t₁) volume := by
    rw [← Ioc_union_left ht.le]
    exact hint_lx.1.union (integrableOn_singleton (hx := by rw [Real.volume_singleton]; simp))
  have hF_cont : ContinuousOn F (Icc t₀ t₁) :=
    (intervalIntegral.continuousOn_primitive hint_lx_icc).congr
      fun t ht' ↦ intervalIntegral.integral_of_le ht'.1
  have hF_deriv : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), HasDerivAt F (lx t) t := by
    intro t htmem
    have hcat : ContinuousAt lx t := hlx_cont.continuousAt (hopen_sdiff.mem_nhds htmem)
    have hmeas : StronglyMeasurableAtFilter lx (𝓝 t) :=
      ⟨Ioo t₀ t₁ \ (τ : Set ℝ), hopen_sdiff.mem_nhds htmem,
        hlx_cont.aestronglyMeasurable hopen_sdiff.measurableSet⟩
    have hint_t : IntervalIntegrable lx volume t₀ t :=
      hint_lx.mono_set (by
        rw [uIcc_of_le htmem.1.1.le, uIcc_of_le ht.le]
        exact Icc_subset_Icc_right htmem.1.2.le)
    exact intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcat
  let h : ℝ → E := fun t ↦ ly t - F t
  have hh_cont : ContinuousOn h (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    hly_cont.sub (hF_cont.mono hsub_icc)
  have hint_F : IntervalIntegrable F volume t₀ t₁ := hF_cont.intervalIntegrable_of_Icc ht.le
  have hint_h : IntervalIntegrable h volume t₀ t₁ := hint_ly.sub hint_F
  let H : ℝ → E := fun t ↦ ∫ s in t₀..t, h s
  have hint_h_icc : IntegrableOn h (Icc t₀ t₁) volume := by
    rw [← Ioc_union_left ht.le]
    exact hint_h.1.union (integrableOn_singleton (hx := by rw [Real.volume_singleton]; simp))
  have hH_cont : ContinuousOn H (Icc t₀ t₁) :=
    (intervalIntegral.continuousOn_primitive hint_h_icc).congr
      fun t ht' ↦ intervalIntegral.integral_of_le ht'.1
  have hH_deriv : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), HasDerivAt H (h t) t := by
    intro t htmem
    have hcat : ContinuousAt h t := hh_cont.continuousAt (hopen_sdiff.mem_nhds htmem)
    have hmeas : StronglyMeasurableAtFilter h (𝓝 t) :=
      ⟨Ioo t₀ t₁ \ (τ : Set ℝ), hopen_sdiff.mem_nhds htmem,
        hh_cont.aestronglyMeasurable hopen_sdiff.measurableSet⟩
    have hint_t : IntervalIntegrable h volume t₀ t :=
      hint_h.mono_set (by
        rw [uIcc_of_le htmem.1.1.le, uIcc_of_le ht.le]
        exact Icc_subset_Icc_right htmem.1.2.le)
    exact intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcat
  have hH_inner_int : ∀ (c d : ℝ) (v : E), c ≤ d → c ∈ Icc t₀ t₁ → d ∈ Icc t₀ t₁ →
      ∫ s in c..d, ⟪h s, v⟫_ℝ = ⟪H d - H c, v⟫_ℝ := by
    intro c d v hcd hc hd
    have hsub0 : Icc c d ⊆ Icc t₀ t₁ := fun s hs ↦ ⟨hc.1.trans hs.1, hs.2.trans hd.2⟩
    have hint_hv : IntervalIntegrable (fun s ↦ ⟪h s, v⟫_ℝ) volume t₀ t₁ := by
      have hfun : (fun s ↦ ⟪h s, v⟫_ℝ) = fun s ↦ (innerSL ℝ v) (h s) := by
        funext s
        exact (real_inner_comm _ _).trans (innerSL_apply_apply ℝ v (h s)).symm
      rw [hfun]
      exact ⟨(innerSL ℝ v).integrable_comp hint_h.1, (innerSL ℝ v).integrable_comp hint_h.2⟩
    have hint_mono : ∀ u w : ℝ, u ≤ w → Icc u w ⊆ Icc t₀ t₁ →
        IntervalIntegrable (fun s ↦ ⟪h s, v⟫_ℝ) volume u w := fun u w huw huv ↦
      hint_hv.mono_set (by rw [uIcc_of_le huw, uIcc_of_le ht.le]; exact huv)
    have hcont_inner : ContinuousOn (fun s ↦ ⟪H s, v⟫_ℝ) (Icc t₀ t₁) :=
      hH_cont.inner continuousOn_const
    have hint_sub : ∫ s in c..d, ⟪h s, v⟫_ℝ = ⟪H d, v⟫_ℝ - ⟪H c, v⟫_ℝ := by
      refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τ)
        (Q := fun u w ↦ ∫ s in u..w, ⟪h s, v⟫_ℝ = ⟪H w, v⟫_ℝ - ⟪H u, v⟫_ℝ)
        (fun u w huw huv hdisj ↦ ?_) (fun u m w hum hmw hsub_uw h₁ h₂ ↦ ?_) hcd hsub0
      · rcases eq_or_lt_of_le huw with rfl | _
        · simp
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huw (hcont_inner.mono huv)
          (fun s hs ↦ ?_) (hint_mono u w huw huv)
        have hs' : s ∈ Ioo t₀ t₁ \ (τ : Set ℝ) :=
          ⟨⟨(huv (left_mem_Icc.2 huw)).1.trans_lt hs.1,
            hs.2.trans_le (huv (right_mem_Icc.2 huw)).2⟩,
            fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) hs⟩
        simpa using (hH_deriv s hs').inner ℝ (hasDerivAt_const s v)
      · have hsub1 : Icc u m ⊆ Icc t₀ t₁ :=
          (Icc_subset_Icc_right hmw).trans hsub_uw
        have hsub2 : Icc m w ⊆ Icc t₀ t₁ :=
          (Icc_subset_Icc_left hum).trans hsub_uw
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_mono u m hum hsub1) (hint_mono m w hmw hsub2), h₁, h₂]
        abel
    rw [hint_sub, inner_sub_left]
  have hslope_eq : ∀ a m b : ℝ, t₀ < a → a < m → m < b → b < t₁ →
      (1 / (m - a)) • (H m - H a) = (1 / (b - m)) • (H b - H m) := by
    intro a m b ht₀a ham hmb hbt₁
    apply ext_inner_right ℝ
    intro v
    rw [← sub_eq_zero, ← inner_sub_left]
    let φ : ℝ → E := fun s ↦ tentPeak a m b s • v
    have hφ_adm : IsAdmissible t₀ t₁ 0 0 φ :=
      isAdmissible_tentPeak_smul ht₀a.le ham hmb hbt₁.le v
    have hfv : firstVariation L t₀ t₁ xbar φ = 0 := hxbar.2 φ hφ_adm
    let τall : Finset ℝ := τ ∪ {a, m, b}
    have hG_cont : ContinuousOn (fun s ↦ ⟪F s, φ s⟫_ℝ) (Icc t₀ t₁) :=
      hF_cont.inner (uIcc_of_le ht.le ▸ hφ_adm.1.continuousOn)
    have hG_deriv : ∀ s ∈ Ioo t₀ t₁ \ (τall : Set ℝ),
        HasDerivAt (fun u ↦ ⟪F u, φ u⟫_ℝ) (⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ) s := by
      intro s hs
      have hsτ : s ∈ Ioo t₀ t₁ \ (τ : Set ℝ) :=
        ⟨hs.1, fun hmem ↦ hs.2 (Finset.mem_coe.2 (Finset.mem_union_left _ hmem))⟩
      have hsa_ne : s ≠ a := fun heq ↦ hs.2 (by simp [τall, heq])
      have hsm_ne : s ≠ m := fun heq ↦ hs.2 (by simp [τall, heq])
      have hsb_ne : s ≠ b := fun heq ↦ hs.2 (by simp [τall, heq])
      have htent_d : DifferentiableAt ℝ (tentPeak a m b) s := by
        rcases lt_or_gt_of_ne hsa_ne with hsa | has
        · exact (hasDerivAt_tentPeak_below hsa).differentiableAt
        · rcases lt_or_gt_of_ne hsm_ne with hsm | hms
          · exact (hasDerivAt_tentPeak_left ⟨has, hsm⟩).differentiableAt
          · rcases lt_or_gt_of_ne hsb_ne with hsb | hbs
            · exact (hasDerivAt_tentPeak_right ham ⟨hms, hsb⟩).differentiableAt
            · exact (hasDerivAt_tentPeak_above hmb hbs).differentiableAt
      have hφ_d : HasDerivAt φ (deriv φ s) s :=
        (htent_d.hasDerivAt.smul_const v).congr_deriv
          (htent_d.hasDerivAt.smul_const v).deriv.symm
      exact ((hF_deriv s hsτ).inner ℝ hφ_d).congr_deriv (add_comm _ _)
    have hint_Fφ : IntervalIntegrable (fun s ↦ ⟪F s, deriv φ s⟫_ℝ) volume t₀ t₁ := by
      obtain ⟨τφ, -, _, _, hcont_φ⟩ := hφ_adm.1.exists_corners ht
      have hcont_Fφ : ContinuousOn (fun s ↦ ⟪F s, deriv φ s⟫_ℝ) (Ioo t₀ t₁ \ (τφ : Set ℝ)) :=
        (hF_cont.mono (sdiff_subset.trans Ioo_subset_Icc_self)).inner hcont_φ
      have hbdd_Fφ : Bornology.IsBounded ((fun s ↦ ⟪F s, deriv φ s⟫_ℝ) '' Icc t₀ t₁) := by
        obtain ⟨MF, hMFpos, hMF⟩ :=
          (isCompact_Icc.image_of_continuousOn hF_cont).isBounded.exists_pos_norm_le
        obtain ⟨Mφ, _, hMφ⟩ :=
          (uIcc_of_le ht.le ▸ hφ_adm.1.isBounded_image_deriv).exists_pos_norm_le
        refine isBounded_iff_forall_norm_le.2 ⟨MF * Mφ, ?_⟩
        rintro _ ⟨s, hsIcc, rfl⟩
        exact (norm_inner_le_norm _ _).trans (mul_le_mul (hMF _ (mem_image_of_mem F hsIcc))
          (hMφ _ (mem_image_of_mem (deriv φ) hsIcc)) (norm_nonneg _) hMFpos.le)
      exact intervalIntegrable_of_bounded_continuousOn_sdiff ht τφ hbdd_Fφ hcont_Fφ
    have hint_lxφ : IntervalIntegrable (fun s ↦ ⟪lx s, φ s⟫_ℝ) volume t₀ t₁ := by
      have hint_full := intervalIntegrable_firstVariation ht hL hxbar.1.1 hφ_adm.1
      have hsub_eq : (fun s ↦ ⟪lx s, φ s⟫_ℝ) = fun s ↦
          (⟪lx s, φ s⟫_ℝ + ⟪ly s, deriv φ s⟫_ℝ) - ⟪ly s, deriv φ s⟫_ℝ := by
        funext s
        ring
      have hint_lyφ : IntervalIntegrable (fun s ↦ ⟪ly s, deriv φ s⟫_ℝ) volume t₀ t₁ := by
        obtain ⟨τφ, -, _, _, hcont_φ⟩ := hφ_adm.1.exists_corners ht
        have hcont_lyφ : ContinuousOn (fun s ↦ ⟪ly s, deriv φ s⟫_ℝ)
            (Ioo t₀ t₁ \ ((τ ∪ τφ : Finset ℝ) : Set ℝ)) :=
          (hly_cont.mono fun s (hs : s ∈ Ioo t₀ t₁ \ ((τ ∪ τφ : Finset ℝ) : Set ℝ)) ↦
            ⟨hs.1, fun h ↦ hs.2 (Finset.mem_union_left _ h)⟩).inner
          (hcont_φ.mono fun s (hs : s ∈ Ioo t₀ t₁ \ ((τ ∪ τφ : Finset ℝ) : Set ℝ)) ↦
            ⟨hs.1, fun h ↦ hs.2 (Finset.mem_union_right _ h)⟩)
        have hbdd_lyφ : Bornology.IsBounded ((fun s ↦ ⟪ly s, deriv φ s⟫_ℝ) '' Icc t₀ t₁) := by
          obtain ⟨ML, hMLpos, hML⟩ :=
            (isBounded_along_piecewiseSmooth ht hL.2.2.1 hxbar.1.1).exists_pos_norm_le
          obtain ⟨Mφ, _, hMφ⟩ :=
            (uIcc_of_le ht.le ▸ hφ_adm.1.isBounded_image_deriv).exists_pos_norm_le
          refine isBounded_iff_forall_norm_le.2 ⟨ML * Mφ, ?_⟩
          rintro _ ⟨s, hsIcc, rfl⟩
          exact (norm_inner_le_norm _ _).trans (mul_le_mul (hML _ (mem_image_of_mem ly hsIcc))
            (hMφ _ (mem_image_of_mem (deriv φ) hsIcc)) (norm_nonneg _) hMLpos.le)
        exact intervalIntegrable_of_bounded_continuousOn_sdiff ht (τ ∪ τφ) hbdd_lyφ hcont_lyφ
      rw [hsub_eq]
      exact hint_full.sub hint_lyφ
    have hibp : ∫ s in t₀..t₁, (⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ) =
        ⟪F t₁, φ t₁⟫_ℝ - ⟪F t₀, φ t₀⟫_ℝ := by
      refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τall)
        (Q := fun u w ↦ ∫ s in u..w, (⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ) =
          ⟪F w, φ w⟫_ℝ - ⟪F u, φ u⟫_ℝ)
        (fun u w huw huv hdisj ↦ ?_) (fun u m' w hum hmw huv h₁ h₂ ↦ ?_) ht.le Subset.rfl
      · rcases eq_or_lt_of_le huw with rfl | _
        · simp
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huw (hG_cont.mono huv)
          (fun s hs ↦ ?_)
          ((hint_lxφ.add hint_Fφ).mono_set (by rw [uIcc_of_le huw, uIcc_of_le ht.le]; exact huv))
        exact hG_deriv s ⟨⟨(huv (left_mem_Icc.2 huw)).1.trans_lt hs.1,
          hs.2.trans_le (huv (right_mem_Icc.2 huw)).2⟩,
          fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) hs⟩
      · have hint1 : IntervalIntegrable (fun s ↦ ⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ)
            volume u m' :=
          (hint_lxφ.add hint_Fφ).mono_set
            (by rw [uIcc_of_le hum, uIcc_of_le ht.le]; exact (Icc_subset_Icc_right hmw).trans huv)
        have hint2 : IntervalIntegrable (fun s ↦ ⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ)
            volume m' w :=
          (hint_lxφ.add hint_Fφ).mono_set
            (by rw [uIcc_of_le hmw, uIcc_of_le ht.le]; exact (Icc_subset_Icc_left hum).trans huv)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h₁, h₂]
        abel
    have hibp_zero : ∫ s in t₀..t₁, (⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ) = 0 := by
      rw [hibp]
      simp [hφ_adm.left_eq, hφ_adm.right_eq]
    have hint_hφ : IntervalIntegrable (fun s ↦ ⟪h s, deriv φ s⟫_ℝ) volume t₀ t₁ := by
      have hsub_eq : (fun s ↦ ⟪h s, deriv φ s⟫_ℝ) = fun s ↦
          (⟪lx s, φ s⟫_ℝ + ⟪ly s, deriv φ s⟫_ℝ) - (⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ) := by
        funext s
        simp only [h, inner_sub_left]
        ring
      rw [hsub_eq]
      exact (intervalIntegrable_firstVariation ht hL hxbar.1.1 hφ_adm.1).sub
        (hint_lxφ.add hint_Fφ)
    have hzero_hφ : ∫ s in t₀..t₁, ⟪h s, deriv φ s⟫_ℝ = 0 := by
      have hsub_eq : (fun s ↦ ⟪h s, deriv φ s⟫_ℝ) = fun s ↦
          (⟪lx s, φ s⟫_ℝ + ⟪ly s, deriv φ s⟫_ℝ) - (⟪lx s, φ s⟫_ℝ + ⟪F s, deriv φ s⟫_ℝ) := by
        funext s
        simp only [h, inner_sub_left]
        ring
      rw [hsub_eq, intervalIntegral.integral_sub
        (intervalIntegrable_firstVariation ht hL hxbar.1.1 hφ_adm.1) (hint_lxφ.add hint_Fφ)]
      have hfv' : ∫ s in t₀..t₁, (⟪lx s, φ s⟫_ℝ + ⟪ly s, deriv φ s⟫_ℝ) = 0 := hfv
      rw [hfv', hibp_zero, sub_zero]
    have hsplit1 := hint_hφ.mono_set (by
      rw [uIcc_of_le ht₀a.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc_right (ham.le.trans (hmb.le.trans hbt₁.le)))
    have hsplit2 := hint_hφ.mono_set (by
      rw [uIcc_of_le ham.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc ht₀a.le (hmb.le.trans hbt₁.le))
    have hsplit3 := hint_hφ.mono_set (by
      rw [uIcc_of_le hmb.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc (ht₀a.le.trans ham.le) hbt₁.le)
    have hsplit4 := hint_hφ.mono_set (by
      rw [uIcc_of_le hbt₁.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc_left (ht₀a.le.trans (ham.le.trans hmb.le)))
    have hp1 : ∫ s in t₀..a, ⟪h s, deriv φ s⟫_ℝ = 0 := by
      rw [← intervalIntegral.integral_zero (a := t₀) (b := a) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht₀a.le]
      filter_upwards [(countable_singleton a).ae_notMem volume] with s hsa hsIoc
      have hs_lt : s < a := lt_of_le_of_ne hsIoc.2 hsa
      have hds : deriv φ s = 0 := by
        simpa [φ] using ((hasDerivAt_tentPeak_below hs_lt).smul_const v).deriv
      simp [hds]
    have hp2 : ∫ s in a..m, ⟪h s, deriv φ s⟫_ℝ = (1 / (m - a)) * ⟪H m - H a, v⟫_ℝ := by
      have hcongr : ∫ s in a..m, ⟪h s, deriv φ s⟫_ℝ =
          ∫ s in a..m, (1 / (m - a)) * ⟪h s, v⟫_ℝ := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le ham.le]
        filter_upwards [(countable_singleton m).ae_notMem volume] with s hsm hsIoc
        have hsIoo : s ∈ Ioo a m := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsm⟩
        have hds : deriv φ s = (1 / (m - a)) • v := by
          simpa [φ] using ((hasDerivAt_tentPeak_left hsIoo).smul_const v).deriv
        rw [hds, inner_smul_right]
      rw [hcongr, intervalIntegral.integral_const_mul,
        hH_inner_int a m v ham.le ⟨ht₀a.le, ham.le.trans (hmb.le.trans hbt₁.le)⟩
          ⟨ht₀a.le.trans ham.le, hmb.le.trans hbt₁.le⟩]
    have hp3 : ∫ s in m..b, ⟪h s, deriv φ s⟫_ℝ = (-1 / (b - m)) * ⟪H b - H m, v⟫_ℝ := by
      have hcongr : ∫ s in m..b, ⟪h s, deriv φ s⟫_ℝ =
          ∫ s in m..b, (-1 / (b - m)) * ⟪h s, v⟫_ℝ := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hmb.le]
        filter_upwards [(countable_singleton b).ae_notMem volume] with s hsb hsIoc
        have hsIoo : s ∈ Ioo m b := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsb⟩
        have hds : deriv φ s = (-1 / (b - m)) • v := by
          simpa [φ] using ((hasDerivAt_tentPeak_right ham hsIoo).smul_const v).deriv
        rw [hds, inner_smul_right]
      rw [hcongr, intervalIntegral.integral_const_mul,
        hH_inner_int m b v hmb.le ⟨ht₀a.le.trans ham.le, hmb.le.trans hbt₁.le⟩
          ⟨ht₀a.le.trans (ham.le.trans hmb.le), hbt₁.le⟩]
    have hp4 : ∫ s in b..t₁, ⟪h s, deriv φ s⟫_ℝ = 0 := by
      rw [← intervalIntegral.integral_zero (a := b) (b := t₁) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hbt₁.le]
      filter_upwards [(countable_singleton t₁).ae_notMem volume] with s _ hsIoc
      have hds : deriv φ s = 0 := by
        simpa [φ] using ((hasDerivAt_tentPeak_above hmb hsIoc.1).smul_const v).deriv
      simp [hds]
    have hsum : ∫ s in t₀..t₁, ⟪h s, deriv φ s⟫_ℝ =
        (1 / (m - a)) * ⟪H m - H a, v⟫_ℝ + (-1 / (b - m)) * ⟪H b - H m, v⟫_ℝ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hsplit1.trans hsplit2)
        (hsplit3.trans hsplit4),
        ← intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2,
        ← intervalIntegral.integral_add_adjacent_intervals hsplit3 hsplit4, hp1, hp2, hp3, hp4]
      ring
    rw [hzero_hφ] at hsum
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    linear_combination -hsum
  have hH_t0 : H t₀ = 0 := by
    simp [H]
  have hright_lim : ∀ m b : ℝ, t₀ < m → m < b → b < t₁ →
      (1 / (m - t₀)) • H m = (1 / (b - m)) • (H b - H m) := by
    intro m b ht₀m hmb hbt₁
    let aseq : ℕ → ℝ := fun k ↦ t₀ + (m - t₀) / ((k : ℝ) + 2)
    have ha_mem : ∀ k : ℕ, t₀ < aseq k ∧ aseq k < m := fun k ↦ by
      have hpos1 : (0 : ℝ) < m - t₀ := sub_pos.2 ht₀m
      have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv : (m - t₀) / ((k : ℝ) + 2) < m - t₀ := div_lt_self hpos1 (by linarith)
      constructor <;> dsimp [aseq] <;> linarith [div_pos hpos1 hpos2]
    have hseq : ∀ k : ℕ, (1 / (m - aseq k)) • (H m - H (aseq k)) =
        (1 / (b - m)) • (H b - H m) :=
      fun k ↦ hslope_eq (aseq k) m b (ha_mem k).1 (ha_mem k).2 hmb hbt₁
    have htend_a : Tendsto aseq atTop (𝓝 t₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ (m - t₀) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [aseq] using tendsto_const_nhds.add h0
    have htend_Ha : Tendsto (fun k ↦ H (aseq k)) atTop (𝓝 (H t₀)) := by
      refine (hH_cont.continuousWithinAt (left_mem_Icc.2 ht.le)).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_a ?_
      exact Filter.Eventually.of_forall fun k ↦
        ⟨(ha_mem k).1.le, (ha_mem k).2.le.trans (hmb.le.trans hbt₁.le)⟩
    have htend_lhs : Tendsto (fun k ↦ (1 / (m - aseq k)) • (H m - H (aseq k))) atTop
        (𝓝 ((1 / (m - t₀)) • (H m - H t₀))) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.sub htend_a) (sub_ne_zero.2 ht₀m.ne')).smul
        (tendsto_const_nhds.sub htend_Ha)
    have hlim := tendsto_nhds_unique htend_lhs
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ (hseq k).symm))
    simpa [hH_t0] using hlim
  have hfull_lim : ∀ m ∈ Ioo t₀ t₁,
      (1 / (m - t₀)) • H m = (1 / (t₁ - m)) • (H t₁ - H m) := by
    intro m hm
    let bseq : ℕ → ℝ := fun k ↦ t₁ - (t₁ - m) / ((k : ℝ) + 2)
    have hb_mem : ∀ k : ℕ, m < bseq k ∧ bseq k < t₁ := fun k ↦ by
      have hpos1 : (0 : ℝ) < t₁ - m := sub_pos.2 hm.2
      have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv : (t₁ - m) / ((k : ℝ) + 2) < t₁ - m := div_lt_self hpos1 (by linarith)
      constructor <;> dsimp [bseq] <;> linarith [div_pos hpos1 hpos2]
    have hseq : ∀ k : ℕ, (1 / (bseq k - m)) • (H (bseq k) - H m) = (1 / (m - t₀)) • H m :=
      fun k ↦ (hright_lim m (bseq k) hm.1 (hb_mem k).1 (hb_mem k).2).symm
    have htend_b : Tendsto bseq atTop (𝓝 t₁) := by
      have h0 : Tendsto (fun k : ℕ ↦ (t₁ - m) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [bseq] using tendsto_const_nhds.sub h0
    have htend_Hb : Tendsto (fun k ↦ H (bseq k)) atTop (𝓝 (H t₁)) := by
      refine (hH_cont.continuousWithinAt (right_mem_Icc.2 ht.le)).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_b ?_
      exact Filter.Eventually.of_forall fun k ↦
        ⟨hm.1.le.trans (hb_mem k).1.le, (hb_mem k).2.le⟩
    have htend_rhs : Tendsto (fun k ↦ (1 / (bseq k - m)) • (H (bseq k) - H m)) atTop
        (𝓝 ((1 / (t₁ - m)) • (H t₁ - H m))) :=
      (tendsto_const_nhds.div (htend_b.sub tendsto_const_nhds) (sub_ne_zero.2 hm.2.ne')).smul
        (htend_Hb.sub tendsto_const_nhds)
    exact (tendsto_nhds_unique htend_rhs
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ (hseq k).symm))).symm
  let c : E := (1 / (t₁ - t₀)) • H t₁
  have hH_lin : ∀ m ∈ Ioo t₀ t₁, H m = (m - t₀) • c := by
    intro m hm
    have hm1 : 0 < m - t₀ := sub_pos.2 hm.1
    have hm2 : 0 < t₁ - m := sub_pos.2 hm.2
    have h1 := hfull_lim m hm
    simp only [one_div] at h1
    have h2 : H m = ((m - t₀) / (t₁ - m)) • (H t₁ - H m) :=
      calc
        H m = (m - t₀) • ((m - t₀)⁻¹ • H m) := (smul_inv_smul₀ hm1.ne' (H m)).symm
        _ = (m - t₀) • ((t₁ - m)⁻¹ • (H t₁ - H m)) := by rw [h1]
        _ = ((m - t₀) / (t₁ - m)) • (H t₁ - H m) := by rw [smul_smul, div_eq_mul_inv]
    have h3 : (t₁ - m) • H m = (m - t₀) • (H t₁ - H m) := by
      conv_lhs => rw [h2]
      rw [smul_smul, mul_div_cancel₀ _ hm2.ne']
    have h4 : (t₁ - t₀) • H m = (m - t₀) • H t₁ :=
      calc
        (t₁ - t₀) • H m = ((t₁ - m) + (m - t₀)) • H m := by congr 1; ring
        _ = (t₁ - m) • H m + (m - t₀) • H m := add_smul _ _ _
        _ = (m - t₀) • (H t₁ - H m) + (m - t₀) • H m := by rw [h3]
        _ = (m - t₀) • ((H t₁ - H m) + H m) := (smul_add _ _ _).symm
        _ = (m - t₀) • H t₁ := by rw [sub_add_cancel]
    have h5 : H m = (t₁ - t₀)⁻¹ • ((m - t₀) • H t₁) :=
      (eq_inv_smul_iff₀ (sub_pos.2 ht).ne').2 h4
    rw [h5, smul_comm]
    simp [c, one_div]
  have hh_eq : ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), h t = c := by
    intro t htmem
    have hev : H =ᶠ[𝓝 t] fun m ↦ (m - t₀) • c := by
      filter_upwards [isOpen_Ioo.mem_nhds htmem.1] with m hm
      exact hH_lin m hm
    have hlin_d : HasDerivAt (fun m : ℝ ↦ (m - t₀) • c) c t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).smul_const c
    exact (hH_deriv t htmem).unique (hlin_d.congr_of_eventuallyEq hev)
  refine ⟨c, hh_eq, ?_, ?_⟩
  · have htend_ev : h =ᶠ[𝓝[>] t₀] fun _ ↦ c := by
      let S₀ := τ.filter (t₀ < ·)
      let b₀ := if hne : S₀.Nonempty then min t₁ (S₀.min' hne) else t₁
      have hb₀_gt : t₀ < b₀ := by
        dsimp [b₀]
        split_ifs with hne
        · exact lt_min ht (Finset.mem_filter.1 (S₀.min'_mem hne)).2
        · exact ht
      have hb₀_le : b₀ ≤ t₁ := by
        dsimp [b₀]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      have hmem_nhds : Ioo t₀ b₀ ∈ 𝓝[>] t₀ :=
        mem_nhdsWithin.2 ⟨Iio b₀, isOpen_Iio, hb₀_gt, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
      filter_upwards [hmem_nhds] with s hs
      have hs_not : s ∉ (τ : Set ℝ) := by
        intro hmem
        have hsS : s ∈ S₀ := Finset.mem_filter.2 ⟨hmem, hs.1⟩
        have hne : S₀.Nonempty := ⟨s, hsS⟩
        have hle : b₀ ≤ s := by
          simp only [b₀, hne, ↓reduceDIte]
          exact (min_le_right t₁ _).trans (S₀.min'_le s hsS)
        linarith [hs.2]
      exact hh_eq s ⟨⟨hs.1, hs.2.trans_le hb₀_le⟩, hs_not⟩
    exact tendsto_const_nhds.congr' htend_ev.symm
  · have htend_ev : h =ᶠ[𝓝[<] t₁] fun _ ↦ c := by
      let S₁ := τ.filter (· < t₁)
      let a₁ := if hne : S₁.Nonempty then max t₀ (S₁.max' hne) else t₀
      have ha₁_lt : a₁ < t₁ := by
        dsimp [a₁]
        split_ifs with hne
        · exact max_lt ht (Finset.mem_filter.1 (S₁.max'_mem hne)).2
        · exact ht
      have ht₀_le : t₀ ≤ a₁ := by
        dsimp [a₁]
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      have hmem_nhds : Ioo a₁ t₁ ∈ 𝓝[<] t₁ :=
        mem_nhdsWithin.2 ⟨Ioi a₁, isOpen_Ioi, ha₁_lt, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
      filter_upwards [hmem_nhds] with s hs
      have hs_not : s ∉ (τ : Set ℝ) := by
        intro hmem
        have hsS : s ∈ S₁ := Finset.mem_filter.2 ⟨hmem, hs.2⟩
        have hne : S₁.Nonempty := ⟨s, hsS⟩
        have hle : s ≤ a₁ := by
          simp only [a₁, hne, ↓reduceDIte]
          exact (S₁.le_max' s hsS).trans (le_max_right t₀ _)
        linarith [hs.1]
      exact hh_eq s ⟨⟨ht₀_le.trans_lt hs.1, hs.2⟩, hs_not⟩
    exact tendsto_const_nhds.congr' htend_ev.symm

/-- Integral Euler--Lagrange equation for any weak local minimum `xbar` of a `C¹` variational
problem, certifying a finite interior corner set `τ ⊂ (t₀, t₁)` outside which `xbar` is
differentiable with continuous derivative and including one-sided endpoint limits at `t₀⁺` and
`t₁⁻`. -/
theorem exists_const_integral_euler_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar) :
    ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
      (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t) ∧
      ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) ∧
      ∃ c : E,
        (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ),
          gradY L t (xbar t) (deriv xbar t) -
            ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν) = c) ∧
        Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t) -
          ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν)) (𝓝[>] t₀) (𝓝 c) ∧
        Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t) -
          ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν)) (𝓝[<] t₁) (𝓝 c) := by
  obtain ⟨τ, hτsub, _, hdiff, hcont⟩ := hxbar.1.1.exists_corners ht
  obtain ⟨c, hc, ht0, ht1⟩ :=
    exists_const_integral_euler ht hL (isExtremal_of_isWeakLocalMin ht hL hxbar) hcont
  exact ⟨τ, hτsub, hdiff, hcont, c, hc, ht0, ht1⟩

/-- Any admissible trajectory `xbar` satisfying the Euler--Lagrange equation in integral form away
from a finite set `τ` is an extremal of the variational problem. -/
theorem isExtremal_of_exists_const_integral_euler {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar)
    {τ : Finset ℝ}
    (hc : ∃ c : E, ∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ),
      gradY L t (xbar t) (deriv xbar t) -
        ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν) = c) :
    IsExtremal L t₀ t₁ x₀ x₁ xbar := by
  obtain ⟨c, hc_eq⟩ := hc
  refine ⟨hxbar, fun dx hdx ↦ ?_⟩
  obtain ⟨τ₁, -, _, _, hcont_xbar⟩ := hxbar.1.exists_corners ht
  obtain ⟨τ₂, -, _, hdiff_dx, hcont_dx⟩ := hdx.1.exists_corners ht
  let τall : Finset ℝ := τ ∪ τ₁ ∪ τ₂
  let lx : ℝ → E := fun t ↦ gradX L t (xbar t) (deriv xbar t)
  let ly : ℝ → E := fun t ↦ gradY L t (xbar t) (deriv xbar t)
  have hcont_xbar_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.1.continuousOn
  have hcont_dx_icc : ContinuousOn dx (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hdx.1.continuousOn
  have hsub₁ : Ioo t₀ t₁ \ (τ₁ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hlx_cont₁ : ContinuousOn lx (Ioo t₀ t₁ \ (τ₁ : Set ℝ)) :=
    hL.2.1.comp (continuousOn_id.prodMk ((hcont_xbar_icc.mono hsub₁).prodMk hcont_xbar))
      fun t ht' ↦ ⟨hsub₁ ht', mem_univ _⟩
  have hint_lx : IntervalIntegrable lx volume t₀ t₁ :=
    intervalIntegrable_of_bounded_continuousOn_sdiff ht τ₁
      (isBounded_along_piecewiseSmooth ht hL.2.1 hxbar.1) hlx_cont₁
  have hint_lx_icc : IntegrableOn lx (Icc t₀ t₁) volume := by
    rw [← Ioc_union_left ht.le]
    exact hint_lx.1.union (integrableOn_singleton (hx := by rw [Real.volume_singleton]; simp))
  let P : ℝ → E := fun t ↦ c + ∫ ν in t₀..t, lx ν
  have hF_cont : ContinuousOn (fun t ↦ ∫ ν in t₀..t, lx ν) (Icc t₀ t₁) :=
    (intervalIntegral.continuousOn_primitive hint_lx_icc).congr
      fun t ht' ↦ intervalIntegral.integral_of_le ht'.1
  have hP_cont : ContinuousOn P (Icc t₀ t₁) := continuousOn_const.add hF_cont
  have hopen_sdiff₁ : IsOpen (Ioo t₀ t₁ \ (τ₁ : Set ℝ)) :=
    isOpen_Ioo.sdiff τ₁.finite_toSet.isClosed
  have hP_deriv : ∀ t ∈ Ioo t₀ t₁ \ (τ₁ : Set ℝ), HasDerivAt P (lx t) t := by
    intro t htmem
    have hcat : ContinuousAt lx t := hlx_cont₁.continuousAt (hopen_sdiff₁.mem_nhds htmem)
    have hmeas : StronglyMeasurableAtFilter lx (𝓝 t) :=
      ⟨Ioo t₀ t₁ \ (τ₁ : Set ℝ), hopen_sdiff₁.mem_nhds htmem,
        hlx_cont₁.aestronglyMeasurable hopen_sdiff₁.measurableSet⟩
    have hint_t : IntervalIntegrable lx volume t₀ t :=
      hint_lx.mono_set (by
        rw [uIcc_of_le htmem.1.1.le, uIcc_of_le ht.le]
        exact Icc_subset_Icc_right htmem.1.2.le)
    simpa [P] using (intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcat).const_add c
  let g : ℝ → ℝ := fun s ↦ ⟪lx s, dx s⟫_ℝ + ⟪P s, deriv dx s⟫_ℝ
  have hint_Pdx : IntervalIntegrable (fun s ↦ ⟪P s, deriv dx s⟫_ℝ) volume t₀ t₁ := by
    have hcont_Pdx : ContinuousOn (fun s ↦ ⟪P s, deriv dx s⟫_ℝ) (Ioo t₀ t₁ \ (τ₂ : Set ℝ)) :=
      (hP_cont.mono (sdiff_subset.trans Ioo_subset_Icc_self)).inner hcont_dx
    have hbdd_Pdx : Bornology.IsBounded ((fun s ↦ ⟪P s, deriv dx s⟫_ℝ) '' Icc t₀ t₁) := by
      obtain ⟨MP, hMPpos, hMP⟩ :=
        (isCompact_Icc.image_of_continuousOn hP_cont).isBounded.exists_pos_norm_le
      obtain ⟨Mdx, _, hMdx⟩ :=
        (uIcc_of_le ht.le ▸ hdx.1.isBounded_image_deriv).exists_pos_norm_le
      refine isBounded_iff_forall_norm_le.2 ⟨MP * Mdx, ?_⟩
      rintro _ ⟨s, hsIcc, rfl⟩
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hMP _ (mem_image_of_mem P hsIcc))
        (hMdx _ (mem_image_of_mem (deriv dx) hsIcc)) (norm_nonneg _) hMPpos.le)
    exact intervalIntegrable_of_bounded_continuousOn_sdiff ht τ₂ hbdd_Pdx hcont_Pdx
  have hint_lxdx : IntervalIntegrable (fun s ↦ ⟪lx s, dx s⟫_ℝ) volume t₀ t₁ := by
    have hcont_lxdx : ContinuousOn (fun s ↦ ⟪lx s, dx s⟫_ℝ) (Ioo t₀ t₁ \ (τ₁ : Set ℝ)) :=
      hlx_cont₁.inner (hcont_dx_icc.mono hsub₁)
    have hbdd_lxdx : Bornology.IsBounded ((fun s ↦ ⟪lx s, dx s⟫_ℝ) '' Icc t₀ t₁) := by
      obtain ⟨ML, hMLpos, hML⟩ :=
        (isBounded_along_piecewiseSmooth ht hL.2.1 hxbar.1).exists_pos_norm_le
      obtain ⟨Mdx, _, hMdx⟩ :=
        (isCompact_Icc.image_of_continuousOn hcont_dx_icc).isBounded.exists_pos_norm_le
      refine isBounded_iff_forall_norm_le.2 ⟨ML * Mdx, ?_⟩
      rintro _ ⟨s, hsIcc, rfl⟩
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hML _ (mem_image_of_mem lx hsIcc))
        (hMdx _ (mem_image_of_mem dx hsIcc)) (norm_nonneg _) hMLpos.le)
    exact intervalIntegrable_of_bounded_continuousOn_sdiff ht τ₁ hbdd_lxdx hcont_lxdx
  have hint_g : IntervalIntegrable g volume t₀ t₁ := hint_lxdx.add hint_Pdx
  have hcont_Pinner : ContinuousOn (fun s ↦ ⟪P s, dx s⟫_ℝ) (Icc t₀ t₁) :=
    hP_cont.inner hcont_dx_icc
  have hderiv_Pinner : ∀ s ∈ Ioo t₀ t₁ \ (τall : Set ℝ),
      HasDerivAt (fun u ↦ ⟪P u, dx u⟫_ℝ) (g s) s := by
    intro s hs
    have hs₁ : s ∈ Ioo t₀ t₁ \ (τ₁ : Set ℝ) :=
      ⟨hs.1, fun h ↦ hs.2 (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h)))⟩
    have hs₂ : s ∈ Ioo t₀ t₁ \ (τ₂ : Set ℝ) :=
      ⟨hs.1, fun h ↦ hs.2 (Finset.mem_coe.2 (Finset.mem_union_right _ h))⟩
    exact ((hP_deriv s hs₁).inner ℝ (hdiff_dx s hs₂).hasDerivAt).congr_deriv (add_comm _ _)
  have hibp : ∫ s in t₀..t₁, g s = ⟪P t₁, dx t₁⟫_ℝ - ⟪P t₀, dx t₀⟫_ℝ := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := τall)
      (Q := fun u w ↦ ∫ s in u..w, g s = ⟪P w, dx w⟫_ℝ - ⟪P u, dx u⟫_ℝ)
      (fun u w huw huv hdisj ↦ ?_) (fun u m w hum hmw huv h₁ h₂ ↦ ?_) ht.le Subset.rfl
    · rcases eq_or_lt_of_le huw with rfl | _
      · simp
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huw (hcont_Pinner.mono huv)
        (fun s hs ↦ hderiv_Pinner s ⟨⟨(huv (left_mem_Icc.2 huw)).1.trans_lt hs.1,
          hs.2.trans_le (huv (right_mem_Icc.2 huw)).2⟩,
          fun hmem ↦ Set.disjoint_left.1 hdisj (Finset.mem_coe.1 hmem) hs⟩)
        (hint_g.mono_set (by rw [uIcc_of_le huw, uIcc_of_le ht.le]; exact huv))
    · have hint1 : IntervalIntegrable g volume u m :=
        hint_g.mono_set
          (by rw [uIcc_of_le hum, uIcc_of_le ht.le]; exact (Icc_subset_Icc_right hmw).trans huv)
      have hint2 : IntervalIntegrable g volume m w :=
        hint_g.mono_set
          (by rw [uIcc_of_le hmw, uIcc_of_le ht.le]; exact (Icc_subset_Icc_left hum).trans huv)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h₁, h₂]
      abel
  have hcongr : firstVariation L t₀ t₁ xbar dx = ∫ s in t₀..t₁, g s := by
    rw [firstVariation_def]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.le]
    filter_upwards [(τ ∪ {t₁} : Finset ℝ).finite_toSet.countable.ae_notMem volume] with s hs hsIoc
    simp only [Finset.coe_union, Finset.coe_singleton, mem_union, mem_singleton_iff, not_or] at hs
    have hs_mem : s ∈ Ioo t₀ t₁ \ (τ : Set ℝ) := ⟨⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hs.2⟩, hs.1⟩
    have hly_eq : ly s = P s := eq_add_of_sub_eq (hc_eq s hs_mem)
    dsimp [g, lx, ly] at hly_eq ⊢
    rw [hly_eq]
  rw [hcongr, hibp, hdx.left_eq, hdx.right_eq]
  simp

/-- Equivalence between vanishing of the first variation (`IsExtremal`) and the Euler--Lagrange
equation in integral form away from a finite interior corner set `τ ⊂ (t₀, t₁)`. -/
theorem isExtremal_iff_exists_const_integral_euler {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsAdmissible t₀ t₁ x₀ x₁ xbar) :
    IsExtremal L t₀ t₁ x₀ x₁ xbar ↔
      ∃ τ : Finset ℝ, (τ : Set ℝ) ⊆ Ioo t₀ t₁ ∧
        (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ), DifferentiableAt ℝ xbar t) ∧
        ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ)) ∧
        ∃ c : E,
          (∀ t ∈ Ioo t₀ t₁ \ (τ : Set ℝ),
            gradY L t (xbar t) (deriv xbar t) -
              ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν) = c) ∧
          Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t) -
            ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν)) (𝓝[>] t₀) (𝓝 c) ∧
          Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t) -
            ∫ ν in t₀..t, gradX L ν (xbar ν) (deriv xbar ν)) (𝓝[<] t₁) (𝓝 c) := by
  constructor
  · intro hext
    obtain ⟨τ, hτsub, _, hdiff, hcont⟩ := hxbar.1.exists_corners ht
    obtain ⟨c, hc, ht0, ht1⟩ := exists_const_integral_euler ht hL hext hcont
    exact ⟨τ, hτsub, hdiff, hcont, c, hc, ht0, ht1⟩
  · rintro ⟨τ, _, _, _, c, hc, _, _⟩
    exact isExtremal_of_exists_const_integral_euler ht hL hxbar ⟨c, hc⟩

/-- First Weierstrass--Erdmann corner condition: at every corner point `τ₀ ∈ (τ : Set ℝ)` of an
admissible extremal `xbar`, the canonical momentum `gradY L t (xbar t) (deriv xbar t)` has equal
finite left and right limits at `τ₀`. -/
theorem weierstrassErdmann_momentum_of_isExtremal {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsExtremal L t₀ t₁ x₀ x₁ xbar)
    {τ : Finset ℝ} (hτsub : (τ : Set ℝ) ⊆ Ioo t₀ t₁)
    (hcont : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ))) :
    ∀ τ₀ ∈ (τ : Set ℝ), ∃ p : E,
      Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t)) (𝓝[<] τ₀) (𝓝 p) ∧
      Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t)) (𝓝[>] τ₀) (𝓝 p) := by
  obtain ⟨c, hc, -⟩ := exists_const_integral_euler ht hL hxbar hcont
  let lx : ℝ → E := fun t ↦ gradX L t (xbar t) (deriv xbar t)
  have hcont_xbar_icc : ContinuousOn xbar (Icc t₀ t₁) := uIcc_of_le ht.le ▸ hxbar.1.1.continuousOn
  have hsub_icc : Ioo t₀ t₁ \ (τ : Set ℝ) ⊆ Icc t₀ t₁ := sdiff_subset.trans Ioo_subset_Icc_self
  have hlx_cont : ContinuousOn lx (Ioo t₀ t₁ \ (τ : Set ℝ)) :=
    hL.2.1.comp (continuousOn_id.prodMk ((hcont_xbar_icc.mono hsub_icc).prodMk hcont))
      fun t ht' ↦ ⟨hsub_icc ht', mem_univ _⟩
  have hint_lx : IntervalIntegrable lx volume t₀ t₁ :=
    intervalIntegrable_of_bounded_continuousOn_sdiff ht τ
      (isBounded_along_piecewiseSmooth ht hL.2.1 hxbar.1.1) hlx_cont
  have hint_lx_icc : IntegrableOn lx (Icc t₀ t₁) volume := by
    rw [← Ioc_union_left ht.le]
    exact hint_lx.1.union (integrableOn_singleton (hx := by rw [Real.volume_singleton]; simp))
  have hF_cont : ContinuousOn (fun t ↦ ∫ ν in t₀..t, lx ν) (Icc t₀ t₁) :=
    (intervalIntegral.continuousOn_primitive hint_lx_icc).congr
      fun t ht' ↦ intervalIntegral.integral_of_le ht'.1
  intro τ₀ hτ₀
  have hτ₀_ioo : τ₀ ∈ Ioo t₀ t₁ := hτsub hτ₀
  let p : E := c + ∫ ν in t₀..τ₀, lx ν
  have hF_cat : ContinuousAt (fun t ↦ c + ∫ ν in t₀..t, lx ν) τ₀ :=
    continuousAt_const.add
      ((hF_cont.continuousWithinAt (Ioo_subset_Icc_self hτ₀_ioo)).continuousAt
        (Icc_mem_nhds hτ₀_ioo.1 hτ₀_ioo.2))
  have hopen_u : IsOpen (Ioo t₀ t₁ \ ((τ.erase τ₀ : Finset ℝ) : Set ℝ)) :=
    isOpen_Ioo.sdiff (τ.erase τ₀).finite_toSet.isClosed
  have hτ₀_u : τ₀ ∈ Ioo t₀ t₁ \ ((τ.erase τ₀ : Finset ℝ) : Set ℝ) :=
    ⟨hτ₀_ioo, by simp⟩
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.1 hopen_u τ₀ hτ₀_u
  refine ⟨p, ?_, ?_⟩
  · have hev : (fun t ↦ gradY L t (xbar t) (deriv xbar t)) =ᶠ[𝓝[<] τ₀]
        fun t ↦ c + ∫ ν in t₀..t, lx ν := by
      have hmem : Ioo (τ₀ - r) τ₀ ∈ 𝓝[<] τ₀ :=
        mem_nhdsWithin.2
          ⟨Ioi (τ₀ - r), isOpen_Ioi, sub_lt_self τ₀ hrpos, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
      filter_upwards [hmem] with s hs
      have hs_ball : s ∈ Metric.ball τ₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hs.2)]
        linarith [hs.1]
      have hs_u := hrball hs_ball
      have hs_not : s ∉ (τ : Set ℝ) := fun hmem' ↦
        hs_u.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hs.2.ne, hmem'⟩))
      exact eq_add_of_sub_eq (hc s ⟨hs_u.1, hs_not⟩)
    exact (hF_cat.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hev : (fun t ↦ gradY L t (xbar t) (deriv xbar t)) =ᶠ[𝓝[>] τ₀]
        fun t ↦ c + ∫ ν in t₀..t, lx ν := by
      have hmem : Ioo τ₀ (τ₀ + r) ∈ 𝓝[>] τ₀ :=
        mem_nhdsWithin.2
          ⟨Iio (τ₀ + r), isOpen_Iio, lt_add_of_pos_right τ₀ hrpos, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
      filter_upwards [hmem] with s hs
      have hs_ball : s ∈ Metric.ball τ₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
        linarith [hs.2]
      have hs_u := hrball hs_ball
      have hs_not : s ∉ (τ : Set ℝ) := fun hmem' ↦
        hs_u.2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hs.1.ne', hmem'⟩))
      exact eq_add_of_sub_eq (hc s ⟨hs_u.1, hs_not⟩)
    exact (hF_cat.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- First Weierstrass--Erdmann momentum corner condition for any weak local minimum `xbar` of a
`C¹` variational problem. -/
theorem weierstrassErdmann_momentum_of_isWeakLocalMin {L : ℝ → E → E → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hL : IsIntegrandC1On L t₀ t₁)
    {x₀ x₁ : E} {xbar : ℝ → E} (hxbar : IsWeakLocalMin L t₀ t₁ x₀ x₁ xbar)
    {τ : Finset ℝ} (hτsub : (τ : Set ℝ) ⊆ Ioo t₀ t₁)
    (hcont : ContinuousOn (deriv xbar) (Ioo t₀ t₁ \ (τ : Set ℝ))) :
    ∀ τ₀ ∈ (τ : Set ℝ), ∃ p : E,
      Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t)) (𝓝[<] τ₀) (𝓝 p) ∧
      Tendsto (fun t ↦ gradY L t (xbar t) (deriv xbar t)) (𝓝[>] τ₀) (𝓝 p) :=
  weierstrassErdmann_momentum_of_isExtremal ht hL
    (isExtremal_of_isWeakLocalMin ht hL hxbar) hτsub hcont

end FirstOrderNecessaryConditions

end Papers.arxiv_2512_21918

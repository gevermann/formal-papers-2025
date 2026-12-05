/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonautonomous Banach-Space ODE Theory (Local Existence, Uniqueness, Maximality, Blow-Up)

This module proves the standard Banach-space nonautonomous ordinary differential equation package
(Deimling 1977, cited in Proposition 2.3 `\label{prop:local}` of `arXiv:2506.04498v3`):
- local existence via Picard-Lindelöf (`Mathlib.Analysis.ODE.ExistUnique`);
- uniqueness via Grönwall's inequality (`Mathlib.Analysis.ODE.Gronwall`);
- existence and uniqueness of a maximal solution on `[0, T^*)` with the blow-up alternative
  (`limsup_{t → (T^*)^-} ‖u(t)‖ = ∞` whenever `T^* < ∞`);
- $C^1([0, T))$ extension helper for weak-solution regularity.

All results are proved in `namespace Papers.arxiv_2506_04498` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04498.IsBanachODESolOn`
- `Papers.arxiv_2506_04498.isBanachODESolOn_def`
- `Papers.arxiv_2506_04498.banachODE_unique_on`
- `Papers.arxiv_2506_04498.banachODE_local_exists`
- `Papers.arxiv_2506_04498.banachODE_exists_maximal`
- `Papers.arxiv_2506_04498.banachODE_c1_ext`
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-- A curve `u : ℝ → E` is a solution on `[0, T]` (`0 < T`) to the Banach-space Cauchy problem
$u'(t) = G(t, u(t))$, $u(0) = x_0$. -/
def IsBanachODESolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E → E) (x₀ : E) (u : ℝ → E) (T : ℝ) : Prop :=
  0 < T ∧ u 0 = x₀ ∧ ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt u (G t (u t)) (Icc 0 T) t

/-- Definitional unfolding of `IsBanachODESolOn`. -/
theorem isBanachODESolOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E → E) (x₀ : E) (u : ℝ → E) (T : ℝ) :
    IsBanachODESolOn G x₀ u T =
      (0 < T ∧ u 0 = x₀ ∧ ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt u (G t (u t)) (Icc 0 T) t) := by rfl

private lemma continuousOn_uncurry_of_lipschitz
    {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → E → E}
    (hG_cont : ∀ v : E, ContinuousOn (fun t ↦ G t v) (Ici 0))
    (hG_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ≥ 0, LipschitzOnWith K (G t) (closedBall 0 R))
    {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (uncurry G) (Ici 0 ×ˢ closedBall 0 R) := by
  obtain ⟨K, hK⟩ := hG_lip R hR
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry G) K
    (fun t ht ↦ hK t ht) (fun v _ ↦ hG_cont v)

private lemma continuousOn_comp_Icc
    {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → E → E}
    (hG_cont : ∀ v : E, ContinuousOn (fun t ↦ G t v) (Ici 0))
    (hG_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ≥ 0, LipschitzOnWith K (G t) (closedBall 0 R))
    {u : ℝ → E} {a b : ℝ} (ha : 0 ≤ a) (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t ↦ G t (u t)) (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨R, hR_sub⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp
      (isCompact_Icc.image_of_continuousOn hu).isBounded
    set R' : ℝ := max R 0
    have hR' : 0 ≤ R' := le_max_right R 0
    have h_uncurry := continuousOn_uncurry_of_lipschitz hG_cont hG_lip hR'
    have h_maps : MapsTo (fun t ↦ (t, u t)) (Icc a b) (Ici 0 ×ˢ closedBall 0 R') := by
      intro t ht
      refine ⟨ha.trans ht.1, closedBall_subset_closedBall (le_max_left R 0) ?_⟩
      exact hR_sub (mem_image_of_mem u ht)
    exact h_uncurry.comp (continuousOn_id.prodMk hu) h_maps
  · rw [Icc_eq_empty hab]
    exact continuousOn_empty _

private lemma hasDerivWithinAt_Icc_to_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {u' : E} {a b t : ℝ} (ha : a ≤ t) (hb : t < b)
    (h : HasDerivWithinAt u u' (Icc a b) t) :
    HasDerivWithinAt u u' (Ici t) t := by
  refine h.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hb, ?_⟩)
  intro s hs
  exact ⟨ha.trans hs.2, hs.1.le⟩

private lemma hasDerivWithinAt_Icc_to_Iic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {u' : E} {a b t : ℝ} (ha : a < t) (hb : t ≤ b)
    (h : HasDerivWithinAt u u' (Icc a b) t) :
    HasDerivWithinAt u u' (Iic t) t := by
  refine h.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, ha, ?_⟩)
  intro s hs
  exact ⟨hs.1.le, hs.2.trans hb⟩

/-- Uniqueness of Banach-space ODE solutions on `[0, min T₁ T₂]`, proved via Grönwall's
inequality (`dist_le_of_trajectories_ODE_of_mem`). -/
theorem banachODE_unique_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E}
    (hG_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ≥ 0, LipschitzOnWith K (G t) (closedBall 0 R))
    {x₀ : E} {u₁ u₂ : ℝ → E} {T₁ T₂ : ℝ}
    (hu₁ : IsBanachODESolOn G x₀ u₁ T₁) (hu₂ : IsBanachODESolOn G x₀ u₂ T₂) :
    ∀ t ∈ Icc 0 (min T₁ T₂), u₁ t = u₂ t := by
  rcases hu₁ with ⟨hT₁, h1_0, h1_cont, h1_deriv⟩
  rcases hu₂ with ⟨hT₂, h2_0, h2_cont, h2_deriv⟩
  set T : ℝ := min T₁ T₂
  have h1_sub : Icc 0 T ⊆ Icc 0 T₁ := Icc_subset_Icc_right (min_le_left _ _)
  have h2_sub : Icc 0 T ⊆ Icc 0 T₂ := Icc_subset_Icc_right (min_le_right _ _)
  have h1_cT : ContinuousOn u₁ (Icc 0 T) := h1_cont.mono h1_sub
  have h2_cT : ContinuousOn u₂ (Icc 0 T) := h2_cont.mono h2_sub
  obtain ⟨R, hR_sub⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp
    ((isCompact_Icc.image_of_continuousOn h1_cT).isBounded.union
      (isCompact_Icc.image_of_continuousOn h2_cT).isBounded)
  set R' : ℝ := max R 0
  obtain ⟨K, hK⟩ := hG_lip R' (le_max_right R 0)
  have hmem₁ : ∀ t ∈ Ico 0 T, u₁ t ∈ closedBall (0 : E) R' := fun t ht ↦
    closedBall_subset_closedBall (le_max_left R 0)
      (hR_sub (Or.inl (mem_image_of_mem u₁ (Ico_subset_Icc_self ht))))
  have hmem₂ : ∀ t ∈ Ico 0 T, u₂ t ∈ closedBall (0 : E) R' := fun t ht ↦
    closedBall_subset_closedBall (le_max_left R 0)
      (hR_sub (Or.inr (mem_image_of_mem u₂ (Ico_subset_Icc_self ht))))
  have h1_r : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₁ (G t (u₁ t)) (Ici t) t := fun t ht ↦
    hasDerivWithinAt_Icc_to_Ici ht.1 (ht.2.trans_le (min_le_left _ _))
      (h1_deriv t (h1_sub (Ico_subset_Icc_self ht)))
  have h2_r : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₂ (G t (u₂ t)) (Ici t) t := fun t ht ↦
    hasDerivWithinAt_Icc_to_Ici ht.1 (ht.2.trans_le (min_le_right _ _))
      (h2_deriv t (h2_sub (Ico_subset_Icc_self ht)))
  have h_dist := dist_le_of_trajectories_ODE_of_mem
    (fun t ht ↦ hK t ht.1) h1_cT h1_r hmem₁ h2_cT h2_r hmem₂
    (by rw [h1_0, h2_0, dist_self])
  intro t ht
  have ht_le := h_dist t ht
  rw [zero_mul] at ht_le
  exact dist_le_zero.mp ht_le

/-- Local existence of a solution to $u'(t) = G(t, u(t))$, $u(t_0) = x_0$ on $[t_0, t_0 + \delta]$
with $\delta > 0$, proved via `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`. -/
theorem banachODE_local_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℝ → E → E}
    (hG_cont : ∀ v : E, ContinuousOn (fun t ↦ G t v) (Ici 0))
    (hG_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ≥ 0, LipschitzOnWith K (G t) (closedBall 0 R))
    (hG_bdd : ∀ R : ℝ, 0 ≤ R →
      ∃ M : ℝ≥0, ∀ t ≥ 0, ∀ v ∈ closedBall 0 R, ‖G t v‖ ≤ M)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : E) :
    ∃ (δ : ℝ) (u : ℝ → E), 0 < δ ∧ u t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivWithinAt u (G t (u t)) (Icc t₀ (t₀ + δ)) t := by
  set R : ℝ := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨K, hK⟩ := hG_lip R hR
  obtain ⟨M, hM⟩ := hG_bdd R hR
  set δ : ℝ := 1 / ((M : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hball : closedBall x₀ ((1 : ℝ≥0) : ℝ) ⊆ closedBall (0 : E) R := by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hv
    calc ‖v‖ = ‖(v - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := by linarith [show (1 : ℝ≥0) = (1 : ℝ) by rfl]
      _ = R := by ring
  have hpl : IsPicardLindelof G (tmin := t₀) (tmax := t₀ + δ)
      ⟨t₀, le_rfl, by linarith⟩ x₀ 1 0 M K :=
    { lipschitzOnWith := fun t ht ↦ (hK t (ht₀.trans ht.1)).mono hball
      continuousOn := fun v _ ↦ (hG_cont v).mono (fun _ ht ↦ ht₀.trans ht.1)
      norm_le := fun t ht v hv ↦ hM t (ht₀.trans ht.1) v (hball hv)
      mul_max_le := by
        simp only [add_sub_cancel_left, sub_self, max_eq_left hδ.le]
        dsimp only [δ]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one_div]
        rw [div_le_one (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
        linarith }
  obtain ⟨u, hu0, hu_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨δ, u, hδ, hu0, hu_deriv⟩

private lemma banachODE_glue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℝ → E → E}
    (hG_cont : ∀ v : E, ContinuousOn (fun t ↦ G t v) (Ici 0))
    (hG_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ≥ 0, LipschitzOnWith K (G t) (closedBall 0 R))
    (hG_bdd : ∀ R : ℝ, 0 ≤ R →
      ∃ M : ℝ≥0, ∀ t ≥ 0, ∀ v ∈ closedBall 0 R, ‖G t v‖ ≤ M)
    {x₀ : E} {v : ℝ → E} {T' : ℝ}
    (hv : IsBanachODESolOn G x₀ v T') :
    ∃ (δ : ℝ) (w : ℝ → E), 0 < δ ∧
      IsBanachODESolOn G x₀ w (T' + δ) ∧ EqOn w v (Icc 0 T') := by
  rcases hv with ⟨hT', hv0, _, hv_deriv⟩
  obtain ⟨δ, wLoc, hδ, hw0, hw_deriv⟩ :=
    banachODE_local_exists hG_cont hG_lip hG_bdd hT'.le (v T')
  let w : ℝ → E := fun t ↦ if t ≤ T' then v t else wLoc t
  have hw_eq_left : EqOn w v (Iic T') := fun _ ht ↦ ite_eq_left ht
  have hw_eq_right : EqOn w wLoc (Ici T') := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [w, hw0]
    · simp [w, not_le.mpr hlt]
  have hw_deriv_all : ∀ t ∈ Icc 0 (T' + δ),
      HasDerivWithinAt w (G t (w t)) (Icc 0 (T' + δ)) t := by
    intro t ht
    rcases lt_trichotomy t T' with hlt | heq | hgt
    · have hmem : Icc 0 T' ∈ 𝓝[Icc 0 (T' + δ)] t :=
        mem_nhdsWithin.mpr ⟨Iio T', isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
      have h_ev : w =ᶠ[𝓝 t] v :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left (le_of_lt hs)
      have hdv := (hv_deriv t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
      have hwt : w t = v t := ite_eq_left hlt.le
      rw [hwt]
      exact hdv.congr_of_eventuallyEq (h_ev.filter_mono nhdsWithin_le_nhds) hwt
    · subst heq
      have hleft : HasDerivWithinAt w (G t (w t)) (Iic t) t := by
        have hv_l := hasDerivWithinAt_Icc_to_Iic hT' le_rfl (hv_deriv t ⟨hT'.le, le_rfl⟩)
        have hwt : w t = v t := ite_eq_left le_rfl
        rw [hwt]
        exact hv_l.congr hw_eq_left hwt
      have hright : HasDerivWithinAt w (G t (w t)) (Ici t) t := by
        have hw_r := hasDerivWithinAt_Icc_to_Ici le_rfl (by linarith : t < t + δ)
          (hw_deriv t ⟨le_rfl, by linarith⟩)
        have hwt : w t = wLoc t := by simp [w, hw0]
        rw [hwt]
        exact hw_r.congr hw_eq_right hwt
      have huniv : HasDerivWithinAt w (G t (w t)) univ t := by
        simpa only [Iic_union_Ici] using hleft.union hright
      exact huniv.mono (subset_univ _)
    · have hmem : Icc T' (T' + δ) ∈ 𝓝[Icc 0 (T' + δ)] t :=
        mem_nhdsWithin.mpr ⟨Ioi T', isOpen_Ioi, hgt, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
      have h_ev : w =ᶠ[𝓝 t] wLoc :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ ite_eq_right (not_le.mpr hs)
      have hdw := (hw_deriv t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
      have hwt : w t = wLoc t := ite_eq_right (not_le.mpr hgt)
      rw [hwt]
      exact hdw.congr_of_eventuallyEq (h_ev.filter_mono nhdsWithin_le_nhds) hwt
  refine ⟨δ, w, hδ, ⟨by linarith, ?_, ?_, hw_deriv_all⟩, fun _ ht ↦ ite_eq_left ht.2⟩
  · simp [w, hT'.le, hv0]
  · exact HasDerivWithinAt.continuousOn hw_deriv_all

private lemma cauchy_of_lipschitz_Ico
    {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {T₀ : ℝ} {M : ℝ≥0} (hT₀ : 0 < T₀)
    (hlip : ∀ a b : ℝ, a ∈ Ico 0 T₀ → b ∈ Ico 0 T₀ → ‖u b - u a‖ ≤ (M : ℝ) * ‖b - a‖) :
    Cauchy (Filter.map u (𝓝[<] T₀)) := by
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  set δ : ℝ := min (T₀ / 2) (ε / ((M : ℝ) + 1))
  have hδ : 0 < δ := lt_min (half_pos hT₀) (by positivity)
  have hs_mem : Ico (max 0 (T₀ - δ)) T₀ ∈ 𝓝[<] T₀ := by
    refine mem_nhdsWithin.mpr ⟨Ioi (max 0 (T₀ - δ)), isOpen_Ioi, ?_, ?_⟩
    · exact max_lt hT₀ (by linarith)
    · intro t ht
      exact ⟨ht.1.le, ht.2⟩
  refine ⟨u '' Ico (max 0 (T₀ - δ)) T₀, Filter.image_mem_map hs_mem, ?_⟩
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
  have ha0 : a ∈ Ico 0 T₀ := ⟨(le_max_left 0 _).trans ha.1, ha.2⟩
  have hb0 : b ∈ Ico 0 T₀ := ⟨(le_max_left 0 _).trans hb.1, hb.2⟩
  have hba : ‖b - a‖ < δ := by
    rw [Real.norm_eq_abs, abs_sub_lt_iff]
    have ha' : T₀ - δ ≤ a := (le_max_right 0 _).trans ha.1
    have hb' : T₀ - δ ≤ b := (le_max_right 0 _).trans hb.1
    constructor <;> linarith [ha.2, hb.2]
  calc dist (u a) (u b) = ‖u b - u a‖ := dist_eq_norm_sub' (u a) (u b)
    _ ≤ (M : ℝ) * ‖b - a‖ := hlip a b ha0 hb0
    _ ≤ (M : ℝ) * δ := by gcongr
    _ ≤ (M : ℝ) * (ε / ((M : ℝ) + 1)) := by gcongr; exact min_le_right _ _
    _ = ((M : ℝ) / ((M : ℝ) + 1)) * ε := by ring
    _ < 1 * ε := by
      gcongr
      rw [div_lt_one (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      linarith
    _ = ε := one_mul ε

/-- Existence and uniqueness of a maximal Banach-space ODE solution on $[0, T^*)$ with
$T^* \in (0, \infty]$ and the blow-up alternative (`limsup_{t → (T^*)^-} ‖u(t)‖ = ∞` if
$T^* < \infty$). -/
theorem banachODE_exists_maximal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℝ → E → E}
    (hG_cont : ∀ v : E, ContinuousOn (fun t ↦ G t v) (Ici 0))
    (hG_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ≥ 0, LipschitzOnWith K (G t) (closedBall 0 R))
    (hG_bdd : ∀ R : ℝ, 0 ≤ R →
      ∃ M : ℝ≥0, ∀ t ≥ 0, ∀ v ∈ closedBall 0 R, ‖G t v‖ ≤ M)
    (x₀ : E) :
    ∃ (Tstar : ℝ≥0∞) (u : ℝ → E),
      0 < Tstar ∧
      u 0 = x₀ ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → IsBanachODESolOn G x₀ u T) ∧
      (∀ (T' : ℝ) (v : ℝ → E), IsBanachODESolOn G x₀ v T' →
        ENNReal.ofReal T' < Tstar ∧ ∀ t ∈ Icc 0 T', v t = u t) ∧
      (Tstar < ⊤ →
        Filter.limsup (fun t ↦ (‖u t‖ : EReal))
          (nhdsWithin Tstar.toReal (Iio Tstar.toReal)) = ⊤) := by
  classical
  let S : Set ℝ≥0∞ :=
    {T : ℝ≥0∞ | ∃ T' : ℝ, T = ENNReal.ofReal T' ∧ ∃ v : ℝ → E, IsBanachODESolOn G x₀ v T'}
  let Tstar : ℝ≥0∞ := sSup S
  let P (t : ℝ) : Prop := ∃ (T' : ℝ) (v : ℝ → E), t < T' ∧ IsBanachODESolOn G x₀ v T'
  let u : ℝ → E := fun t ↦
    if h : 0 ≤ t ∧ P t then (Classical.choose (Classical.choose_spec h.2)) t else x₀
  have h_pos : 0 < Tstar := by
    obtain ⟨δ, u₀, hδ, hu₀0, hu₀_deriv⟩ :=
      banachODE_local_exists hG_cont hG_lip hG_bdd le_rfl x₀
    have hu₀_deriv' : ∀ t ∈ Icc 0 δ, HasDerivWithinAt u₀ (G t (u₀ t)) (Icc 0 δ) t := by
      simpa only [zero_add] using hu₀_deriv
    have hu₀_sol : IsBanachODESolOn G x₀ u₀ δ :=
      ⟨hδ, hu₀0, HasDerivWithinAt.continuousOn hu₀_deriv', hu₀_deriv'⟩
    have hmem : ENNReal.ofReal δ ∈ S := ⟨δ, rfl, u₀, hu₀_sol⟩
    exact (ENNReal.ofReal_pos.mpr hδ).trans_le (le_sSup hmem)
  have hu0 : u 0 = x₀ := by
    by_cases h : 0 ≤ (0 : ℝ) ∧ P 0
    · change (if h' : 0 ≤ (0 : ℝ) ∧ P 0 then
        (Classical.choose (Classical.choose_spec h'.2)) 0 else x₀) = x₀
      rw [dite_eq_left h]
      exact (Classical.choose_spec (Classical.choose_spec h.2)).2.2.1
    · change (if h' : 0 ≤ (0 : ℝ) ∧ P 0 then
        (Classical.choose (Classical.choose_spec h'.2)) 0 else x₀) = x₀
      rw [dite_eq_right h]
  have hu_agree : ∀ (T' : ℝ) (v : ℝ → E), IsBanachODESolOn G x₀ v T' →
      ∀ t ∈ Ico 0 T', v t = u t := by
    intro T' v hv t ht
    have hP : 0 ≤ t ∧ P t := ⟨ht.1, T', v, ht.2, hv⟩
    have hu_eq : u t = (Classical.choose (Classical.choose_spec hP.2)) t := dite_eq_left hP
    rw [hu_eq]
    set w := Classical.choose (Classical.choose_spec hP.2)
    have hw := Classical.choose_spec (Classical.choose_spec hP.2)
    exact banachODE_unique_on hG_lip hv hw.2 t ⟨ht.1, le_min ht.2.le hw.1.le⟩
  have h_max : ∀ (T' : ℝ) (v : ℝ → E), IsBanachODESolOn G x₀ v T' →
      ENNReal.ofReal T' < Tstar ∧ ∀ t ∈ Icc 0 T', v t = u t := by
    intro T' v hv
    obtain ⟨δ, w, hδ, hw, h_eq⟩ := banachODE_glue hG_cont hG_lip hG_bdd hv
    have hmem : ENNReal.ofReal (T' + δ) ∈ S := ⟨T' + δ, rfl, w, hw⟩
    refine ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith [hv.1])).mpr
      (by linarith) |>.trans_le (le_sSup hmem), fun t ht ↦ ?_⟩
    rw [← h_eq ht]
    exact hu_agree (T' + δ) w hw t ⟨ht.1, by linarith [ht.2]⟩
  have hu_sol : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → IsBanachODESolOn G x₀ u T := by
    intro T hT hlt
    obtain ⟨s, ⟨T', rfl, v, hv⟩, hTs⟩ := lt_sSup_iff.mp hlt
    have hTT' : T < T' := (ENNReal.ofReal_lt_ofReal_iff hv.1).mp hTs
    have h_eq : EqOn u v (Icc 0 T) := fun t ht ↦
      ((h_max T' v hv).2 t ⟨ht.1, ht.2.trans hTT'.le⟩).symm
    have hsub : Icc 0 T ⊆ Icc 0 T' := Icc_subset_Icc_right hTT'.le
    rcases hv with ⟨_, _, hv_cont, hv_deriv⟩
    refine ⟨hT, hu0, (hv_cont.mono hsub).congr h_eq, fun t ht ↦ ?_⟩
    have hdv := (hv_deriv t (hsub ht)).mono hsub
    rw [h_eq ht]
    exact hdv.congr h_eq (h_eq ht)
  refine ⟨Tstar, u, h_pos, hu0, hu_sol, h_max, fun hfin ↦ ?_⟩
  by_contra h_ne_top
  set T₀ : ℝ := Tstar.toReal
  have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos h_pos.ne' hfin.ne
  have hT₀_coe : ENNReal.ofReal T₀ = Tstar := ENNReal.ofReal_toReal hfin.ne
  set L : EReal :=
    Filter.limsup (fun t ↦ (‖u t‖ : EReal)) (nhdsWithin T₀ (Iio T₀))
  have hL_lt : L < ⊤ := lt_top_iff_ne_top.mpr h_ne_top
  set B : ℝ := max L.toReal 0 + 1
  have hB_nonneg : 0 ≤ B := by positivity
  have hL_lt_B : L < (B : EReal) := by
    cases hL : L using EReal.rec with
    | bot => exact EReal.bot_lt_coe B
    | top => exact False.elim (h_ne_top hL)
    | coe r =>
      have hto : (r : EReal).toReal = r := rfl
      rw [EReal.coe_lt_coe_iff]
      have : r ≤ max (L.toReal) 0 := by rw [hL, hto]; exact le_max_left r 0
      linarith
  have h_ev : ∀ᶠ t in nhdsWithin T₀ (Iio T₀), (‖u t‖ : EReal) < (B : EReal) :=
    Filter.eventually_lt_of_limsup_lt hL_lt_B
      ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨r, hr, h_ball⟩ := h_ev
  set t₁ : ℝ := max (T₀ / 2) (T₀ - r / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos hT₀_pos) (le_max_left _ _)
  have ht₁_lt : t₁ < T₀ := max_lt (half_lt_self hT₀_pos) (by linarith)
  have hu_t₁ : IsBanachODESolOn G x₀ u t₁ :=
    hu_sol t₁ ht₁_pos (hT₀_coe ▸ (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr ht₁_lt)
  obtain ⟨R₁, hR₁⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp
    (isCompact_Icc.image_of_continuousOn hu_t₁.2.2.1).isBounded
  set R : ℝ := max R₁ B
  have hR : 0 ≤ R := le_trans hB_nonneg (le_max_right R₁ B)
  have hu_ball : ∀ t ∈ Ico 0 T₀, u t ∈ closedBall (0 : E) R := by
    intro t ht
    rw [mem_closedBall, dist_zero_right]
    by_cases hle : t ≤ t₁
    · have hmem := hR₁ (mem_image_of_mem u ⟨ht.1, hle⟩)
      rw [mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left _ _)
    · have hlt_t₁ : t₁ < t := lt_of_not_ge hle
      have hdist : dist t T₀ < r := by
        rw [Real.dist_eq, abs_lt]
        have hT₀_sub : T₀ - r / 2 ≤ t₁ := le_max_right _ _
        constructor <;> linarith [ht.2]
      have hlt_B : (‖u t‖ : EReal) < (B : EReal) := h_ball hdist ht.2
      rw [EReal.coe_lt_coe_iff] at hlt_B
      exact hlt_B.le.trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := hG_bdd R hR
  have hu_mid : ∀ {t : ℝ}, 0 ≤ t → t < T₀ →
      ∃ T : ℝ, t < T ∧ T < T₀ ∧ IsBanachODESolOn G x₀ u T := by
    intro t ht0 hlt
    refine ⟨(t + T₀) / 2, by linarith, by linarith,
      hu_sol ((t + T₀) / 2) (by linarith) ?_⟩
    exact hT₀_coe ▸ (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr (by linarith)
  have h_lip : ∀ a b : ℝ, a ∈ Ico 0 T₀ → b ∈ Ico 0 T₀ → ‖u b - u a‖ ≤ (M : ℝ) * ‖b - a‖ := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · have h_symm := this b a hb ha (le_of_not_ge hab)
      rwa [norm_sub_rev (u b) (u a), norm_sub_rev b a]
    obtain ⟨T, hbT, _, hT_sol⟩ := hu_mid hb.1 hb.2
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hbT.le
    have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt u (G s (u s)) (Icc a b) s := fun s hs ↦
      (hT_sol.2.2.2 s (hsub hs)).mono hsub
    have hbound : ∀ s ∈ Icc a b, ‖G s (u s)‖ ≤ (M : ℝ) := fun s hs ↦
      hM s (ha.1.trans hs.1) (u s) (hu_ball s ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩)
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have h_cauchy : Cauchy (Filter.map u (nhdsWithin T₀ (Iio T₀))) :=
    cauchy_of_lipschitz_Ico hT₀_pos h_lip
  obtain ⟨xStar, hxStar⟩ := CompleteSpace.complete h_cauchy
  let uBar : ℝ → E := fun t ↦ if t < T₀ then u t else xStar
  have huBar_0 : uBar 0 = x₀ := by simp [uBar, hT₀_pos, hu0]
  have huBar_cont : ContinuousOn uBar (Icc 0 T₀) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · obtain ⟨T, htT, _, hT_sol⟩ := hu_mid ht.1 hlt
      have h_ev : uBar =ᶠ[nhdsWithin t (Icc 0 T₀)] u :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun s hs ↦ ite_eq_left hs
      have hmem : Icc 0 T ∈ nhdsWithin t (Icc 0 T₀) :=
        mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, htT, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
      exact ((hT_sol.2.2.1 t ⟨ht.1, htT.le⟩).mono_of_mem_nhdsWithin hmem)
        |>.congr_of_eventuallyEq h_ev (ite_eq_left hlt)
    · have hleft : ContinuousWithinAt uBar (Ico 0 T₀) T₀ := by
        dsimp only [ContinuousWithinAt, uBar]
        rw [ite_eq_right (lt_irrefl T₀)]
        have ht_tend : Tendsto u (nhdsWithin T₀ (Ico 0 T₀)) (𝓝 xStar) :=
          Filter.Tendsto.mono_left hxStar (nhdsWithin_mono T₀ Ico_subset_Iio_self)
        exact ht_tend.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
          fun s hs ↦ (ite_eq_left hs.2).symm)
      have hright : ContinuousWithinAt uBar ({T₀}) T₀ := continuousWithinAt_singleton
      have hunion : ContinuousWithinAt uBar (Ico 0 T₀ ∪ {T₀}) T₀ := hleft.union hright
      simpa only [Ico_union_right hT₀_pos.le] using hunion
  have hGuBar_cont : ContinuousOn (fun s ↦ G s (uBar s)) (Icc 0 T₀) :=
    continuousOn_comp_Icc hG_cont hG_lip le_rfl huBar_cont
  have huBar_int_eq : ∀ t ∈ Icc 0 T₀,
      uBar t = x₀ + ∫ s in (0 : ℝ)..t, G s (uBar s) := by
    have h_ico : ∀ t ∈ Ico 0 T₀, uBar t = x₀ + ∫ s in (0 : ℝ)..t, G s (uBar s) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt0
      · simp [huBar_0]
      · obtain ⟨T, htT, _, hT_sol⟩ := hu_mid ht.1 ht.2
        have h_deriv_ioo : ∀ s ∈ Ioo 0 t,
            HasDerivWithinAt uBar (G s (uBar s)) (Ioi s) s := by
          intro s hs
          have hmem : Icc 0 T ∈ nhdsWithin s (Ioi s) :=
            mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hs.2,
              fun r hr ↦ ⟨hs.1.le.trans hr.2.le, hr.1.le.trans htT.le⟩⟩
          have hds := hT_sol.2.2.2 s ⟨hs.1.le, hs.2.le.trans htT.le⟩
          have hds' := hds.mono_of_mem_nhdsWithin hmem
          have h_ev : uBar =ᶠ[nhdsWithin s (Ioi s)] u :=
            Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds (hs.2.trans ht.2)))
              fun r hr ↦ ite_eq_left hr
          have hst : uBar s = u s := ite_eq_left (hs.2.trans ht.2)
          rw [hst]
          exact hds'.congr_of_eventuallyEq h_ev hst
        have h_int : IntervalIntegrable (fun s ↦ G s (uBar s)) volume 0 t :=
          (hGuBar_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc hlt0.le
        have h_ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hlt0.le
          (huBar_cont.mono (Icc_subset_Icc_right ht.2.le)) h_deriv_ioo h_int
        rw [huBar_0] at h_ftc
        rw [h_ftc]
        abel
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact h_ico t ⟨ht.1, hlt⟩
    · have h_rhs_cont : ContinuousOn (fun s ↦ x₀ + ∫ τ in (0 : ℝ)..s, G τ (uBar τ)) (Icc 0 T₀) := by
        refine continuousOn_const.add ?_
        have h_int_icc : IntegrableOn (fun τ ↦ G τ (uBar τ)) (uIcc 0 T₀) volume := by
          rw [uIcc_of_le hT₀_pos.le]
          exact hGuBar_cont.integrableOn_Icc
        simpa only [uIcc_of_le hT₀_pos.le] using
          intervalIntegral.continuousOn_primitive_interval h_int_icc
      have h_tend_lhs : Tendsto uBar (nhdsWithin T₀ (Ico 0 T₀)) (𝓝 (uBar T₀)) :=
        (huBar_cont T₀ ⟨hT₀_pos.le, le_rfl⟩).mono_left (nhdsWithin_mono T₀ Ico_subset_Icc_self)
      have h_tend_rhs : Tendsto (fun s ↦ x₀ + ∫ τ in (0 : ℝ)..s, G τ (uBar τ))
          (nhdsWithin T₀ (Ico 0 T₀)) (𝓝 (x₀ + ∫ τ in (0 : ℝ)..T₀, G τ (uBar τ))) :=
        (h_rhs_cont T₀ ⟨hT₀_pos.le, le_rfl⟩).mono_left (nhdsWithin_mono T₀ Ico_subset_Icc_self)
      have h_ev_eq : uBar =ᶠ[nhdsWithin T₀ (Ico 0 T₀)]
          (fun s ↦ x₀ + ∫ τ in (0 : ℝ)..s, G τ (uBar τ)) :=
        Filter.eventually_of_mem self_mem_nhdsWithin h_ico
      have : NeBot (nhdsWithin T₀ (Ico 0 T₀)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT₀_pos.ne]
        exact right_mem_Icc.mpr hT₀_pos.le
      exact tendsto_nhds_unique h_tend_lhs (h_tend_rhs.congr' h_ev_eq.symm)
  have huBar_deriv : ∀ t ∈ Icc 0 T₀,
      HasDerivWithinAt uBar (G t (uBar t)) (Icc 0 T₀) t := by
    intro t ht
    have h_int : IntervalIntegrable (fun s ↦ G s (uBar s)) volume 0 t :=
      (hGuBar_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h_meas : StronglyMeasurableAtFilter (fun s ↦ G s (uBar s)) (nhdsWithin t (Icc 0 T₀)) :=
      hGuBar_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have : Fact (t ∈ Icc 0 T₀) := ⟨ht⟩
    have h_ftc : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, G s (uBar s))
        (G t (uBar t)) (Icc 0 T₀) t :=
      intervalIntegral.integral_hasDerivWithinAt_right h_int h_meas (hGuBar_cont t ht)
    have h_ftc' := h_ftc.const_add x₀
    exact h_ftc'.congr huBar_int_eq (huBar_int_eq t ht)
  have huBar_sol : IsBanachODESolOn G x₀ uBar T₀ :=
    ⟨hT₀_pos, huBar_0, huBar_cont, huBar_deriv⟩
  exact (h_max T₀ uBar huBar_sol).1.ne hT₀_coe

/-- $C^1([0, T))$ extension of a Banach-space ODE solution `u` on `[0, T]`: defining
`uExt t := if 0 ≤ t then u t else x₀ + t • G 0 x₀` yields `EqOn uExt u (Icc 0 T)`, `uExt 0 = x₀`,
two-sided `HasDerivAt uExt (G t (uExt t)) t` on `[0, T)`, and continuity of `t ↦ G t (uExt t)`
on `[0, T)`. -/
theorem banachODE_c1_ext
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E}
    (hG_cont : ∀ v : E, ContinuousOn (fun t ↦ G t v) (Ici 0))
    (hG_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ≥ 0, LipschitzOnWith K (G t) (closedBall 0 R))
    {x₀ : E} {u : ℝ → E} {T : ℝ}
    (hu : IsBanachODESolOn G x₀ u T) :
    let uExt : ℝ → E := fun t ↦ if 0 ≤ t then u t else x₀ + t • G 0 x₀
    EqOn uExt u (Icc 0 T) ∧
    uExt 0 = x₀ ∧
    (∀ t ∈ Ico 0 T, HasDerivAt uExt (G t (uExt t)) t) ∧
    ContinuousOn (fun t ↦ G t (uExt t)) (Ico 0 T) := by
  rcases hu with ⟨hT, hu0, hu_cont, hu_deriv⟩
  intro uExt
  have h_eq : EqOn uExt u (Icc 0 T) := fun _ ht ↦ ite_eq_left ht.1
  have h_zero : uExt 0 = x₀ := by simp [uExt, hu0]
  refine ⟨h_eq, h_zero, fun t ht ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · have hright : HasDerivWithinAt uExt (G 0 (uExt 0)) (Ici 0) 0 := by
        have hur := hasDerivWithinAt_Icc_to_Ici le_rfl hT (hu_deriv 0 ⟨le_rfl, hT.le⟩)
        rw [h_zero, ← hu0]
        exact hur.congr (fun _ hs ↦ ite_eq_left hs) (by simp [uExt])
      have hleft : HasDerivWithinAt uExt (G 0 (uExt 0)) (Iic 0) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • G 0 x₀) (G 0 x₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (G 0 x₀)).const_add x₀
        have h_eq_left : EqOn uExt (fun s ↦ x₀ + s • G 0 x₀) (Iic 0) := by
          intro s hs
          rcases eq_or_lt_of_le hs with rfl | hs_lt
          · simp [h_zero]
          · exact ite_eq_right (not_le.mpr hs_lt)
        rw [h_zero]
        exact hlin.hasDerivWithinAt.congr h_eq_left (by simp [h_zero])
      have huniv : HasDerivWithinAt uExt (G 0 (uExt 0)) univ 0 := by
        simpa only [Iic_union_Ici] using hleft.union hright
      exact huniv.hasDerivAt Filter.univ_mem
    · have hdu : HasDerivAt u (G t (u t)) t :=
        (hu_deriv t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds hlt ht.2)
      have h_ev : uExt =ᶠ[𝓝 t] u :=
        Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun _ hs ↦ ite_eq_left (le_of_lt hs)
      have h_eqt : uExt t = u t := ite_eq_left ht.1
      rw [h_eqt]
      exact hdu.congr_of_eventuallyEq h_ev
  · have h_cont_icc : ContinuousOn (fun t ↦ G t (u t)) (Icc 0 T) :=
      continuousOn_comp_Icc hG_cont hG_lip le_rfl hu_cont
    exact (h_cont_icc.mono Ico_subset_Icc_self).congr
      (fun t ht ↦ congrArg (G t) (h_eq (Ico_subset_Icc_self ht)))

end Papers.arxiv_2506_04498

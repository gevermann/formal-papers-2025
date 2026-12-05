module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14678.EngelLusin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Engel Whitney Extension, Partial Lusin Approximation, and Theorem 1.2

This module completes the formalization of Gareth Speight and Scott Zimmerman, *Directional
Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot Groups*
(`arXiv:2505.14678v1`), under standard Lean axioms:

- **General directional $C^1_H$ Lusin approximation**:
  `exists_c1Horizontal_lusin_of_isPliableVector` and
  `exists_c1Horizontal_lusin_of_lipschitzOnWith` for arbitrary Carnot groups on pliable
  direction sets.
- **Corollary 4.2** (`\label{EngelWhitney}`): `engelGroup_hasC1HWhitneyExtensionOn`, showing that
  `EngelGroup` has the $C^1_H$ Whitney extension property on $V_1 \setminus \mathrm{span}\{X_2\}$.
- **Regularized arc-length reparameterization and a.e. Pansu differentiability**:
  `exists_lipschitz_arclength_of_isEngelHorizontalCurve` and
  `ae_hasCurvePansuDerivWithinAt_of_isEngelHorizontalCurve` for horizontal curves in `EngelGroup`.
- **Theorem 4.3** (`\label{engellusin}`): `exists_c1Horizontal_measure_inter_gt_sub` and
  `exists_c1Horizontal_measure_inter_gt_sub_horVelocity`, giving $C^1_H$ Lusin approximation on
  the set where $\gamma'(t) \notin \mathrm{span}\{X_2\}$ has positive measure.
- **Theorem 1.2** (`\label{answerisno}`): `exists_c1Horizontal_measure_inter_pos` and
  `not_exists_engelHorizontalCurve_ae_ne_all_c1Horizontal`, proving that every horizontal curve in
  `EngelGroup` on `[a, b]` (`a < b`) agrees with some $C^1_H$ horizontal curve on a set of
  positive Lebesgue measure, and resolving the unit-interval intersection question in the negative.
- **Intended-domain non-smooth horizontal witness**: `engelCornerCurve`, jointly satisfying the
  hypotheses of Theorems 4.3 and 1.2 while failing `IsC1Horizontal (Icc 0 1)`.

## Source correspondence

- `main.tex` (`arXiv:2505.14678v1`):
  - Abstract (directional Lusin approximation on pliable sets):
    `exists_c1Horizontal_lusin_of_isPliableVector`,
    `exists_c1Horizontal_lusin_of_lipschitzOnWith`.
  - Section 1, Theorem 1.2 (`\label{answerisno}`, lines 197--200, 212--217, 1187--1202):
    `exists_c1Horizontal_measure_inter_pos`,
    `not_exists_engelHorizontalCurve_ae_ne_all_c1Horizontal`.
  - Section 4, Corollary 4.2 (`\label{EngelWhitney}`, lines 1113--1115):
    `engelGroup_hasC1HWhitneyExtensionOn`.
  - Section 4, Theorem 4.3 (`\label{engellusin}`, lines 1119--1183):
    `exists_lipschitz_arclength_of_isEngelHorizontalCurve`,
    `ae_hasCurvePansuDerivWithinAt_of_isEngelHorizontalCurve`,
    `exists_c1Horizontal_measure_inter_gt_sub`,
    `exists_c1Horizontal_measure_inter_gt_sub_horVelocity`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2505_14678

/-! ### 1. General Directional $C^1_H$ Lusin Approximation and Corollary 4.2 -/

/-- Domain restriction of `IsC1Horizontal` to a subset `I ⊆ J`. -/
theorem IsC1Horizontal.mono {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {I J : Set ℝ} (hIJ : I ⊆ J) {γ : ℝ → G} (hγ : IsC1Horizontal J γ) :
    IsC1Horizontal I γ :=
  ⟨hγ.1.mono hIJ, fun t ht ↦ let ⟨v, hv⟩ := hγ.2 t (hIJ ht); ⟨v, hv.mono hIJ⟩⟩

private theorem measure_sub_lt_of_sdiff_lt {S K : Set ℝ} (hK_sub : K ⊆ S) (hK_pos : 0 < volume K)
    (hS_lt_top : volume S < ⊤) {ε : ℝ} (hSK_lt : volume (S \ K) < ENNReal.ofReal ε) :
    volume S - ENNReal.ofReal ε < volume K := by
  by_cases hle : volume S ≤ ENNReal.ofReal ε
  · rw [tsub_eq_zero_of_le hle]; exact hK_pos
  · push Not at hle
    have hK_lt_top : volume K < ⊤ := (measure_mono hK_sub).trans_lt hS_lt_top
    have hcov : volume S ≤ volume (S \ K) + volume K :=
      (measure_mono fun x hx ↦ by by_cases h : x ∈ K; exacts [Or.inr h, Or.inl ⟨hx, h⟩]).trans
        (measure_union_le _ _)
    have hadd_lt : volume (S \ K) + volume K < ENNReal.ofReal ε + volume K :=
      ENNReal.add_lt_add_right hK_lt_top.ne hSK_lt
    have hS_lt : volume S < ENNReal.ofReal ε + volume K := hcov.trans_lt hadd_lt
    rw [add_comm] at hS_lt
    exact ENNReal.sub_lt_of_lt_add hle.le hS_lt

private theorem measurableSet_inter_Ioo_of_measurable {α : Type*} [MeasurableSpace α]
    {a b : ℝ} {f g : ℝ → α} (hg : Measurable g) (hEq : ∀ t ∈ Ioo a b, f t = g t)
    {P : α → Prop} (hP : MeasurableSet {x : α | P x}) :
    MeasurableSet {t ∈ Icc a b | P (f t)} := by
  by_cases hab : a < b
  · have heq_set : {t ∈ Icc a b | P (f t)} =
        ({t ∈ Ioo a b | P (g t)}) ∪ ({t ∈ Icc a b | P (f t)} ∩ {a, b}) := by
      ext t
      constructor
      · rintro ⟨htIcc, htP⟩
        rcases eq_or_lt_of_le htIcc.1 with rfl | hta
        · exact Or.inr ⟨⟨htIcc, htP⟩, Or.inl rfl⟩
        · rcases eq_or_lt_of_le htIcc.2 with rfl | htb
          · exact Or.inr ⟨⟨htIcc, htP⟩, Or.inr rfl⟩
          · exact Or.inl ⟨⟨hta, htb⟩, hEq t ⟨hta, htb⟩ ▸ htP⟩
      · rintro (⟨htIoo, htP⟩ | ⟨ht, _⟩)
        · exact ⟨Ioo_subset_Icc_self htIoo, (hEq t htIoo).symm ▸ htP⟩
        · exact ht
    rw [heq_set]
    refine (measurableSet_Ioo.inter (hg hP)).union ?_
    exact ((Set.finite_singleton b).insert a).subset inter_subset_right |>.measurableSet
  · push Not at hab
    have hfin : ({t ∈ Icc a b | P (f t)}).Finite := by
      refine (Set.finite_singleton a).subset fun t ht ↦ ?_
      exact mem_singleton_iff.mpr (le_antisymm (ht.1.2.trans hab) ht.1.1)
    exact hfin.measurableSet

/-- **General directional $C^1_H$ Lusin approximation** on a subset of pliable horizontal
directions `𝔙 ⊆ 𝔤_1` in an arbitrary Carnot group `G`: if `γ : ℝ → G` is continuous on `[a, b]`
and has a strongly measurable horizontal Pansu derivative `X(t) ∈ 𝔙` almost everywhere on a
measurable set `S ⊆ [a, b]` of positive measure, then for every `ε > 0` there is a global $C^1_H$
curve `Γ : ℝ → G` agreeing with `γ` on a subset of `[a, b]` of measure `> m(S) - ε`. -/
theorem exists_c1Horizontal_lusin_of_isPliableVector
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {𝔙 : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))}
    (h𝔙 : ∀ v ∈ 𝔙, IsPliableVector (G := G) v)
    {a b : ℝ} {γ : ℝ → G} (hγ_cont : ContinuousOn γ (Icc a b))
    {S : Set ℝ} (hS_sub : S ⊆ Icc a b) (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    {X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (hX_meas : AEStronglyMeasurable X volume)
    (hX_pansu : ∀ᵐ t ∂volume, t ∈ S → HasCurvePansuDerivWithinAt γ (X t) (Icc a b) t)
    (hX_maps : MapsTo X S 𝔙)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ → G, IsC1Horizontal Set.univ Γ ∧
      volume S - ENNReal.ofReal ε < volume {t ∈ Icc a b | Γ t = γ t} := by
  have hS_lt_top : volume S < ⊤ :=
    (measure_mono hS_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  obtain ⟨K, hK_sub, _, hK_pos, hSK_lt, hXK_cont, hrem⟩ :=
    exists_compact_whitneyData_of_ae_hasCurvePansuDeriv
      hγ_cont hS_sub hS_meas hS_pos hX_meas hX_pansu hε
  obtain ⟨Γ, V, hV_cont, hΓ_pansu, hΓ_eq, _⟩ :=
    hasC1HWhitneyExtensionOn_of_isPliableVector h𝔙 K
      (isCompact_Icc.of_isClosed_subset (hK_sub.trans hS_sub |> fun h ↦ by
        exact (‹_› : IsCompact K).isClosed) (hK_sub.trans hS_sub))
      γ (hγ_cont.mono (hK_sub.trans hS_sub))
      X hXK_cont (hX_maps.mono_left hK_sub) hrem
  refine ⟨Γ, isC1Horizontal_of_hasCurvePansuDeriv_univ hV_cont hΓ_pansu Set.univ, ?_⟩
  have hK_sub_eq : K ⊆ {t ∈ Icc a b | Γ t = γ t} :=
    fun t htK ↦ ⟨hS_sub (hK_sub htK), hΓ_eq htK⟩
  exact (measure_sub_lt_of_sdiff_lt hK_sub hK_pos hS_lt_top hSK_lt).trans_le
    (measure_mono hK_sub_eq)

/-- Lipschitz specialization of directional $C^1_H$ Lusin approximation in an arbitrary Carnot
group `G`: for a Lipschitz curve `γ` on `[a, b]` (`a ≤ b`), if
`S = {t ∈ [a, b] | deriv (piOne ∘ γ) t ∈ 𝔙}` has `0 < m(S)` and every vector in `𝔙` is pliable,
then `γ` admits a $C^1_H$ Lusin approximation on `[a, b]` up to measure `< ε`. -/
theorem exists_c1Horizontal_lusin_of_lipschitzOnWith
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {𝔙 : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))}
    (h𝔙 : ∀ v ∈ 𝔙, IsPliableVector (G := G) v)
    (h𝔙_meas : MeasurableSet 𝔙)
    {a b : ℝ} (hab : a ≤ b) {K_lip : ℝ≥0} {γ : ℝ → G}
    (hγ : LipschitzOnWith K_lip γ (Icc a b))
    (hS_pos : 0 < volume {t ∈ Icc a b | deriv (CarnotGroup.piOne ∘ γ) t ∈ 𝔙})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ → G, IsC1Horizontal Set.univ Γ ∧
      volume {t ∈ Icc a b | deriv (CarnotGroup.piOne ∘ γ) t ∈ 𝔙} - ENNReal.ofReal ε <
        volume {t ∈ Icc a b | Γ t = γ t} := by
  let S : Set ℝ := {t ∈ Icc a b | deriv (CarnotGroup.piOne ∘ γ) t ∈ 𝔙}
  let g_cl : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
    fun s ↦ CarnotGroup.piOne (γ (max a (min b s)))
  have hpi_cont : ContinuousOn (CarnotGroup.piOne ∘ γ) (Icc a b) :=
    (CarnotGroup.continuous_piOne.comp_continuousOn hγ.continuousOn)
  have hg_cont : Continuous g_cl :=
    hpi_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left a _, max_le hab (min_le_left b s)⟩
  let X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) := deriv g_cl
  have hX_meas : Measurable X := measurable_deriv g_cl
  have hX_eq_Ioo : ∀ t ∈ Ioo a b, deriv (CarnotGroup.piOne ∘ γ) t = X t := fun t ht ↦ by
    have hev : (CarnotGroup.piOne ∘ γ) =ᶠ[𝓝 t] g_cl := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      change CarnotGroup.piOne (γ s) = CarnotGroup.piOne (γ (max a (min b s)))
      rw [min_eq_right hs.2, max_eq_right hs.1]
    exact hev.deriv_eq
  have hS_meas : MeasurableSet S :=
    measurableSet_inter_Ioo_of_measurable hX_meas hX_eq_Ioo h𝔙_meas
  let S_in : Set ℝ := S ∩ Ioo a b
  have hS_in_sub : S_in ⊆ Icc a b := inter_subset_left.trans fun _ ht ↦ ht.1
  have hS_in_meas : MeasurableSet S_in := hS_meas.inter measurableSet_Ioo
  have hS_eq_vol : volume S_in = volume S := by
    have hdiff_null : volume (S \ S_in) = 0 :=
      measure_mono_null (t := ({a, b} : Set ℝ)) (fun t ⟨htS, htIoo⟩ ↦ by
        rcases eq_or_lt_of_le htS.1.1 with rfl | h1
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le htS.1.2 with rfl | h2
          · exact Or.inr rfl
          · exact (htIoo ⟨htS, h1, h2⟩).elim)
        (((Set.finite_singleton b).insert a).measure_zero volume)
    have hcov : S = S_in ∪ (S \ S_in) := by
      ext t; constructor
      · intro ht; by_cases h : t ∈ Ioo a b; exacts [Or.inl ⟨ht, h⟩, Or.inr ⟨ht, fun h' ↦ h h'.2⟩]
      · rintro (h | h); exacts [h.1, h.1]
    calc volume S_in = volume S_in + volume (S \ S_in) := by rw [hdiff_null, add_zero]
      _ = volume (S_in ∪ (S \ S_in)) :=
          (measure_union disjoint_sdiff_self_right (hS_meas.diff hS_in_meas)).symm
      _ = volume S := by rw [← hcov]
  have hS_in_pos : 0 < volume S_in := hS_eq_vol ▸ hS_pos
  have hX_pansu : ∀ᵐ t ∂volume, t ∈ S_in → HasCurvePansuDerivWithinAt γ (X t) (Icc a b) t := by
    filter_upwards [CarnotGroup.ae_hasCurvePansuDerivAt_of_lipschitzOnWith hab hγ] with t ht htS
    rw [← hX_eq_Ioo t htS.2]
    exact ht htS.1.1
  have hX_maps : MapsTo X S_in 𝔙 := fun t ⟨htS, htIoo⟩ ↦ by
    rw [← hX_eq_Ioo t htIoo]
    exact htS.2
  obtain ⟨K, hK_sub, hK_comp, hK_pos, hSK_lt, hXK_cont, hrem⟩ :=
    exists_compact_whitneyData_of_ae_hasCurvePansuDeriv hγ.continuousOn
      hS_in_sub hS_in_meas hS_in_pos hX_meas.aestronglyMeasurable hX_pansu hε
  obtain ⟨Γ, V, hV_cont, hΓ_pansu, hΓ_eq, _⟩ :=
    hasC1HWhitneyExtensionOn_of_isPliableVector h𝔙 K hK_comp γ
      (hγ.continuousOn.mono (hK_sub.trans hS_in_sub)) X hXK_cont (hX_maps.mono_left hK_sub) hrem
  refine ⟨Γ, isC1Horizontal_of_hasCurvePansuDeriv_univ hV_cont hΓ_pansu Set.univ, ?_⟩
  have hS_in_lt_top : volume S_in < ⊤ :=
    (measure_mono hS_in_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  rw [← hS_eq_vol]
  exact (measure_sub_lt_of_sdiff_lt hK_sub hK_pos hS_in_lt_top hSK_lt).trans_le
    (measure_mono fun t htK ↦ ⟨hS_in_sub (hK_sub htK), hΓ_eq htK⟩)

/-- The Engel group `EngelGroup` has the $C^1_H$ Whitney extension property on
$V_1 \setminus \mathrm{span}\{X_2\}$. -/
theorem engelGroup_hasC1HWhitneyExtensionOn :
    HasC1HWhitneyExtensionOn EngelGroup
      (Submodule.span ℝ {engelHorVec 0 1} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ :=
  hasC1HWhitneyExtensionOn_of_isPliableVector fun _ hV ↦ isPliableVector_of_notMem_span_engelX2 hV

/-! ### 2. Regularized Arc-Length Reparameterization in `EngelGroup` -/

private theorem ac_comp_affine_unit {f : ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (ht1 : t₁ ∈ Icc a b) (ht2 : t₂ ∈ Icc a b) (hlt : t₁ < t₂)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun u ↦ f ((t₂ - t₁) * u + t₁)) 0 1 := by
  let m : ℝ := t₂ - t₁
  have hm_pos : 0 < m := sub_pos.mpr hlt
  have hsub_icc : uIcc t₁ t₂ ⊆ uIcc a b :=
    uIcc_subset_Icc (Icc_subset_uIcc ht1) (Icc_subset_uIcc ht2)
  have hf_sub : AbsolutelyContinuousOnInterval f t₁ t₂ := hf.mono hsub_icc
  have hint_f : IntervalIntegrable (deriv f) volume t₁ t₂ := hf_sub.intervalIntegrable_deriv
  have hint_shift : IntervalIntegrable (fun τ ↦ deriv f (τ + t₁)) volume 0 m :=
    (IntervalIntegrable.comp_add_right_iff (f := deriv f) (a := 0) (b := m) (c := t₁)).2
      (by simpa [m] using hint_f)
  have hint_g : IntervalIntegrable (fun u ↦ m * deriv f (m * u + t₁)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun u ↦ deriv f (m * u + t₁)) volume (0 / m) (m / m) :=
      (IntervalIntegrable.comp_mul_left_iff (f := fun τ ↦ deriv f (τ + t₁)) (a := 0) (b := m)
        hm_pos.ne').2 hint_shift
    simpa [zero_div, div_self hm_pos.ne'] using h1.const_mul m
  have hac_int : AbsolutelyContinuousOnInterval
      (fun u ↦ f t₁ + ∫ s in (0 : ℝ)..u, m * deriv f (m * s + t₁)) 0 1 :=
    ((LipschitzWith.const (f t₁)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint_g.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  refine hac_int.congr fun u hu ↦ ?_
  rw [uIcc_of_le zero_le_one] at hu
  have hsub_u : uIcc t₁ (m * u + t₁) ⊆ uIcc t₁ t₂ := by
    rw [uIcc_of_le (by dsimp [m]; nlinarith [hu.1, hu.2]), uIcc_of_le hlt.le]
    exact Icc_subset_Icc_right (by dsimp [m]; nlinarith [hu.1, hu.2])
  have hcov : ∫ s in (0 : ℝ)..u, m * deriv f (m * s + t₁) =
      ∫ τ in t₁..(m * u + t₁), deriv f τ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add (deriv f)
      hm_pos.ne' t₁]
    simp [mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne']
  dsimp only
  rw [hcov, (hf_sub.mono hsub_u).integral_deriv_eq_sub, add_sub_cancel]

private theorem deriv_comp_affine_pos {f : ℝ → ℝ} {m d t : ℝ} (hm : m ≠ 0) :
    deriv (fun x ↦ f (m * x + d)) t = m * deriv f (m * t + d) := by
  by_cases hf : DifferentiableAt ℝ f (m * t + d)
  · have hlin : HasDerivAt (fun x : ℝ ↦ m * x + d) m t := by
      simpa using ((hasDerivAt_id t).const_mul m).add_const d
    exact ((hf.hasDerivAt.comp t hlin).deriv).trans (mul_comm _ _)
  · have hg : ¬ DifferentiableAt ℝ (fun x ↦ f (m * x + d)) t := fun h ↦ hf <| by
      have hinv : DifferentiableAt ℝ (fun y : ℝ ↦ m⁻¹ * (y - d)) (m * t + d) :=
        (differentiableAt_id.sub_const d).const_mul m⁻¹
      have hpt : m⁻¹ * (m * t + d - d) = t := by
        rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
      have hcomp := DifferentiableAt.comp (m * t + d) (hpt ▸ h) hinv
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp; rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul, sub_add_cancel])
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, mul_zero]

private theorem ae_comp_affine_pos {P : ℝ → Prop} {m q : ℝ} (hm : m ≠ 0)
    (hP : ∀ᵐ y ∂volume, P y) : ∀ᵐ x ∂volume, P (m * x + q) :=
  ((measurePreserving_add_right volume q).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hm)).ae hP

private theorem dist_le_integral_speed_of_isEngelHorizontalCurve {γ : ℝ → EngelGroup}
    {a b t₁ t₂ : ℝ} (hγ : IsEngelHorizontalCurve γ a b) (ht1 : t₁ ∈ Icc a b)
    (ht2 : t₂ ∈ Icc a b) (hle : t₁ ≤ t₂) :
    dist (γ t₁) (γ t₂) ≤
      ∫ τ in t₁..t₂, √((deriv (fun s ↦ (γ s).a) τ) ^ 2 + (deriv (fun s ↦ (γ s).b) τ) ^ 2) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  let m : ℝ := t₂ - t₁
  have hm_pos : 0 < m := sub_pos.mpr hlt
  let η : ℝ → EngelGroup := fun u ↦ γ (m * u + t₁)
  obtain ⟨hAC, hae⟩ := (isEngelHorizontalCurve_iff hγ.1).mp hγ
  have hη_AC : AbsolutelyContinuousOnInterval (engelCoords ∘ η) 0 1 := by
    refine ac_pi_iff.mpr fun i ↦ ?_
    exact (ac_comp_affine_unit ht1 ht2 hlt (ac_apply_of_ac hAC i)).congr fun u _ ↦ rfl
  have hη_hor : IsEngelHorizontalCurve η 0 1 := by
    refine (isEngelHorizontalCurve_iff zero_le_one).mpr ⟨hη_AC, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hae' := ae_comp_affine_pos (q := t₁) hm_pos.ne'
      ((ae_restrict_iff' measurableSet_Icc).mp hae)
    filter_upwards [hae'] with u hu hu01
    have hmem : m * u + t₁ ∈ Icc a b :=
      ⟨by linarith [ht1.1, mul_nonneg hm_pos.le hu01.1],
       by dsimp [m]; nlinarith [ht2.2, hu01.2]⟩
    obtain ⟨hc', hd'⟩ := hu hmem
    have hbc : deriv (fun s ↦ (η s).b) u = m * deriv (fun s ↦ (γ s).b) (m * u + t₁) :=
      deriv_comp_affine_pos (f := fun s ↦ (γ s).b) hm_pos.ne'
    have hcc : deriv (fun s ↦ (η s).c) u = m * deriv (fun s ↦ (γ s).c) (m * u + t₁) :=
      deriv_comp_affine_pos (f := fun s ↦ (γ s).c) hm_pos.ne'
    have hdc : deriv (fun s ↦ (η s).d) u = m * deriv (fun s ↦ (γ s).d) (m * u + t₁) :=
      deriv_comp_affine_pos (f := fun s ↦ (γ s).d) hm_pos.ne'
    rw [hbc, hcc, hdc, hc', hd']
    exact ⟨by dsimp [η]; ring, by dsimp [η]; ring⟩
  have hη0 : η 0 = γ t₁ := by simp [η]
  have hη1 : η 1 = γ t₂ := by simp [η, m]
  have hdist_le : dist (γ t₁) (γ t₂) ≤ engelHorLength η 0 1 := by
    rw [dist_engelGroup_eq]
    exact engelCCDist_le_horLength hη_hor hη0 hη1
  have hlen_eq : engelHorLength η 0 1 =
      ∫ τ in t₁..t₂, √((deriv (fun s ↦ (γ s).a) τ) ^ 2 + (deriv (fun s ↦ (γ s).b) τ) ^ 2) := by
    rw [engelHorLength_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hspeed : (fun u ↦ √((deriv (fun s ↦ (η s).a) u) ^ 2 +
          (deriv (fun s ↦ (η s).b) u) ^ 2)) =
        fun u ↦ m * √((deriv (fun s ↦ (γ s).a) (m * u + t₁)) ^ 2 +
          (deriv (fun s ↦ (γ s).b) (m * u + t₁)) ^ 2) := by
      ext u
      rw [deriv_comp_affine_pos (f := fun s ↦ (γ s).a) hm_pos.ne',
        deriv_comp_affine_pos (f := fun s ↦ (γ s).b) hm_pos.ne',
        show (m * deriv (fun s ↦ (γ s).a) (m * u + t₁)) ^ 2 +
            (m * deriv (fun s ↦ (γ s).b) (m * u + t₁)) ^ 2 =
          m ^ 2 * ((deriv (fun s ↦ (γ s).a) (m * u + t₁)) ^ 2 +
            (deriv (fun s ↦ (γ s).b) (m * u + t₁)) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
    rw [hspeed, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add
        (fun τ ↦ √((deriv (fun s ↦ (γ s).a) τ) ^ 2 + (deriv (fun s ↦ (γ s).b) τ) ^ 2))
        hm_pos.ne' t₁]
    simp only [mul_zero, zero_add, mul_one, show m + t₁ = t₂ by dsimp [m]; ring,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
  exact hdist_le.trans_eq hlen_eq

/-- **Regularized arc-length reparameterization** of any horizontal curve `γ` on `[a, b]` in
`EngelGroup`: there exist `T > 0`, a `1`-Lipschitz curve `φ : ℝ → EngelGroup` on `[0, T]`, and a
monotone, absolutely continuous function `F : ℝ → ℝ` on `[a, b]` mapping `[a, b]` into `[0, T]`
such that `γ = φ ∘ F` on `[a, b]`. -/
theorem exists_lipschitz_arclength_of_isEngelHorizontalCurve {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b) :
    ∃ (T : ℝ) (φ : ℝ → EngelGroup) (F : ℝ → ℝ),
      0 < T ∧ LipschitzOnWith 1 φ (Icc 0 T) ∧
      AbsolutelyContinuousOnInterval F a b ∧ MonotoneOn F (Icc a b) ∧
      MapsTo F (Icc a b) (Icc 0 T) ∧ EqOn γ (φ ∘ F) (Icc a b) := by
  rcases hγ.1.eq_or_lt with rfl | hlt
  · refine ⟨1, fun _ ↦ γ a, fun _ ↦ 0, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
    · exact (LipschitzWith.const (γ a)).lipschitzOnWith.weaken (by norm_num : (0 : ℝ≥0) ≤ 1)
    · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    · intro x _ y _ _; exact le_rfl
    · intro _ _; exact ⟨le_rfl, zero_le_one⟩
    · intro t ht; obtain rfl : t = a := le_antisymm ht.2 ht.1; rfl
  · let sp : ℝ → ℝ := fun t ↦
      √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2)
    have hhor : IsHorizontalCurveOn γ a b :=
      (isEngelHorizontalCurve_iff_isHorizontalCurveOn hlt.le).mp hγ
    have hnorm_int : IntegrableOn (fun t ↦ ‖horVelocity γ t‖) (Icc a b) volume :=
      (hhor.integrableOn_horVelocity hlt.le).norm
    have hae_sp : (fun t ↦ ‖horVelocity γ t‖) =ᵐ[volume.restrict (Icc a b)] sp := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_horVelocity_eq_engelHorVec hγ] with t ht hmem
      rw [ht hmem, norm_engelHorVec]
    have hsp_int : IntegrableOn sp (Icc a b) volume := hnorm_int.congr hae_sp
    have hsp1_int : IntervalIntegrable (fun t ↦ sp t + 1) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
        (hsp_int.add (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
    let F : ℝ → ℝ := fun t ↦ ∫ τ in a..t, (sp τ + 1)
    have hF_AC : AbsolutelyContinuousOnInterval F a b :=
      hsp1_int.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have hF_cont : ContinuousOn F (Icc a b) := by simpa [uIcc_of_le hlt.le] using hF_AC.continuousOn
    have hF_diff : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
        F t₂ - F t₁ = (∫ τ in t₁..t₂, sp τ) + (t₂ - t₁) := fun {t₁ t₂} ht1 ht2 h12 ↦ by
      have hi1 : IntervalIntegrable (fun τ ↦ sp τ + 1) volume a t₁ :=
        hsp1_int.mono_set (by
          rw [uIcc_of_le ht1.1, uIcc_of_le hlt.le]; exact Icc_subset_Icc_right ht1.2)
      have hi2 : IntervalIntegrable (fun τ ↦ sp τ + 1) volume a t₂ :=
        hsp1_int.mono_set (by
          rw [uIcc_of_le ht2.1, uIcc_of_le hlt.le]; exact Icc_subset_Icc_right ht2.2)
      have hsub := intervalIntegral.integral_interval_sub_left hi2 hi1
      have hsp_12 : IntervalIntegrable sp volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
          (hsp_int.mono_set (Icc_subset_Icc ht1.1 ht2.2))
      change F t₂ - F t₁ = _ at hsub
      rw [hsub, intervalIntegral.integral_add hsp_12 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hF_strict : StrictMonoOn F (Icc a b) := by
      intro t₁ ht1 t₂ ht2 h12
      rw [← sub_pos, hF_diff ht1 ht2 h12.le]
      have hnn : 0 ≤ ∫ τ in t₁..t₂, sp τ :=
        intervalIntegral.integral_nonneg h12.le fun _ _ ↦ Real.sqrt_nonneg _
      linarith
    have hFa : F a = 0 := intervalIntegral.integral_same
    let T : ℝ := F b
    have hT_pos : 0 < T := by
      dsimp [T]; rw [← hFa]
      exact hF_strict (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    have hF_maps : MapsTo F (Icc a b) (Icc 0 T) := fun t ht ↦
      ⟨hFa ▸ hF_strict.monotoneOn (left_mem_Icc.mpr hlt.le) ht ht.1,
       hF_strict.monotoneOn ht (right_mem_Icc.mpr hlt.le) ht.2⟩
    let φ : ℝ → EngelGroup := fun s ↦ γ (Function.invFunOn F (Icc a b) s)
    have hIVT : Icc 0 T ⊆ F '' Icc a b := by
      rw [← hFa]; exact intermediate_value_Icc hlt.le hF_cont
    have hφ_lip : LipschitzOnWith 1 φ (Icc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs1 s₂ hs2 ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      have hex1 : ∃ t ∈ Icc a b, F t = s₁ := hIVT hs1
      have hex2 : ∃ t ∈ Icc a b, F t = s₂ := hIVT hs2
      let t₁ := Function.invFunOn F (Icc a b) s₁
      let t₂ := Function.invFunOn F (Icc a b) s₂
      have ht1_mem : t₁ ∈ Icc a b := Function.invFunOn_mem hex1
      have ht2_mem : t₂ ∈ Icc a b := Function.invFunOn_mem hex2
      have hFt1 : F t₁ = s₁ := Function.invFunOn_eq hex1
      have hFt2 : F t₂ = s₂ := Function.invFunOn_eq hex2
      rcases le_total t₁ t₂ with h12 | h21
      · have hdist := dist_le_integral_speed_of_isEngelHorizontalCurve hγ ht1_mem ht2_mem h12
        have hdiff := hF_diff ht1_mem ht2_mem h12
        calc dist (φ s₁) (φ s₂)
          _ = dist (γ t₁) (γ t₂) := rfl
          _ ≤ ∫ τ in t₁..t₂, sp τ := hdist
          _ ≤ F t₂ - F t₁ := by linarith [sub_nonneg.mpr h12]
          _ = s₂ - s₁ := by rw [hFt1, hFt2]
          _ ≤ |s₁ - s₂| := by rw [abs_sub_comm]; exact le_abs_self _
      · have hdist := dist_le_integral_speed_of_isEngelHorizontalCurve hγ ht2_mem ht1_mem h21
        have hdiff := hF_diff ht2_mem ht1_mem h21
        calc dist (φ s₁) (φ s₂)
          _ = dist (γ t₂) (γ t₁) := dist_comm _ _
          _ ≤ ∫ τ in t₂..t₁, sp τ := hdist
          _ ≤ F t₁ - F t₂ := by linarith [sub_nonneg.mpr h21]
          _ = s₁ - s₂ := by rw [hFt1, hFt2]
          _ ≤ |s₁ - s₂| := le_abs_self _
    have hγ_eq : EqOn γ (φ ∘ F) (Icc a b) := fun t ht ↦ by
      change γ t = γ (Function.invFunOn F (Icc a b) (F t))
      have hex : ∃ u ∈ Icc a b, F u = F t := ⟨t, ht, rfl⟩
      have heq_t : Function.invFunOn F (Icc a b) (F t) = t :=
        hF_strict.injOn (Function.invFunOn_mem hex) ht (Function.invFunOn_eq hex)
      rw [heq_t]
    exact ⟨T, φ, F, hT_pos, hφ_lip, hF_AC, hF_strict.monotoneOn, hF_maps, hγ_eq⟩

/-- Every horizontal curve `γ` on `[a, b]` in `EngelGroup` is Pansu differentiable within
`Icc a b` almost everywhere on `Icc a b`, with derivative equal to `horVelocity γ t` and to
`engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t)`. -/
theorem ae_hasCurvePansuDerivWithinAt_of_isEngelHorizontalCurve {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b) :
    ∀ᵐ t ∂volume, t ∈ Icc a b →
      HasCurvePansuDerivWithinAt γ (horVelocity γ t) (Icc a b) t ∧
      HasCurvePansuDerivWithinAt γ
        (engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t)) (Icc a b) t := by
  by_cases hlt : a < b
  · obtain ⟨T, φ, F, hT, hφ, hFAC, hFmono, hFmaps, hcomp⟩ :=
      exists_lipschitz_arclength_of_isEngelHorizontalCurve hγ
    have hp_chain := ae_hasCurvePansuDerivWithinAt_of_lipschitz_comp_monotone
      hlt.le hT.le hφ hFAC hFmono hFmaps hcomp
    have hhor := (isEngelHorizontalCurve_iff_isHorizontalCurveOn hlt.le).mp hγ
    have hvel := (isHorizontalCurveOn_iff_horVelocity γ a b).mp hhor |>.2
    have hae_ev := ae_horVelocity_eq_engelHorVec hγ
    have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hp_chain, hvel, hae_ev, hne_a, hne_b]
      with t hp ht_vel ht_ev hta htb htIcc
    have htIoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne htIcc.1 hta.symm, lt_of_le_of_ne htIcc.2 htb⟩
    have hp_t := hp htIcc
    have hcd : HasDerivAt (HomogeneousGroup.coords ∘ γ)
        (CarnotGroup.leftTransDiff (G := EngelGroup) (HomogeneousGroup.coords (γ t))
          (deriv F t • deriv (CarnotGroup.piOne ∘ φ) (F t))) t :=
      hp_t.hasDerivWithinAt_coords.hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)
    have hV_eq : deriv F t • deriv (CarnotGroup.piOne ∘ φ) (F t) = horVelocity γ t :=
      injective_leftTransDiff (HomogeneousGroup.coords (γ t))
        (hcd.deriv.symm.trans (ht_vel (Icc_subset_uIcc htIcc)))
    have hp_hor : HasCurvePansuDerivWithinAt γ (horVelocity γ t) (Icc a b) t := hV_eq ▸ hp_t
    exact ⟨hp_hor, (ht_ev htIcc) ▸ hp_hor⟩
  · push Not at hlt
    have heq : a = b := le_antisymm hγ.1 hlt
    subst heq
    have hne : ∀ᵐ t ∂volume, t ∉ Icc a a := by simp [ae_iff, Icc_self, measure_singleton]
    filter_upwards [hne] with t ht hmem
    exact (ht hmem).elim

/-! ### 3. Partial Lusin Approximation and Positive-Measure Intersection on `EngelGroup` -/

/-- Let `γ : ℝ → EngelGroup` be a horizontal curve on `[a, b]`. If
`S = {t ∈ [a, b] | (γ₁'(t), γ₂'(t)) ∉ span{X₂}}` satisfies `m(S) > 0`, then for any `ε > 0` there
exists a $C^1_H$ horizontal curve `Γ` on `[a, b]` such that
`m{t ∈ [a, b] | Γ(t) = γ(t)} > m(S) - ε`. -/
theorem exists_c1Horizontal_measure_inter_gt_sub {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b)
    (hS_pos : 0 < volume {t ∈ Icc a b |
      engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t) ∉
        Submodule.span ℝ {engelHorVec 0 1}})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ → EngelGroup, IsC1Horizontal (Icc a b) Γ ∧
      volume {t ∈ Icc a b |
          engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t) ∉
            Submodule.span ℝ {engelHorVec 0 1}} - ENNReal.ofReal ε <
        volume {t ∈ Icc a b | Γ t = γ t} := by
  have hhor : IsHorizontalCurveOn γ a b :=
    (isEngelHorizontalCurve_iff_isHorizontalCurveOn hγ.1).mp hγ
  have hγ_cont : ContinuousOn γ (Icc a b) := by
    simpa [uIcc_of_le hγ.1] using hhor.continuousOn
  let a_cl : ℝ → ℝ := fun s ↦ (γ (max a (min b s))).a
  let b_cl : ℝ → ℝ := fun s ↦ (γ (max a (min b s))).b
  let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ engelHorVec (deriv a_cl t) (deriv b_cl t)
  have hX_meas : Measurable X := by
    let e2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable
    exact e2.comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_deriv a_cl
      · exact measurable_deriv b_cl)
  have hX_eq_Ioo : ∀ t ∈ Ioo a b,
      engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t) = X t := fun t ht ↦ by
    have ha_ev : (fun s ↦ (γ s).a) =ᶠ[𝓝 t] a_cl := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      dsimp [a_cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hb_ev : (fun s ↦ (γ s).b) =ᶠ[𝓝 t] b_cl := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      dsimp [b_cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
    dsimp [X]; rw [ha_ev.deriv_eq, hb_ev.deriv_eq]
  let 𝔙 : Set (EuclideanSpace ℝ (Fin 2)) :=
    (Submodule.span ℝ {engelHorVec 0 1} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ
  have h𝔙_meas : MeasurableSet 𝔙 := by
    have heq : 𝔙 = {v : EuclideanSpace ℝ (Fin 2) | v 0 ≠ 0} := by
      ext v; exact (mem_span_engelX2_iff v).not
    rw [heq]
    exact (measurableSet_singleton (0 : ℝ)).preimage
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable) |>.compl
  let S : Set ℝ := {t ∈ Icc a b |
    engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t) ∈ 𝔙}
  have hS_meas : MeasurableSet S := measurableSet_inter_Ioo_of_measurable hX_meas hX_eq_Ioo h𝔙_meas
  let S_in : Set ℝ := S ∩ Ioo a b
  have hS_in_sub : S_in ⊆ Icc a b := inter_subset_left.trans fun _ ht ↦ ht.1
  have hS_in_meas : MeasurableSet S_in := hS_meas.inter measurableSet_Ioo
  have hS_eq_vol : volume S_in = volume S := by
    have hdiff_null : volume (S \ S_in) = 0 :=
      measure_mono_null (t := ({a, b} : Set ℝ)) (fun t ⟨htS, htIoo⟩ ↦ by
        rcases eq_or_lt_of_le htS.1.1 with rfl | h1
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le htS.1.2 with rfl | h2
          · exact Or.inr rfl
          · exact (htIoo ⟨htS, h1, h2⟩).elim)
        (((Set.finite_singleton b).insert a).measure_zero volume)
    have hcov : S = S_in ∪ (S \ S_in) := by
      ext t; constructor
      · intro ht; by_cases h : t ∈ Ioo a b; exacts [Or.inl ⟨ht, h⟩, Or.inr ⟨ht, fun h' ↦ h h'.2⟩]
      · rintro (h | h); exacts [h.1, h.1]
    calc volume S_in = volume S_in + volume (S \ S_in) := by rw [hdiff_null, add_zero]
      _ = volume (S_in ∪ (S \ S_in)) :=
          (measure_union disjoint_sdiff_self_right (hS_meas.diff hS_in_meas)).symm
      _ = volume S := by rw [← hcov]
  have hS_in_pos : 0 < volume S_in := hS_eq_vol ▸ hS_pos
  have hX_pansu : ∀ᵐ t ∂volume, t ∈ S_in → HasCurvePansuDerivWithinAt γ (X t) (Icc a b) t := by
    filter_upwards [ae_hasCurvePansuDerivWithinAt_of_isEngelHorizontalCurve hγ] with t ht htS
    rw [← hX_eq_Ioo t htS.2]
    exact (ht htS.1.1).2
  have hX_maps : MapsTo X S_in 𝔙 := fun t ⟨htS, htIoo⟩ ↦ by
    rw [← hX_eq_Ioo t htIoo]
    exact htS.2
  obtain ⟨Γ, hΓ_univ, hΓ_meas⟩ := exists_c1Horizontal_lusin_of_isPliableVector
    (fun _ hV ↦ isPliableVector_of_notMem_span_engelX2 hV) hγ_cont
    hS_in_sub hS_in_meas hS_in_pos hX_meas.aestronglyMeasurable hX_pansu hX_maps hε
  rw [hS_eq_vol] at hΓ_meas
  exact ⟨Γ, hΓ_univ.mono (subset_univ _), hΓ_meas⟩

/-- Canonical `horVelocity` formulation of partial $C^1_H$ Lusin approximation in `EngelGroup`:
let `γ : ℝ → EngelGroup` be a horizontal curve on `[a, b]`. If
`S = {t ∈ [a, b] | horVelocity γ t ∉ span{X₂}}` satisfies `m(S) > 0`, then for any `ε > 0` there
exists a $C^1_H$ horizontal curve `Γ` on `[a, b]` with `m{t ∈ [a, b] | Γ(t) = γ(t)} > m(S) - ε`. -/
theorem exists_c1Horizontal_measure_inter_gt_sub_horVelocity {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b)
    (hS_pos : 0 < volume {t ∈ Icc a b |
      horVelocity γ t ∉ Submodule.span ℝ {engelHorVec 0 1}})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : ℝ → EngelGroup, IsC1Horizontal (Icc a b) Γ ∧
      volume {t ∈ Icc a b |
          horVelocity γ t ∉ Submodule.span ℝ {engelHorVec 0 1}} - ENNReal.ofReal ε <
        volume {t ∈ Icc a b | Γ t = γ t} := by
  let S_hor := {t ∈ Icc a b | horVelocity γ t ∉ Submodule.span ℝ {engelHorVec 0 1}}
  let S_ev := {t ∈ Icc a b |
    engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t) ∉
      Submodule.span ℝ {engelHorVec 0 1}}
  have hvol_eq : volume S_hor = volume S_ev := by
    refine measure_congr ?_
    filter_upwards [ae_horVelocity_eq_engelHorVec hγ] with t ht
    exact ⟨fun h ↦ ⟨h.1, ht h.1 ▸ h.2⟩, fun h ↦ ⟨h.1, (ht h.1).symm ▸ h.2⟩⟩
  rw [hvol_eq] at hS_pos ⊢
  exact exists_c1Horizontal_measure_inter_gt_sub hγ hS_pos hε

/-- For every horizontal curve `γ : ℝ → EngelGroup` on a nontrivial compact interval `[a, b]`
(`a < b`), there exists a $C^1_H$ horizontal curve `Γ` on `[a, b]` such that
`m{t ∈ [a, b] | Γ(t) = γ(t)} > 0`. -/
theorem exists_c1Horizontal_measure_inter_pos {γ : ℝ → EngelGroup} {a b : ℝ}
    (hab : a < b) (hγ : IsEngelHorizontalCurve γ a b) :
    ∃ Γ : ℝ → EngelGroup, IsC1Horizontal (Icc a b) Γ ∧
      0 < volume {t ∈ Icc a b | Γ t = γ t} := by
  let S : Set ℝ := {t ∈ Icc a b |
    engelHorVec (deriv (fun s ↦ (γ s).a) t) (deriv (fun s ↦ (γ s).b) t) ∉
      Submodule.span ℝ {engelHorVec 0 1}}
  by_cases hS_pos : 0 < volume S
  · have hS_lt_top : volume S < ⊤ :=
      (measure_mono (Set.sep_subset (Icc a b) _)).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    let ε : ℝ := (volume S).toReal / 2
    have hε : 0 < ε := half_pos (ENNReal.toReal_pos hS_pos.ne' hS_lt_top.ne)
    obtain ⟨Γ, hΓ, hlt⟩ := exists_c1Horizontal_measure_inter_gt_sub hγ hS_pos hε
    exact ⟨Γ, hΓ, lt_of_le_of_lt zero_le hlt⟩
  · have hS0 : volume S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hS_pos)
    have hae_a0 : ∀ᵐ t ∂volume, t ∈ Icc a b → deriv (fun s ↦ (γ s).a) t = 0 := by
      have hnot_S : ∀ᵐ t ∂volume, t ∉ S := by
        rw [ae_iff, show {t : ℝ | ¬ t ∉ S} = S from by ext t; simp]
        exact hS0
      filter_upwards [hnot_S] with t ht hmem
      by_contra ha_ne
      exact ht ⟨hmem, fun hm ↦ ha_ne ((mem_span_engelX2_iff _).mp hm)⟩
    let γt : ℝ → EngelGroup := fun t ↦ (γ a)⁻¹ * γ t
    have hγt_hor : IsEngelHorizontalCurve γt a b := isEngelHorizontalCurve_mul_left (γ a)⁻¹ hγ
    obtain ⟨hAC_t, hae_t⟩ := (isEngelHorizontalCurve_iff hab.le).mp hγt_hor
    have hγt_a0 : ∀ t ∈ Icc a b, (γt t).a = 0 := fun t ht ↦ by
      have hAC_a : AbsolutelyContinuousOnInterval (fun s ↦ (γt s).a) a t :=
        (ac_apply_of_ac hAC_t 0).mono (by
          rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)
      have hftc := hAC_a.integral_deriv_eq_sub
      have hderiv0 : ∫ s in a..t, deriv (fun τ ↦ (γt τ).a) s = 0 := by
        rw [intervalIntegral.integral_of_le ht.1]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hae_a0] with s hs hs_ioc
        have hs_icc : s ∈ Icc a b := ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩
        have heq_a : (fun τ ↦ (γt τ).a) = fun τ ↦ -(γ a).a + (γ τ).a := by
          ext τ; simp [γt]
        rw [heq_a, deriv_const_add, hs hs_icc]
      have ha_a : (γt a).a = 0 := by simp [γt]
      linarith [hftc, hderiv0, ha_a]
    have hae_cd0 : ∀ᵐ t ∂volume, t ∈ Icc a b →
        deriv (fun s ↦ (γt s).c) t = 0 ∧ deriv (fun s ↦ (γt s).d) t = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_t
      filter_upwards [hae_t] with t ht hmem
      obtain ⟨hc', hd'⟩ := ht hmem
      rw [hγt_a0 t hmem] at hc' hd'
      exact ⟨by simpa using hc', by simpa using hd'⟩
    have hγt_c0 : ∀ t ∈ Icc a b, (γt t).c = 0 := fun t ht ↦ by
      have hAC_c : AbsolutelyContinuousOnInterval (fun s ↦ (γt s).c) a t :=
        (ac_apply_of_ac hAC_t 2).mono (by
          rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)
      have hftc := hAC_c.integral_deriv_eq_sub
      have hderiv0 : ∫ s in a..t, deriv (fun τ ↦ (γt τ).c) s = 0 := by
        rw [intervalIntegral.integral_of_le ht.1]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hae_cd0] with s hs hs_ioc
        exact (hs ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩).1
      have hc_a : (γt a).c = 0 := by simp [γt]
      linarith [hftc, hderiv0, hc_a]
    have hγt_d0 : ∀ t ∈ Icc a b, (γt t).d = 0 := fun t ht ↦ by
      have hAC_d : AbsolutelyContinuousOnInterval (fun s ↦ (γt s).d) a t :=
        (ac_apply_of_ac hAC_t 3).mono (by
          rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)
      have hftc := hAC_d.integral_deriv_eq_sub
      have hderiv0 : ∫ s in a..t, deriv (fun τ ↦ (γt τ).d) s = 0 := by
        rw [intervalIntegral.integral_of_le ht.1]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hae_cd0] with s hs hs_ioc
        exact (hs ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩).2
      have hd_a : (γt a).d = 0 := by simp [γt]
      linarith [hftc, hderiv0, hd_a]
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    let η : ℝ → Multiplicative (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ Multiplicative.ofAdd (WithLp.toLp 2 ![(γt t).b])
    have hAC_b : AbsolutelyContinuousOnInterval (fun s ↦ (γt s).b) a b := ac_apply_of_ac hAC_t 1
    have hb_cont : ContinuousOn (fun s ↦ (γt s).b) (Icc a b) := by
      simpa [uIcc_of_le hab.le] using hAC_b.continuousOn
    have hη_cont : ContinuousOn η (Icc a b) := by
      let e1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 ![r]
      have he1 : Continuous e1 :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
      exact he1.comp_continuousOn hb_cont
    let fb_cl : ℝ → ℝ := fun s ↦ (γt (max a (min b s))).b
    let X₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![deriv fb_cl t]
    have hX₂_meas : Measurable X₂ :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.measurable).comp
        (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_deriv fb_cl)
    have hη_pansu : ∀ᵐ t ∂volume, t ∈ Icc a b →
        HasCurvePansuDerivWithinAt η (X₂ t) (Icc a b) t := by
      have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
      have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [hAC_b.ae_differentiableAt, hne_a, hne_b] with t hdiff hta htb ht
      have htIoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
      have hfb_diff : DifferentiableAt ℝ (fun s ↦ (γt s).b) t :=
        hdiff (Icc_subset_uIcc ht)
      have hev_fb : (fun s ↦ (γt s).b) =ᶠ[𝓝 t] fb_cl := by
        filter_upwards [Icc_mem_nhds htIoo.1 htIoo.2] with s hs
        dsimp [fb_cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
      have hd_fb : HasDerivAt (fun s ↦ (γt s).b) (deriv fb_cl t) t := by
        rw [← hev_fb.deriv_eq]; exact hfb_diff.hasDerivAt
      rw [hasCurvePansuDerivWithinAt_def]
      have hsl := tendsto_iff_norm_sub_tendsto_zero.mp
        (hasDerivWithinAt_iff_tendsto_slope.mp (hd_fb.hasDerivWithinAt (s := Icc a b)))
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s ⟨_, hst⟩
      have hsub : s - t ≠ 0 := sub_ne_zero.mpr hst
      have hdist_eq : dist ((η t)⁻¹ * η s) (CarnotGroup.horizontalEmbed ((s - t) • X₂ t)) =
          |(γt s).b - (γt t).b - (s - t) * deriv fb_cl t| := by
        change dist (-(WithLp.toLp 2 ![(γt t).b]) + WithLp.toLp 2 ![(γt s).b])
            ((s - t) • X₂ t) = _
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        have h0 : ((-(WithLp.toLp 2 ![(γt t).b]) + WithLp.toLp 2 ![(γt s).b]) -
            (s - t) • X₂ t).ofLp 0 = (γt s).b - (γt t).b - (s - t) * deriv fb_cl t := by
          simp [X₂]; ring
        rw [Real.norm_eq_abs, h0, sq_abs, Real.sqrt_sq_eq_abs]
      rw [hdist_eq, slope_def_field, Real.norm_eq_abs]
      have halg : ((γt s).b - (γt t).b) / (s - t) - deriv fb_cl t =
          ((γt s).b - (γt t).b - (s - t) * deriv fb_cl t) / (s - t) := by
        field_simp [hsub]
      rw [halg, abs_div]
    have hIcc_pos : 0 < volume (Icc a b) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
    obtain ⟨K, hK_sub, hK_comp, hK_pos, _, hXK_cont, hrem⟩ :=
      exists_compact_whitneyData_of_ae_hasCurvePansuDeriv hη_cont (Subset.refl _) measurableSet_Icc
        hIcc_pos hX₂_meas.aestronglyMeasurable hη_pansu (half_pos (sub_pos.mpr hab))
    obtain ⟨Γ_E, V_E, hVE_cont, hΓE_pansu, hΓE_eq, _⟩ :=
      hasC1HWhitneyExtensionOn_of_isPliableVector
        (fun Y _ ↦ isPliableVector_euclideanSpace Y) K hK_comp η (hη_cont.mono hK_sub)
        X₂ hXK_cont (mapsTo_univ _ _) hrem
    let W : ℝ → ℝ := fun t ↦ (Multiplicative.toAdd (Γ_E t)) 0
    let w : ℝ → ℝ := fun t ↦ (V_E t) 0
    have hw_cont : Continuous w := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp hVE_cont
    have hW_deriv : ∀ t : ℝ, HasDerivAt W (w t) t := fun t ↦ by
      have hp := hΓE_pansu t
      rw [hasCurvePansuDerivWithinAt_def] at hp
      rw [hasDerivAt_iff_tendsto_slope]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnh : 𝓝[Set.univ \ {t}] t = 𝓝[≠] t := by
        congr 1; ext s; simp
      rw [hnh] at hp
      refine hp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hst
      have hsub : s - t ≠ 0 := sub_ne_zero.mpr hst
      have hdist_eq : dist ((Γ_E t)⁻¹ * Γ_E s) (CarnotGroup.horizontalEmbed ((s - t) • V_E t)) =
          |W s - W t - (s - t) * w t| := by
        change dist (-(Multiplicative.toAdd (Γ_E t)) + Multiplicative.toAdd (Γ_E s))
            ((s - t) • V_E t) = _
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        have h0 : ((-(Multiplicative.toAdd (Γ_E t)) + Multiplicative.toAdd (Γ_E s)) -
            (s - t) • V_E t).ofLp 0 = W s - W t - (s - t) * w t := by
          simp [W, w]; ring
        rw [Real.norm_eq_abs, h0, sq_abs, Real.sqrt_sq_eq_abs]
      rw [hdist_eq, slope_def_field, Real.norm_eq_abs]
      have halg : (W s - W t) / (s - t) - w t = (W s - W t - (s - t) * w t) / (s - t) := by
        field_simp [hsub]
      rw [halg, abs_div]
    let Γ : ℝ → EngelGroup := fun t ↦ γ a * ⟨0, W t, 0, 0⟩
    have hΓ_coords_deriv : ∀ t : ℝ, HasDerivAt (HomogeneousGroup.coords ∘ Γ)
        (CarnotGroup.leftTransDiff (G := EngelGroup)
          (HomogeneousGroup.coords (Γ t)) (engelHorVec 0 (w t))) t := fun t ↦ by
      rw [engel_leftTransDiff_apply, hasDerivAt_pi]
      intro i
      have hΓa : (Γ t).a = (γ a).a := by simp [Γ]
      fin_cases i
      · change HasDerivAt (fun _ : ℝ ↦ (γ a).a + 0) 0 t
        simpa using hasDerivAt_const t (γ a).a
      · change HasDerivAt (fun s : ℝ ↦ (γ a).b + W s) (w t) t
        simpa using (hW_deriv t).const_add (γ a).b
      · change HasDerivAt (fun s : ℝ ↦ (γ a).c + 0 + (γ a).a * W s) ((Γ t).a * w t) t
        rw [hΓa, add_zero]
        exact ((hW_deriv t).const_mul (γ a).a).const_add (γ a).c
      · change HasDerivAt (fun s : ℝ ↦ (γ a).d + 0 + (γ a).a * 0 +
            (1 / 2 : ℝ) * (γ a).a ^ 2 * W s) ((1 / 2 : ℝ) * (Γ t).a ^ 2 * w t) t
        rw [hΓa, add_zero, mul_zero, add_zero]
        exact ((hW_deriv t).const_mul ((1 / 2 : ℝ) * (γ a).a ^ 2)).const_add (γ a).d
    have hΓ_diff : Differentiable ℝ (HomogeneousGroup.coords ∘ Γ) :=
      fun t ↦ (hΓ_coords_deriv t).differentiableAt
    have hΓ_cd : ContDiff ℝ 1 (HomogeneousGroup.coords ∘ Γ) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨hΓ_diff, ?_⟩
      rw [show deriv (HomogeneousGroup.coords ∘ Γ) = fun t ↦
          CarnotGroup.leftTransDiff (G := EngelGroup)
            (HomogeneousGroup.coords (Γ t)) (engelHorVec 0 (w t)) from
        funext fun t ↦ (hΓ_coords_deriv t).deriv]
      have hw_vel : Continuous (fun t ↦ engelHorVec 0 (w t)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, hw_cont])
      exact ((CarnotGroup.contDiff_leftTransDiff (G := EngelGroup)).continuous.comp
        hΓ_diff.continuous).clm_apply hw_vel
    have hΓ_c1h : IsC1Horizontal (Icc a b) Γ :=
      ⟨hΓ_cd.contDiffOn, fun t _ ↦ ⟨engelHorVec 0 (w t), (hΓ_coords_deriv t).hasDerivWithinAt⟩⟩
    have hK_eq : K ⊆ {t ∈ Icc a b | Γ t = γ t} := fun t htK ↦ by
      have htIcc : t ∈ Icc a b := hK_sub htK
      refine ⟨htIcc, ?_⟩
      have hWt : W t = (γt t).b := by
        have hGe := hΓE_eq htK
        exact congrFun (congrArg WithLp.ofLp (congrArg Multiplicative.toAdd hGe)) 0
      have hγt_eq : (⟨0, (γt t).b, 0, 0⟩ : EngelGroup) = γt t := by
        ext <;> simp [hγt_a0 t htIcc, hγt_c0 t htIcc, hγt_d0 t htIcc]
      change γ a * ⟨0, W t, 0, 0⟩ = γ t
      rw [hWt, hγt_eq]
      simp [γt]
    exact ⟨Γ, hΓ_c1h, hK_pos.trans_le (measure_mono hK_eq)⟩

/-- Negative answer to the unit-interval intersection question: there does **not** exist a
horizontal curve `γ : ℝ → EngelGroup` on `[0, 1]` that disagrees a.e. on `[0, 1]` with every
$C^1_H$ horizontal curve `Γ`. -/
theorem not_exists_engelHorizontalCurve_ae_ne_all_c1Horizontal :
    ¬ ∃ γ : ℝ → EngelGroup, IsEngelHorizontalCurve γ 0 1 ∧
      ∀ Γ : ℝ → EngelGroup, IsC1Horizontal (Icc 0 1) Γ →
        volume {t ∈ Icc (0 : ℝ) 1 | Γ t ≠ γ t} = 1 := by
  rintro ⟨γ, hγ, hne⟩
  obtain ⟨Γ, hΓ, hpos⟩ := exists_c1Horizontal_measure_inter_pos zero_lt_one hγ
  have hΓ_cont : ContinuousOn Γ (Icc 0 1) := by
    have hc : ContinuousOn (HomogeneousGroup.coords ∘ Γ) (Icc 0 1) := hΓ.1.continuousOn
    exact (HomogeneousGroup.coords.symm.continuous.comp_continuousOn hc).congr fun t _ ↦
      (HomogeneousGroup.coords.symm_apply_apply (Γ t)).symm
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hhor := (isEngelHorizontalCurve_iff_isHorizontalCurveOn zero_le_one).mp hγ
    simpa [uIcc_of_le zero_le_one] using hhor.continuousOn
  let E₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | Γ t = γ t}
  let E₂ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | Γ t ≠ γ t}
  have hE₁_closed : IsClosed E₁ := by
    rw [show E₁ = Icc (0 : ℝ) 1 ∩ (fun t ↦ dist (Γ t) (γ t)) ⁻¹' {0} by
      ext t; simp [E₁, dist_eq_zero]]
    exact (continuous_dist.comp_continuousOn
      (hΓ_cont.prodMk hγ_cont)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hE₁_meas : MeasurableSet E₁ := hE₁_closed.measurableSet
  have hE₂_meas : MeasurableSet E₂ := by
    have heq : E₂ = Icc (0 : ℝ) 1 \ E₁ := by
      ext t; simp only [Set.mem_sdiff, E₁, E₂, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ht, hne⟩ ↦ ⟨ht, fun h ↦ hne h.2⟩,
        fun ⟨ht, hnot⟩ ↦ ⟨ht, fun h ↦ hnot ⟨ht, h⟩⟩⟩
    rw [heq]; exact measurableSet_Icc.diff hE₁_meas
  have hsum : volume E₁ + volume E₂ = volume (Icc (0 : ℝ) 1) := by
    have hun : E₁ ∪ E₂ = Icc (0 : ℝ) 1 := by
      ext t; simp only [mem_union, E₁, E₂, Set.mem_ofPred_eq]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h],
        fun h ↦ by by_cases hEq : Γ t = γ t; exacts [Or.inl ⟨h, hEq⟩, Or.inr ⟨h, hEq⟩]⟩
    rw [← hun]
    have hdisj : Disjoint E₁ E₂ :=
      Set.disjoint_left.mpr fun t (h1 : t ∈ E₁) (h2 : t ∈ E₂) ↦ h2.2 h1.2
    exact (measure_union hdisj hE₂_meas).symm
  have hvol_Icc : volume (Icc (0 : ℝ) 1) = 1 := by simp
  rw [hvol_Icc, hne Γ hΓ] at hsum
  have hlt1 : (1 : ℝ≥0∞) < volume E₁ + 1 := by
    calc (1 : ℝ≥0∞) = 0 + 1 := (zero_add 1).symm
      _ < volume E₁ + 1 := ENNReal.add_lt_add_right ENNReal.one_ne_top hpos
  rw [hsum] at hlt1
  exact lt_irrefl (1 : ℝ≥0∞) hlt1

/-! ### 4. Intended-Domain Non-Smooth Horizontal Witness on `EngelGroup` -/

/-- Explicit piecewise horizontal corner curve on `EngelGroup` moving along `X₁` on `[0, 1/2]` and
along `X₂` on `[1/2, 1]`, jointly witnessing the non-vacuous non-`span{X₂}` velocity locus and
positive-measure intersection hypotheses while failing to be $C^1_H$. -/
@[expose] def engelCornerCurve (t : ℝ) : EngelGroup :=
  if t ≤ 1 / 2 then ⟨t, 0, 0, 0⟩
  else ⟨1 / 2, t - 1 / 2, (1 / 2 : ℝ) * (t - 1 / 2), (1 / 8 : ℝ) * (t - 1 / 2)⟩

theorem engelCornerCurve_def (t : ℝ) :
    engelCornerCurve t =
      if t ≤ 1 / 2 then ⟨t, 0, 0, 0⟩
      else ⟨1 / 2, t - 1 / 2, (1 / 2 : ℝ) * (t - 1 / 2), (1 / 8 : ℝ) * (t - 1 / 2)⟩ := rfl

@[grind =]
theorem engelCornerCurve_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    engelCornerCurve t = ⟨t, 0, 0, 0⟩ := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[grind =]
theorem engelCornerCurve_of_gt {t : ℝ} (ht : 1 / 2 < t) :
    engelCornerCurve t = ⟨1 / 2, t - 1 / 2, (1 / 2 : ℝ) * (t - 1 / 2), (1 / 8 : ℝ) * (t - 1 / 2)⟩ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

@[grind =]
theorem engelCornerCurve_one_half : engelCornerCurve (1 / 2) = ⟨1 / 2, 0, 0, 0⟩ :=
  engelCornerCurve_of_le le_rfl

@[simp]
private theorem engelCornerCurve_two_inv : engelCornerCurve (2⁻¹ : ℝ) = ⟨1 / 2, 0, 0, 0⟩ := by
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, engelCornerCurve_one_half]

/-- `engelCornerCurve` is an absolutely continuous horizontal curve on `[0, 1]` in `EngelGroup`. -/
theorem isEngelHorizontalCurve_engelCornerCurve :
    IsEngelHorizontalCurve engelCornerCurve 0 1 := by
  have hlip_i : ∀ i : Fin 4, LipschitzWith 1 (fun t : ℝ ↦ engelCoords (engelCornerCurve t) i) := by
    intro i
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_or_gt t₁ (1 / 2) with h1 | h1 <;> rcases le_or_gt t₂ (1 / 2) with h2 | h2
    · fin_cases i
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_le h2]
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_le h2]
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_le h2]
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_le h2]
    · have h12 : |t₁ - t₂| = t₂ - t₁ := by
        rw [abs_of_neg (sub_neg.mpr (h1.trans_lt h2))]; ring
      have h2' : |t₂ - 2⁻¹| = t₂ - 2⁻¹ := abs_of_pos (by linarith : 0 < t₂ - 2⁻¹)
      fin_cases i
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_gt h2, h12, abs_le]
        constructor <;> linarith
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_gt h2, h12, abs_le]
        constructor <;> linarith
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_gt h2, h12, h2']
        linarith
      · simp [engelCornerCurve_of_le h1, engelCornerCurve_of_gt h2, h12, h2']
        linarith
    · have h12 : |t₁ - t₂| = t₁ - t₂ := abs_of_pos (sub_pos.mpr (h2.trans_lt h1))
      have h1' : |t₁ - 2⁻¹| = t₁ - 2⁻¹ := abs_of_pos (by linarith : 0 < t₁ - 2⁻¹)
      fin_cases i
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_le h2, h12, abs_le]
        constructor <;> linarith
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_le h2, h12, abs_le]
        constructor <;> linarith
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_le h2, h12, h1']
        linarith
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_le h2, h12, h1']
        linarith
    · fin_cases i
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_gt h2]
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_gt h2, sub_sub_sub_cancel_right]
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_gt h2, ← mul_sub, abs_mul]
        linarith [abs_nonneg (t₁ - t₂)]
      · simp [engelCornerCurve_of_gt h1, engelCornerCurve_of_gt h2, ← mul_sub, abs_mul]
        linarith [abs_nonneg (t₁ - t₂)]
  have hAC : AbsolutelyContinuousOnInterval (engelCoords ∘ engelCornerCurve) 0 1 :=
    ac_pi_iff.mpr fun i ↦ (hlip_i i).lipschitzOnWith.absolutelyContinuousOnInterval
  rw [isEngelHorizontalCurve_iff zero_le_one]
  refine ⟨hAC, ?_⟩
  have hne : ∀ᵐ t ∂volume, t ≠ (1 / 2 : ℝ) := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hne] with t ht _
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : ∀ (f : EngelGroup → ℝ) (g : ℝ → ℝ),
        (∀ s < (1 / 2 : ℝ), f (engelCornerCurve s) = g s) →
        deriv (fun s ↦ f (engelCornerCurve s)) t = deriv g t := fun f g hg ↦
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio (1 / 2), Iio_mem_nhds hlt, hg⟩).deriv_eq
    rw [hev EngelGroup.b (fun _ ↦ 0) (fun s hs ↦ by simp [engelCornerCurve_of_le hs.le]),
      hev EngelGroup.c (fun _ ↦ 0) (fun s hs ↦ by simp [engelCornerCurve_of_le hs.le]),
      hev EngelGroup.d (fun _ ↦ 0) (fun s hs ↦ by simp [engelCornerCurve_of_le hs.le])]
    simp
  · have hev : ∀ (f : EngelGroup → ℝ) (g : ℝ → ℝ),
        (∀ s > (1 / 2 : ℝ), f (engelCornerCurve s) = g s) →
        deriv (fun s ↦ f (engelCornerCurve s)) t = deriv g t := fun f g hg ↦
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi (1 / 2), Ioi_mem_nhds hgt, hg⟩).deriv_eq
    rw [hev EngelGroup.b (fun s ↦ s - 1 / 2) (fun s hs ↦ by simp [engelCornerCurve_of_gt hs]),
      hev EngelGroup.c (fun s ↦ (1 / 2 : ℝ) * (s - 1 / 2))
        (fun s hs ↦ by simp [engelCornerCurve_of_gt hs]),
      hev EngelGroup.d (fun s ↦ (1 / 8 : ℝ) * (s - 1 / 2))
        (fun s hs ↦ by simp [engelCornerCurve_of_gt hs]),
      engelCornerCurve_of_gt hgt]
    have hb' : deriv (fun s : ℝ ↦ s - 1 / 2) t = 1 :=
      ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).deriv
    have hc' : deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - 1 / 2)) t = 1 / 2 := by simp
    have hd' : deriv (fun s : ℝ ↦ (1 / 8 : ℝ) * (s - 1 / 2)) t = 1 / 8 := by simp
    rw [hb', hc', hd']
    norm_num

/-- On `[0, 1]`, the non-`span{X₂}` velocity locus of `engelCornerCurve` contains `(0, 1/2)` and
hence has positive measure (`> 0`). -/
theorem volume_engelCornerCurve_notMem_span_engelX2_pos :
    0 < volume {t ∈ Icc (0 : ℝ) 1 |
      engelHorVec (deriv (fun s ↦ (engelCornerCurve s).a) t)
          (deriv (fun s ↦ (engelCornerCurve s).b) t) ∉
        Submodule.span ℝ {engelHorVec 0 1}} := by
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ {t ∈ Icc (0 : ℝ) 1 |
      engelHorVec (deriv (fun s ↦ (engelCornerCurve s).a) t)
          (deriv (fun s ↦ (engelCornerCurve s).b) t) ∉
        Submodule.span ℝ {engelHorVec 0 1}} := by
    intro t ht
    refine ⟨⟨ht.1.le, ht.2.le.trans (by norm_num)⟩, ?_⟩
    rw [mem_span_engelX2_iff, engelHorVec_apply_zero]
    have hev : (fun s ↦ (engelCornerCurve s).a) =ᶠ[𝓝 t] fun s ↦ s :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio (1 / 2), Iio_mem_nhds ht.2, fun s hs ↦ by
        simp [engelCornerCurve_of_le hs.le]⟩
    rw [hev.deriv_eq, deriv_id'']
    exact one_ne_zero
  have hpos : 0 < volume (Ioo (0 : ℝ) (1 / 2)) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; norm_num
  exact hpos.trans_le (measure_mono hsub)

/-- `engelCornerCurve` is **not** $C^1_H$ on `[0, 1]` because its first coordinate has left slope
`1` and right slope `0` at `t = 1 / 2`. -/
theorem not_isC1Horizontal_engelCornerCurve : ¬ IsC1Horizontal (Icc 0 1) engelCornerCurve := by
  intro hc1h
  have hdiff : DifferentiableWithinAt ℝ (HomogeneousGroup.coords ∘ engelCornerCurve)
      (Icc 0 1) (1 / 2) :=
    (hc1h.1.differentiableOn one_ne_zero) (1 / 2) (by constructor <;> norm_num)
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hdiff_at : DifferentiableAt ℝ (HomogeneousGroup.coords ∘ engelCornerCurve) (1 / 2) :=
    hdiff.differentiableAt hmem
  have hdiff_a : DifferentiableAt ℝ (fun s ↦ (engelCornerCurve s).a) (1 / 2) := by
    let pr0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
    exact (pr0.differentiableAt.comp (1 / 2) hdiff_at).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hL : HasDerivWithinAt (fun s ↦ (engelCornerCurve s).a) 1 (Iic (1 / 2 : ℝ)) (1 / 2) :=
    (hasDerivAt_id (1 / 2 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ by simp [engelCornerCurve_of_le hs]) (by simp)
  have hR : HasDerivWithinAt (fun s ↦ (engelCornerCurve s).a) 0 (Ici (1 / 2 : ℝ)) (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs with rfl | hgt
        · simp
        · simp [engelCornerCurve_of_gt hgt])
      (by simp)
  have h1 : deriv (fun s ↦ (engelCornerCurve s).a) (1 / 2) = 1 :=
    (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)).eq_deriv _ hdiff_a.hasDerivAt.hasDerivWithinAt hL
  have h0 : deriv (fun s ↦ (engelCornerCurve s).a) (1 / 2) = 0 :=
    (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)).eq_deriv _ hdiff_a.hasDerivAt.hasDerivWithinAt hR
  linarith

end Papers.arxiv_2505_14678

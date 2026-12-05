module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Papers.arxiv_2504_04117.SteepAndCyl

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Open Neighborhoods of Compact Purely Unrectifiable Sets

This file formalizes the uniform pure unrectifiability property of compact purely `1`-unrectifiable
sets in finite-dimensional real normed spaces from Dymond and Maleva, *Extreme
non-differentiability of typical Lipschitz mappings* (`arXiv:2504.04117`): every compact purely
`1`-unrectifiable subset `E` of a finite-dimensional real normed Borel space `X` admits, for every
nonzero continuous linear functional `T : StrongDual ℝ X` and every `ε > 0`, an open neighborhood
`G ⊇ E` whose `1`-dimensional Hausdorff measure along every Lipschitz curve in the `ε`-cone of `T`
is at most `ε`.

## Main declarations

- `exists_open_compact_pu_coneCurveLengthSup_le`: for a compact purely
  `1`-unrectifiable set `E ⊆ X`, a nonzero functional `T : StrongDual ℝ X`, and `ε > 0`, there
  exists an open set `G ⊇ E` such that `μH[1] (G ∩ range γ) ≤ ENNReal.ofReal ε` for every Lipschitz
  curve `γ : ℝ → X` whose derivative lies almost everywhere in the `ε`-cone of `T`.
- `exists_open_compact_pu_coneCurveLengthSup_le'`: supremum formulation bounding
  `coneCurveLengthSup G T ε ≤ ENNReal.ofReal ε`.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{thm:compact_pu}`: `exists_open_compact_pu_coneCurveLengthSup_le`,
    `exists_open_compact_pu_coneCurveLengthSup_le'`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2504_04117

section ProjIccHelpers

private lemma coe_projIcc_eq_ite {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    (projIcc a b hab z : ℝ) = if z ≤ a then a else if b ≤ z then b else z := by
  by_cases hza : z ≤ a
  · simp [projIcc_of_le_left hab hza, hza]
  · by_cases hbz : b ≤ z
    · simp [projIcc_of_right_le hab hbz, hza, hbz]
    · have hz : z ∈ Icc a b := ⟨le_of_not_ge hza, le_of_not_ge hbz⟩
      simp [projIcc_of_mem hab hz, hza, hbz]

private lemma sub_coe_projIcc_mono {a b : ℝ} (hab : a ≤ b) {x y : ℝ} (hxy : x ≤ y) :
    x - (projIcc a b hab x : ℝ) ≤ y - (projIcc a b hab y : ℝ) := by
  rw [coe_projIcc_eq_ite hab x, coe_projIcc_eq_ite hab y]
  split_ifs <;> linarith

private lemma lipschitzWith_projIcc {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith 1 (projIcc a b hab) := by
  have hle : ∀ {x y : ℝ}, x ≤ y → dist (projIcc a b hab x) (projIcc a b hab y) ≤ 1 * dist x y := by
    intro x y hxy
    change |(projIcc a b hab x : ℝ) - (projIcc a b hab y : ℝ)| ≤ 1 * |x - y|
    have hm : (projIcc a b hab x : ℝ) ≤ (projIcc a b hab y : ℝ) := monotone_projIcc hab hxy
    rw [one_mul, abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
      neg_sub, coe_projIcc_eq_ite hab x, coe_projIcc_eq_ite hab y]
    split_ifs <;> linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases le_total x y with h | h
  · exact hle h
  · rw [dist_comm, dist_comm x y]; exact hle h

end ProjIccHelpers

section ConeIntervalHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_Icc_eq_closure_range_inter {γ : ℝ → X} (hγ : Continuous γ)
    {T : StrongDual ℝ X} (hmono : Monotone (T ∘ γ)) {M : ℝ} {t₀ : ℝ}
    (hs₀_MM : T (γ t₀) ∈ Icc (-M) M) :
    ∃ a b : ℝ, ∃ _ : a ≤ b,
      closure (Set.range (T ∘ γ)) ∩ Icc (-M) M = Icc a b ∧
      Icc a b ⊆ closure (Set.range (T ∘ γ)) := by
  let S : Set ℝ := Set.range (T ∘ γ)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
    rcases le_total t₁ t₂ with ht | ht
    · have hx : (T ∘ γ) t₁ ≤ (T ∘ γ) t₂ := hmono ht
      have hmem := (convex_Icc _ _) (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hc₁ hc₂ hsum
      exact image_subset_range _ _
        (intermediate_value_Icc ht (T.continuous.comp hγ).continuousOn hmem)
    · have hx : (T ∘ γ) t₂ ≤ (T ∘ γ) t₁ := hmono ht
      have hmem := (convex_Icc _ _) (right_mem_Icc.mpr hx) (left_mem_Icc.mpr hx) hc₁ hc₂ hsum
      exact image_subset_range _ _
        (intermediate_value_Icc ht (T.continuous.comp hγ).continuousOn hmem)
  let J : Set ℝ := closure S ∩ Icc (-M) M
  have hJ_comp : IsCompact J := isCompact_Icc.inter_left isClosed_closure
  have hJ_conv : Convex ℝ J := hS_conv.closure.inter (convex_Icc (-M) M)
  have hJ_ne : J.Nonempty := ⟨T (γ t₀), subset_closure ⟨t₀, rfl⟩, hs₀_MM⟩
  let a : ℝ := sInf J
  let b : ℝ := sSup J
  have ha_mem : a ∈ J := hJ_comp.isClosed.csInf_mem hJ_ne hJ_comp.bddBelow
  have hb_mem : b ∈ J := hJ_comp.isClosed.csSup_mem hJ_ne hJ_comp.bddAbove
  have hab : a ≤ b := csInf_le hJ_comp.bddBelow hb_mem
  have hJ_eq : J = Icc a b := Subset.antisymm
    (fun x hx ↦ ⟨csInf_le hJ_comp.bddBelow hx, le_csSup hJ_comp.bddAbove hx⟩)
    (fun x hx ↦ hJ_conv.ordConnected.out ha_mem hb_mem hx)
  exact ⟨a, b, hab, hJ_eq, fun x hx ↦ (hJ_eq.symm ▸ hx).1⟩

end ConeIntervalHelpers

section ReparamHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private lemma norm_sub_le_of_ae_cone {γ : ℝ → X} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {T : StrongDual ℝ X} {ε : ℝ} (hε : 0 < ε) (hT : T ≠ 0)
    (hcone : ∀ᵐ t ∂volume, DifferentiableAt ℝ γ t → ε * ‖deriv γ t‖ * ‖T‖ ≤ T (deriv γ t))
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    ‖γ t₂ - γ t₁‖ ≤ (ε * ‖T‖)⁻¹ * (T (γ t₂) - T (γ t₁)) := by
  have hc_pos : 0 < ε * ‖T‖ := mul_pos hε (norm_pos_iff.mpr hT)
  by_cases hdiff0 : γ t₂ - γ t₁ = 0
  · rw [hdiff0, norm_zero]
    have hacT : AbsolutelyContinuousOnInterval (T ∘ γ) t₁ t₂ :=
      (T.lipschitzWith.comp hγ).lipschitzOnWith.absolutelyContinuousOnInterval
    have hftcT : ∫ t in t₁..t₂, deriv (T ∘ γ) t = T (γ t₂) - T (γ t₁) := hacT.integral_deriv_eq_sub
    have hae_nonneg : ∀ᵐ t ∂volume, 0 ≤ deriv (T ∘ γ) t := by
      filter_upwards [hγ.ae_differentiableAt_real, hcone] with t ht hct
      have hcomp : HasDerivAt (T ∘ γ) (T (deriv γ t)) t :=
        HasFDerivAt.comp_hasDerivAt t (T.hasFDerivAt (x := γ t)) ht.hasDerivAt
      rw [hcomp.deriv]
      exact (mul_nonneg (mul_nonneg hε.le (norm_nonneg _)) (norm_nonneg T)).trans (hct ht)
    have hint : 0 ≤ T (γ t₂) - T (γ t₁) :=
      hftcT ▸ intervalIntegral.integral_nonneg_of_ae hle hae_nonneg
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) hint
  · obtain ⟨w, hw_norm, hw_apply⟩ := exists_dual_vector ℝ (γ t₂ - γ t₁)
      (norm_ne_zero_iff.mpr hdiff0)
    have hac_w : AbsolutelyContinuousOnInterval (w ∘ γ) t₁ t₂ :=
      (w.lipschitzWith.comp hγ).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_T : AbsolutelyContinuousOnInterval (T ∘ γ) t₁ t₂ :=
      (T.lipschitzWith.comp hγ).lipschitzOnWith.absolutelyContinuousOnInterval
    have hftc_w : ∫ t in t₁..t₂, deriv (w ∘ γ) t = w (γ t₂) - w (γ t₁) :=
      hac_w.integral_deriv_eq_sub
    have hftc_T : ∫ t in t₁..t₂, deriv (T ∘ γ) t = T (γ t₂) - T (γ t₁) :=
      hac_T.integral_deriv_eq_sub
    have hae_le : ∀ᵐ t ∂volume, deriv (w ∘ γ) t ≤ (ε * ‖T‖)⁻¹ * deriv (T ∘ γ) t := by
      filter_upwards [hγ.ae_differentiableAt_real, hcone] with t ht hct
      have hcomp_w : HasDerivAt (w ∘ γ) (w (deriv γ t)) t :=
        HasFDerivAt.comp_hasDerivAt t (w.hasFDerivAt (x := γ t)) ht.hasDerivAt
      have hcomp_T : HasDerivAt (T ∘ γ) (T (deriv γ t)) t :=
        HasFDerivAt.comp_hasDerivAt t (T.hasFDerivAt (x := γ t)) ht.hasDerivAt
      rw [hcomp_w.deriv, hcomp_T.deriv]
      have hw_le : w (deriv γ t) ≤ ‖deriv γ t‖ := by
        calc
          w (deriv γ t) ≤ ‖w (deriv γ t)‖ := le_abs_self _
          _ ≤ ‖w‖ * ‖deriv γ t‖ := w.le_opNorm _
          _ = ‖deriv γ t‖ := by rw [hw_norm, one_mul]
      have hc_le : ‖deriv γ t‖ ≤ (ε * ‖T‖)⁻¹ * T (deriv γ t) := by
        rw [le_inv_mul_iff₀ hc_pos]
        have := hct ht
        linarith
      exact hw_le.trans hc_le
    have hint_le : (∫ t in t₁..t₂, deriv (w ∘ γ) t) ≤
        ∫ t in t₁..t₂, (ε * ‖T‖)⁻¹ * deriv (T ∘ γ) t :=
      intervalIntegral.integral_mono_ae_restrict hle hac_w.intervalIntegrable_deriv
        (hac_T.intervalIntegrable_deriv.const_mul _) (ae_restrict_of_ae hae_le)
    rw [intervalIntegral.integral_const_mul, hftc_w, hftc_T, ← map_sub, hw_apply] at hint_le
    exact hint_le

private lemma exists_dual_preimage_one_le_inv_norm {T : StrongDual ℝ X} (hT : T ≠ 0) :
    ∃ u : X, T u = 1 ∧ ‖u‖ ≤ ‖T‖⁻¹ := by
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hcomp_sph : IsCompact (Metric.closedBall (0 : X) 1) := isCompact_closedBall 0 1
  obtain ⟨v, hv_ball, hv_max⟩ := hcomp_sph.exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ T.continuous.continuousOn
  have hTv_eq : T v = ‖T‖ := by
    refine le_antisymm ?_ ?_
    · calc
        T v ≤ ‖T v‖ := le_abs_self _
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left
          (by simpa [Metric.mem_closedBall] using hv_ball) hT_pos.le
        _ = ‖T‖ := mul_one _
    · refine ContinuousLinearMap.opNorm_le_bound T (by
        have h0 : T 0 ≤ T v := hv_max (Metric.mem_closedBall_self zero_le_one)
        simpa using h0) fun x ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hu_mem : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
          simp [Metric.mem_closedBall, norm_smul, inv_mul_cancel₀ hx_pos.ne']
        have hpos : T (‖x‖⁻¹ • x) ≤ T v := hv_max hu_mem
        have hneg : T (-(‖x‖⁻¹ • x)) ≤ T v := hv_max (by
          simpa [Metric.mem_closedBall] using hu_mem)
        rw [map_neg, map_smul, smul_eq_mul] at hneg
        rw [map_smul, smul_eq_mul] at hpos
        have habs : |‖x‖⁻¹ * T x| ≤ T v := abs_le.mpr ⟨by linarith, hpos⟩
        rw [abs_mul, abs_inv, abs_of_pos hx_pos, inv_mul_le_iff₀ hx_pos] at habs
        rwa [Real.norm_eq_abs, mul_comm]
  refine ⟨‖T‖⁻¹ • v, by simp [hTv_eq, inv_mul_cancel₀ hT_pos.ne'], ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hT_pos]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hT_pos.le)
    (by simpa [Metric.mem_closedBall] using hv_ball)

private lemma exists_closure_reparam_of_cone {γ : ℝ → X} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {T : StrongDual ℝ X} {ε : ℝ} (hε : 0 < ε) (hT : T ≠ 0)
    (hcone : ∀ᵐ t ∂volume, DifferentiableAt ℝ γ t → ε * ‖deriv γ t‖ * ‖T‖ ≤ T (deriv γ t)) :
    ∃ ψ₁ : closure (Set.range (T ∘ γ)) → X,
      LipschitzWith ⟨(ε * ‖T‖)⁻¹, inv_nonneg.mpr (mul_pos hε (norm_pos_iff.mpr hT)).le⟩ ψ₁ ∧
      (∀ s : closure (Set.range (T ∘ γ)), T (ψ₁ s) = s.1) ∧
      (∀ t : ℝ, ψ₁ ⟨T (γ t), subset_closure ⟨t, rfl⟩⟩ = γ t) := by
  have hc_pos : 0 < ε * ‖T‖ := mul_pos hε (norm_pos_iff.mpr hT)
  let L : ℝ≥0 := ⟨(ε * ‖T‖)⁻¹, inv_nonneg.mpr hc_pos.le⟩
  have hmono : Monotone (T ∘ γ) := fun a b hab ↦ by
    have h := norm_sub_le_of_ae_cone hγ hε hT hcone hab
    have hnonneg : 0 ≤ (ε * ‖T‖)⁻¹ * (T (γ b) - T (γ a)) := (norm_nonneg _).trans h
    have := (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc_pos)).mp hnonneg
    dsimp; linarith
  have hγ_dist : ∀ t₁ t₂ : ℝ, dist (γ t₁) (γ t₂) ≤ L * dist (T (γ t₁)) (T (γ t₂)) := by
    intro t₁ t₂
    rcases le_total t₁ t₂ with hle | hle
    · have h := norm_sub_le_of_ae_cone hγ hε hT hcone hle
      have hm : T (γ t₁) ≤ T (γ t₂) := hmono hle
      rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
      exact h
    · have h := norm_sub_le_of_ae_cone hγ hε hT hcone hle
      have hm : T (γ t₂) ≤ T (γ t₁) := hmono hle
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm)]
      exact h
  let S : Set ℝ := Set.range (T ∘ γ)
  let ψ₀ : S → X := fun s ↦ γ s.2.choose
  have hψ₀_T : ∀ s : S, T (ψ₀ s) = s.1 := fun s ↦ s.2.choose_spec
  have hψ₀_apply : ∀ t : ℝ, ψ₀ ⟨T (γ t), t, rfl⟩ = γ t := fun t ↦ by
    apply dist_le_zero.mp
    refine (hγ_dist (⟨T (γ t), t, rfl⟩ : S).2.choose t).trans ?_
    have hEq : T (ψ₀ ⟨T (γ t), t, rfl⟩) = T (γ t) := hψ₀_T ⟨T (γ t), t, rfl⟩
    dsimp only [ψ₀] at hEq
    simp [hEq]
  have hψ₀_lip : LipschitzWith L ψ₀ := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    have h1 : T (γ s₁.2.choose) = s₁.1 := hψ₀_T s₁
    have h2 : T (γ s₂.2.choose) = s₂.1 := hψ₀_T s₂
    calc
      dist (ψ₀ s₁) (ψ₀ s₂)
          ≤ L * dist (T (γ s₁.2.choose)) (T (γ s₂.2.choose)) := hγ_dist _ _
      _ = L * dist s₁ s₂ := by rw [h1, h2]; rfl
  let ι : S → closure S := Set.inclusion subset_closure
  have hι_iso : Isometry ι := fun _ _ ↦ rfl
  have hι_ui : IsUniformInducing ι := hι_iso.isUniformInducing
  have hι_dense : DenseRange ι := fun x ↦ mem_closure_iff.mpr fun V hV hxV ↦ by
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨y, hyW, hyS⟩ := mem_closure_iff.mp x.2 W hW_open hxV
    exact ⟨⟨y, subset_closure hyS⟩, hyW, ⟨⟨y, hyS⟩, rfl⟩⟩
  let ψ₁ : closure S → X := (hι_ui.isDenseInducing hι_dense).extend ψ₀
  have hψ₁_uc : UniformContinuous ψ₁ :=
    uniformContinuous_uniformly_extend hι_ui hι_dense hψ₀_lip.uniformContinuous
  have hψ₁_eq : ∀ s : S, ψ₁ (ι s) = ψ₀ s :=
    uniformly_extend_of_ind hι_ui hι_dense hψ₀_lip.uniformContinuous
  have hψ₁_cont : Continuous ψ₁ := hψ₁_uc.continuous
  have hψ₁_lip : LipschitzWith L ψ₁ := fun x y ↦ by
    have hmul : Continuous fun r : ℝ≥0∞ ↦ (L : ℝ≥0∞) * r :=
      ENNReal.continuous_const_mul ENNReal.coe_ne_top
    let P : Set (closure S × closure S) := {p | edist (ψ₁ p.1) (ψ₁ p.2) ≤ L * edist p.1 p.2}
    have hclosed : IsClosed P :=
      isClosed_le (continuous_edist.comp (hψ₁_cont.prodMap hψ₁_cont)) (hmul.comp continuous_edist)
    have hsub : Set.range (Prod.map ι ι) ⊆ P := by
      rintro _ ⟨⟨s₁, s₂⟩, rfl⟩
      change edist (ψ₁ (ι s₁)) (ψ₁ (ι s₂)) ≤ L * edist (ι s₁) (ι s₂)
      simpa only [hψ₁_eq, hι_iso.edist_eq] using hψ₀_lip s₁ s₂
    have hd_prod : DenseRange (Prod.map ι ι) := hι_dense.prodMap hι_dense
    exact closure_minimal hsub hclosed (by rw [hd_prod.closure_eq]; exact mem_univ (x, y))
  have hTψ₁ : ∀ s : closure S, T (ψ₁ s) = s.1 := fun s ↦ by
    let Q : Set (closure S) := {z | T (ψ₁ z) = z.1}
    have hQ_closed : IsClosed Q :=
      isClosed_eq (T.continuous.comp hψ₁_cont) continuous_subtype_val
    have hQ_sub : Set.range ι ⊆ Q := by
      rintro _ ⟨z, rfl⟩; change T (ψ₁ (ι z)) = z.1; rw [hψ₁_eq, hψ₀_T]
    exact closure_minimal hQ_sub hQ_closed (by rw [hι_dense.closure_eq]; exact mem_univ s)
  exact ⟨ψ₁, hψ₁_lip, hTψ₁, fun t ↦ (hψ₁_eq ⟨T (γ t), t, rfl⟩).trans (hψ₀_apply t)⟩

private lemma exists_reparam_Icc_of_cone {γ : ℝ → X} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    {T : StrongDual ℝ X} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : T ≠ 0)
    (hcone : ∀ᵐ t ∂volume, DifferentiableAt ℝ γ t → ε * ‖deriv γ t‖ * ‖T‖ ≤ T (deriv γ t))
    {R M : ℝ} (hM : ‖T‖ * R < M)
    (hne : (Metric.closedBall (0 : X) R ∩ Set.range γ).Nonempty) :
    ∃ η : Icc (-M) M → X,
      LipschitzWith ⟨(ε * ‖T‖)⁻¹, inv_nonneg.mpr (mul_pos hε (norm_pos_iff.mpr hT)).le⟩ η ∧
      (∀ s : Icc (-M) M, T (η s) = s.1) ∧
      (∀ s : Icc (-M) M, ‖η s‖ ≤ R + 2 * (ε * ‖T‖)⁻¹ * M) ∧
      Metric.closedBall (0 : X) R ∩ Set.range γ ⊆ Set.range η := by
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hc_pos : 0 < ε * ‖T‖ := mul_pos hε hT_pos
  let L : ℝ≥0 := ⟨(ε * ‖T‖)⁻¹, inv_nonneg.mpr hc_pos.le⟩
  obtain ⟨z₀, hz₀_ball, t₀, rfl⟩ := hne
  have hγt₀_norm : ‖γ t₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₀_ball
  have hTγt₀_abs : |T (γ t₀)| < M :=
    (Real.norm_eq_abs _).symm.trans_le (T.le_opNorm (γ t₀))
      |>.trans (mul_le_mul_of_nonneg_left hγt₀_norm hT_pos.le) |>.trans_lt hM
  obtain ⟨u, hTu, hu_norm⟩ := exists_dual_preimage_one_le_inv_norm hT
  have hu_le_L : ‖u‖ ≤ (L : ℝ) := hu_norm.trans <|
    (inv_le_inv₀ hT_pos hc_pos).mpr (mul_le_of_le_one_left hT_pos.le hε1)
  obtain ⟨ψ₁, hψ₁_lip, hTψ₁, hψ₁_γ⟩ := exists_closure_reparam_of_cone hγ hε hT hcone
  have hmono : Monotone (T ∘ γ) := fun t₁ t₂ hle ↦ by
    have h := (norm_nonneg _).trans (norm_sub_le_of_ae_cone hγ hε hT hcone hle)
    have := (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc_pos)).mp h
    dsimp; linarith
  have hs₀_MM : T (γ t₀) ∈ Icc (-M) M :=
    ⟨neg_le_of_abs_le hTγt₀_abs.le, le_of_abs_le hTγt₀_abs.le⟩
  obtain ⟨a, b, hab, hJ_eq, hIcc_sub_cl⟩ :=
    exists_Icc_eq_closure_range_inter hγ.continuous hmono hs₀_MM
  let η : Icc (-M) M → X := fun s ↦
    ψ₁ ⟨(projIcc a b hab s.1 : ℝ), hIcc_sub_cl (projIcc a b hab s.1).2⟩ +
      (s.1 - (projIcc a b hab s.1 : ℝ)) • u
  have hη_of_mem_J : ∀ (s : ℝ) (hsM : s ∈ Icc (-M) M)
      (hscl : s ∈ closure (Set.range (T ∘ γ))), η ⟨s, hsM⟩ = ψ₁ ⟨s, hscl⟩ := fun s hsM hscl ↦ by
    have hs_ab : s ∈ Icc a b := hJ_eq ▸ ⟨hscl, hsM⟩
    have hp : (projIcc a b hab s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hab hs_ab)
    dsimp only [η]
    have hsub : (⟨(projIcc a b hab s : ℝ), hIcc_sub_cl (projIcc a b hab s).2⟩ :
        closure (Set.range (T ∘ γ))) = ⟨s, hscl⟩ := Subtype.ext hp
    rw [hsub, hp, sub_self, zero_smul, add_zero]
  have hη_lip : LipschitzWith L η := by
    have hle_case : ∀ {s₁ s₂ : Icc (-M) M}, s₁.1 ≤ s₂.1 → dist (η s₁) (η s₂) ≤ L * dist s₁ s₂ := by
      intro s₁ s₂ hs
      let p₁ : ℝ := (projIcc a b hab s₁.1 : ℝ)
      let p₂ : ℝ := (projIcc a b hab s₂.1 : ℝ)
      have hp : p₁ ≤ p₂ := monotone_projIcc hab hs
      have hq : s₁.1 - p₁ ≤ s₂.1 - p₂ := sub_coe_projIcc_mono hab hs
      have hdiff : η s₂ - η s₁ =
          (ψ₁ ⟨p₂, hIcc_sub_cl (projIcc a b hab s₂.1).2⟩ -
            ψ₁ ⟨p₁, hIcc_sub_cl (projIcc a b hab s₁.1).2⟩) +
            ((s₂.1 - p₂) - (s₁.1 - p₁)) • u := by
        dsimp only [η, p₁, p₂]; module
      have hψ_le : ‖ψ₁ ⟨p₂, hIcc_sub_cl (projIcc a b hab s₂.1).2⟩ -
          ψ₁ ⟨p₁, hIcc_sub_cl (projIcc a b hab s₁.1).2⟩‖ ≤ (L : ℝ) * (p₂ - p₁) := by
        rw [← dist_eq_norm]
        refine (hψ₁_lip.dist_le_mul _ _).trans_eq ?_
        change (L : ℝ) * dist p₂ p₁ = (L : ℝ) * (p₂ - p₁)
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp)]
      have hu_le : ‖((s₂.1 - p₂) - (s₁.1 - p₁)) • u‖ ≤
          (L : ℝ) * ((s₂.1 - p₂) - (s₁.1 - p₁)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq), mul_comm]
        exact mul_le_mul_of_nonneg_right hu_le_L (sub_nonneg.mpr hq)
      rw [dist_comm, dist_eq_norm, hdiff]
      calc
        ‖(ψ₁ ⟨p₂, hIcc_sub_cl (projIcc a b hab s₂.1).2⟩ -
              ψ₁ ⟨p₁, hIcc_sub_cl (projIcc a b hab s₁.1).2⟩) +
            ((s₂.1 - p₂) - (s₁.1 - p₁)) • u‖
            ≤ ‖ψ₁ ⟨p₂, hIcc_sub_cl (projIcc a b hab s₂.1).2⟩ -
                ψ₁ ⟨p₁, hIcc_sub_cl (projIcc a b hab s₁.1).2⟩‖ +
              ‖((s₂.1 - p₂) - (s₁.1 - p₁)) • u‖ := norm_add_le _ _
        _ ≤ (L : ℝ) * (p₂ - p₁) + (L : ℝ) * ((s₂.1 - p₂) - (s₁.1 - p₁)) := add_le_add hψ_le hu_le
        _ = (L : ℝ) * (s₂.1 - s₁.1) := by ring
        _ = (L : ℝ) * dist s₁ s₂ := by
          congr 1; symm
          change dist s₁.1 s₂.1 = s₂.1 - s₁.1
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    rcases le_total s₁.1 s₂.1 with h | h
    · exact hle_case h
    · rw [dist_comm, dist_comm s₁ s₂]; exact hle_case h
  refine ⟨η, hη_lip, ?_, ?_, ?_⟩
  · intro s
    dsimp only [η]
    rw [map_add, map_smul, hTψ₁, hTu, smul_eq_mul, mul_one, add_sub_cancel]
  · intro s
    let s₀' : Icc (-M) M := ⟨T (γ t₀), hs₀_MM⟩
    have hη_s₀ : η s₀' = γ t₀ :=
      (hη_of_mem_J (T (γ t₀)) hs₀_MM (subset_closure ⟨t₀, rfl⟩)).trans (hψ₁_γ t₀)
    have hdist_s : dist s s₀' ≤ 2 * M := by
      change |s.1 - T (γ t₀)| ≤ 2 * M
      have hs_abs : |s.1| ≤ M := abs_le.mpr s.2
      calc
        |s.1 - T (γ t₀)| ≤ |s.1| + |T (γ t₀)| := abs_sub _ _
        _ ≤ M + M := add_le_add hs_abs hTγt₀_abs.le
        _ = 2 * M := by ring
    calc
      ‖η s‖ ≤ ‖η s₀'‖ + dist (η s) (η s₀') := by
        rw [dist_eq_norm]
        have h := norm_add_le (η s₀') (η s - η s₀')
        rwa [add_sub_cancel] at h
      _ ≤ R + (L : ℝ) * dist s s₀' :=
        add_le_add (hη_s₀.symm ▸ hγt₀_norm) (hη_lip.dist_le_mul s s₀')
      _ ≤ R + (L : ℝ) * (2 * M) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist_s L.2)
      _ = R + 2 * (ε * ‖T‖)⁻¹ * M := by
        change R + (ε * ‖T‖)⁻¹ * (2 * M) = R + 2 * (ε * ‖T‖)⁻¹ * M
        ring
  · rintro _ ⟨hx_ball, t, rfl⟩
    have hxt_norm : ‖γ t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
    have hTt_abs : |T (γ t)| ≤ M :=
      ((Real.norm_eq_abs _).symm.trans_le (T.le_opNorm (γ t))
        |>.trans (mul_le_mul_of_nonneg_left hxt_norm hT_pos.le)).trans hM.le
    have hsM : T (γ t) ∈ Icc (-M) M := ⟨neg_le_of_abs_le hTt_abs, le_of_abs_le hTt_abs⟩
    exact ⟨⟨T (γ t), hsM⟩, (hη_of_mem_J (T (γ t)) hsM (subset_closure ⟨t, rfl⟩)).trans (hψ₁_γ t)⟩

end ReparamHelpers

section PreimageVolumeHelper

variable {X : Type*} [PseudoMetricSpace X]

private lemma tendsto_volume_inter_preimage_zero {E : Set X} (hE_closed : IsClosed E) {M : ℝ}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {ζk : ℕ → ℝ → X} (hζk_cont : ∀ k, Continuous (ζk k))
    {ζlim : ℝ → X} (hζ_lim : ∀ s : ℝ, Tendsto (fun k ↦ ζk k s) atTop (𝓝 (ζlim s)))
    (hvol_Slim : volume {s ∈ Icc (-M) M | ζlim s ∈ E} = 0) :
    Tendsto
      (fun k ↦ volume (Icc (-M) M ∩ ζk k ⁻¹' (⋃ y ∈ E, Metric.ball y (((φ k : ℝ) + 1)⁻¹))))
      atTop (𝓝 0) := by
  let Gseq : ℕ → Set X := fun n ↦ ⋃ y ∈ E, Metric.ball y (((n : ℝ) + 1)⁻¹)
  have hG_open : ∀ n, IsOpen (Gseq n) := fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  let Sk : ℕ → Set ℝ := fun k ↦ Icc (-M) M ∩ ζk k ⁻¹' Gseq (φ k)
  have hSk_meas : ∀ k, MeasurableSet (Sk k) := fun k ↦
    isClosed_Icc.measurableSet.inter ((hG_open (φ k)).preimage (hζk_cont k)).measurableSet
  let Um : ℕ → Set ℝ := fun m ↦ ⋃ j ≥ m, Sk j
  have hUm_meas : ∀ m, MeasurableSet (Um m) :=
    fun m ↦ MeasurableSet.biUnion (to_countable _) fun j _ ↦ hSk_meas j
  have hUm_anti : Antitone Um := fun m₁ m₂ hm x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j, hm.trans hj, hxj⟩
  have hUm_fin : volume (Um 0) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne
      (measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left))
  have hiInter_sub : (⋂ m, Um m) ⊆ {s ∈ Icc (-M) M | ζlim s ∈ E} := fun s hs ↦ by
    have hfreq : ∃ᶠ k in atTop, s ∈ Sk k := by
      rw [Filter.frequently_atTop]
      intro m
      obtain ⟨j, hjm, hsj⟩ := mem_iUnion₂.mp (mem_iInter.mp hs m)
      exact ⟨j, hjm, hsj⟩
    obtain ⟨k₀, hk₀⟩ := hfreq.exists
    refine ⟨hk₀.1, ?_⟩
    rw [← hE_closed.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    have hev1 : ∀ᶠ k in atTop, dist (ζlim s) (ζk k s) < δ / 2 := by
      simpa [dist_comm] using Metric.tendsto_nhds.mp (hζ_lim s) (δ / 2) (half_pos hδ)
    have h1 : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hev2 : ∀ᶠ k in atTop, ((φ k : ℝ) + 1)⁻¹ < δ / 2 :=
      (tendsto_inv_atTop_zero.comp h1).eventually (gt_mem_nhds (half_pos hδ))
    obtain ⟨k, hsk, hd1, hd2⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
    obtain ⟨y, hyE, hzy⟩ := mem_iUnion₂.mp hsk.2
    refine ⟨y, hyE, ?_⟩
    calc
      dist (ζlim s) y ≤ dist (ζlim s) (ζk k s) + dist (ζk k s) y := dist_triangle _ _ _
      _ < δ / 2 + ((φ k : ℝ) + 1)⁻¹ := add_lt_add hd1 (Metric.mem_ball.mp hzy)
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ
  have hInter_zero : volume (⋂ m, Um m) = 0 := measure_mono_null hiInter_sub hvol_Slim
  have hUm_tendsto : Tendsto (fun m ↦ volume (Um m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hInter_zero] using
      tendsto_measure_iInter_atTop (fun m ↦ (hUm_meas m).nullMeasurableSet) hUm_anti ⟨0, hUm_fin⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUm_tendsto
    (fun _ ↦ zero_le) fun k ↦ measure_mono fun x hx ↦ mem_iUnion₂.mpr ⟨k, le_rfl, hx⟩

end PreimageVolumeHelper

section CompactPurelyUnrectifiable

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

private lemma volume_preimage_eq_zero_of_purelyUnrectifiable_one {E : Set X}
    (hE_pu : PurelyUnrectifiable 1 E) {T : StrongDual ℝ X} {M : ℝ} {L : ℝ≥0} {ζ : ℝ → X}
    (hζ_lip : LipschitzWith L ζ) (hTζ : ∀ s ∈ Icc (-M) M, T (ζ s) = s) :
    volume {s ∈ Icc (-M) M | ζ s ∈ E} = 0 := by
  let Slim : Set ℝ := {s ∈ Icc (-M) M | ζ s ∈ E}
  let g1 : EuclideanSpace ℝ (Fin 1) → X := fun v ↦ ζ (v 0)
  have hg1_lip : LipschitzWith L g1 := by
    have hcoord : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
      LipschitzWith.of_dist_le_mul fun v w ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - w) 0
    have hc := hζ_lip.comp hcoord
    rwa [mul_one] at hc
  have hpu_g1 : μH[1] (E ∩ Set.range g1) = 0 := by
    rw [← Measure.euclideanHausdorffMeasure_one]
    exact (MeasureTheory.purelyUnrectifiable_iff_forall_lipschitzWith_univ.mp hE_pu) g1 L hg1_lip
  have himg_sub : ζ '' Slim ⊆ E ∩ Set.range g1 := by
    rintro _ ⟨s, ⟨_, hsE⟩, rfl⟩
    exact ⟨hsE, EuclideanSpace.single 0 s, by simp [g1]⟩
  have hμ_img : μH[1] (ζ '' Slim) = 0 := measure_mono_null himg_sub hpu_g1
  have hT_img : T '' (ζ '' Slim) = Slim := by
    ext s; simp only [mem_image]
    exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rwa [hTζ t ht.1],
      fun hs ↦ ⟨ζ s, ⟨s, hs, rfl⟩, hTζ s hs.1⟩⟩
  have hle_T := T.lipschitzWith.hausdorffMeasure_image_le (d := 1) zero_le_one (ζ '' Slim)
  rw [hT_img, hμ_img, mul_zero, hausdorffMeasure_real, nonpos_iff_eq_zero] at hle_T
  exact hle_T

private lemma exists_open_compact_pu_coneCurveLengthSup_le_of_le_one {E : Set X}
    (hE_comp : IsCompact E) (hE_pu : PurelyUnrectifiable 1 E) {T : StrongDual ℝ X} (hT : T ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : Set X, IsOpen G ∧ E ⊆ G ∧
      ∀ (γ : ℝ → X) (K : ℝ≥0), LipschitzWith K γ →
        (∀ᵐ t ∂volume, DifferentiableAt ℝ γ t → ε * ‖deriv γ t‖ * ‖T‖ ≤ T (deriv γ t)) →
        μH[1] (G ∩ Set.range γ) ≤ ENNReal.ofReal ε := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact ⟨∅, isOpen_empty, Subset.rfl, fun _ _ _ _ ↦ by simp⟩
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hc_pos : 0 < ε * ‖T‖ := mul_pos hε hT_pos
  let L : ℝ≥0 := ⟨(ε * ‖T‖)⁻¹, inv_nonneg.mpr hc_pos.le⟩
  obtain ⟨R₀, hER₀⟩ := hE_comp.isBounded.subset_closedBall (0 : X)
  let R : ℝ := max R₀ 0 + 1
  have hR_nonneg : 0 ≤ R := by positivity
  let M : ℝ := ‖T‖ * R + 1
  have hM_pos : 0 < M := by positivity
  have hMM : -M ≤ M := by linarith
  have hM_gt : ‖T‖ * R < M := lt_add_one _
  let Gseq : ℕ → Set X := fun n ↦ ⋃ y ∈ E, Metric.ball y (((n : ℝ) + 1)⁻¹)
  have hG_open : ∀ n, IsOpen (Gseq n) := fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hEG : ∀ n, E ⊆ Gseq n := fun _ y hy ↦
    mem_biUnion hy (Metric.mem_ball_self (inv_pos.mpr (by positivity)))
  have hG_ball : ∀ n, Gseq n ⊆ Metric.closedBall (0 : X) R := fun n z hz ↦ by
    obtain ⟨y, hyE, hzy⟩ := mem_iUnion₂.mp hz
    have hy_R₀ : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hER₀ hyE
    have hy_norm : ‖y‖ ≤ max R₀ 0 := hy_R₀.trans (le_max_left R₀ 0)
    have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖z‖ ≤ ‖y‖ + dist z y := by
      rw [dist_eq_norm]
      have h := norm_add_le y (z - y)
      rwa [add_sub_cancel] at h
    have hlt : dist z y < ((n : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hzy
    dsimp [R]; linarith
  by_contra hnot
  push Not at hnot
  have hex_curve : ∀ n : ℕ, ∃ (γ : ℝ → X) (K : ℝ≥0), LipschitzWith K γ ∧
      (∀ᵐ t ∂volume, DifferentiableAt ℝ γ t → ε * ‖deriv γ t‖ * ‖T‖ ≤ T (deriv γ t)) ∧
      ENNReal.ofReal ε < μH[1] (Gseq n ∩ Set.range γ) :=
    fun n ↦ hnot (Gseq n) (hG_open n) (hEG n)
  choose γn Kn hγn_lip hγn_cone hγn_gt using hex_curve
  have hne_n : ∀ n, (Metric.closedBall (0 : X) R ∩ Set.range (γn n)).Nonempty := fun n ↦ by
    by_contra hempty
    have hsub : Gseq n ∩ Set.range (γn n) = ∅ := eq_empty_iff_forall_notMem.mpr fun z ⟨hzG, hzr⟩ ↦
      not_nonempty_iff_eq_empty.mp hempty |>.subset ⟨hG_ball n hzG, hzr⟩
    have h0 := hγn_gt n
    rw [hsub, measure_empty] at h0
    exact not_lt_zero h0
  choose ηn hηn_lip hTηn hηn_norm hηn_sub using fun n ↦
    exists_reparam_Icc_of_cone (hγn_lip n) hε hε1 hT (hγn_cone n) hM_gt (hne_n n)
  let I := Icc (-M) M
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let Rbig : ℝ := R + 2 * (ε * ‖T‖)⁻¹ * M
  let fn : ℕ → I →ᵇ X := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨ηn n, (hηn_lip n).continuous⟩
  let A : Set (I →ᵇ X) := Set.range fn
  have hA_in : ∀ (f : I →ᵇ X) (s : I), f ∈ A → f s ∈ Metric.closedBall (0 : X) Rbig := by
    rintro _ s ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hηn_norm n s
  have hA_equi : Equicontinuous ((↑) : A → I → X) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ (L : ℝ) * r) ?_ _ fun s₁ s₂ f ↦ ?_
    · have hcont : Continuous (fun r : ℝ ↦ (L : ℝ) * r) := continuous_const.mul continuous_id
      simpa [mul_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    · obtain ⟨n, hfn⟩ := f.2
      rw [← hfn]; exact (hηn_lip n).dist_le_mul s₁ s₂
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : X) Rbig) A hA_in hA_equi
  obtain ⟨flim, _, φ, hφ_mono, hφ_lim⟩ := hA_comp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hpt_lim : ∀ s : I, Tendsto (fun k ↦ ηn (φ k) s) atTop (𝓝 (flim s)) := fun s ↦
    (BoundedContinuousFunction.evalCLM ℝ s).continuous.continuousAt.tendsto.comp hφ_lim
  let ζk : ℕ → ℝ → X := fun k ↦ IccExtend hMM (ηn (φ k))
  let ζlim : ℝ → X := IccExtend hMM flim
  have hζk_lip : ∀ k, LipschitzWith L (ζk k) := fun k ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      refine ((hηn_lip (φ k)).dist_le_mul _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ L.2
      simpa using (lipschitzWith_projIcc hMM).dist_le_mul x y
  have hζ_lim : ∀ s : ℝ, Tendsto (fun k ↦ ζk k s) atTop (𝓝 (ζlim s)) :=
    fun s ↦ hpt_lim (projIcc (-M) M hMM s)
  have hζlim_lip : LipschitzWith L ζlim := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦
    le_of_tendsto ((hζ_lim s₁).dist (hζ_lim s₂))
      (Eventually.of_forall fun k ↦ (hζk_lip k).dist_le_mul s₁ s₂)
  have hTζlim : ∀ s ∈ Icc (-M) M, T (ζlim s) = s := fun s hs ↦ by
    have hp : projIcc (-M) M hMM s = ⟨s, hs⟩ := projIcc_of_mem hMM hs
    have hlimT : Tendsto (fun k ↦ T (ηn (φ k) ⟨s, hs⟩)) atTop (𝓝 (T (flim ⟨s, hs⟩))) :=
      T.continuous.continuousAt.tendsto.comp (hpt_lim ⟨s, hs⟩)
    simp only [hTηn] at hlimT
    dsimp [ζlim, IccExtend]; rw [hp]
    exact tendsto_nhds_unique hlimT tendsto_const_nhds
  have hvol_Slim : volume {s ∈ Icc (-M) M | ζlim s ∈ E} = 0 :=
    volume_preimage_eq_zero_of_purelyUnrectifiable_one hE_pu hζlim_lip hTζlim
  let Sk : ℕ → Set ℝ := fun k ↦ Icc (-M) M ∩ ζk k ⁻¹' Gseq (φ k)
  have hSk_tendsto : Tendsto (fun k ↦ volume (Sk k)) atTop (𝓝 0) :=
    tendsto_volume_inter_preimage_zero hE_comp.isClosed hφ_mono
      (fun k ↦ (hζk_lip k).continuous) hζ_lim hvol_Slim
  have hmul_tendsto : Tendsto (fun k ↦ (L : ℝ≥0∞) * volume (Sk k)) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hSk_tendsto (Or.inr ENNReal.coe_ne_top)
  obtain ⟨k, hk_lt⟩ :=
    ((hmul_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
  have hle_k : μH[1] (Gseq (φ k) ∩ Set.range (γn (φ k))) ≤ (L : ℝ≥0∞) * volume (Sk k) := by
    have hsub1 : Gseq (φ k) ∩ Set.range (γn (φ k)) ⊆ Gseq (φ k) ∩ Set.range (ηn (φ k)) := by
      intro z ⟨hzG, hzr⟩
      exact ⟨hzG, hηn_sub (φ k) ⟨hG_ball (φ k) hzG, hzr⟩⟩
    have himg_eq : Gseq (φ k) ∩ Set.range (ηn (φ k)) = ζk k '' Sk k := by
      ext z
      simp only [Sk, ζk, IccExtend, Function.comp_apply, mem_inter_iff, mem_range, mem_image,
        mem_preimage]
      constructor
      · rintro ⟨hzG, s, rfl⟩
        exact ⟨s.1, ⟨s.2, by simpa [projIcc_val hMM s] using hzG⟩, by simp [projIcc_val hMM s]⟩
      · rintro ⟨t, ⟨htM, htG⟩, rfl⟩
        exact ⟨htG, projIcc (-M) M hMM t, rfl⟩
    calc
      μH[1] (Gseq (φ k) ∩ Set.range (γn (φ k)))
          ≤ μH[1] (Gseq (φ k) ∩ Set.range (ηn (φ k))) := measure_mono hsub1
      _ = μH[1] (ζk k '' Sk k) := by rw [himg_eq]
      _ ≤ (L : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Sk k) :=
        (hζk_lip k).hausdorffMeasure_image_le zero_le_one (Sk k)
      _ = (L : ℝ≥0∞) * volume (Sk k) := by rw [ENNReal.rpow_one, hausdorffMeasure_real]
  exact not_lt.mpr hle_k (lt_trans hk_lt (hγn_gt (φ k)))

/-- Every compact purely `1`-unrectifiable subset `E` of a finite-dimensional real normed Borel
space `X` admits, for every nonzero continuous linear functional `T : StrongDual ℝ X` and every
`ε > 0`, an open neighborhood `G ⊇ E` such that `μH[1] (G ∩ range γ) ≤ ENNReal.ofReal ε` for every
Lipschitz curve `γ : ℝ → X` whose derivative lies almost everywhere in the `ε`-cone of `T`. -/
theorem exists_open_compact_pu_coneCurveLengthSup_le {E : Set X} (hE_comp : IsCompact E)
    (hE_pu : PurelyUnrectifiable 1 E) {T : StrongDual ℝ X} (hT : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set X, IsOpen G ∧ E ⊆ G ∧
      ∀ (γ : ℝ → X) (K : ℝ≥0), LipschitzWith K γ →
        (∀ᵐ t ∂volume, DifferentiableAt ℝ γ t → ε * ‖deriv γ t‖ * ‖T‖ ≤ T (deriv γ t)) →
        μH[1] (G ∩ Set.range γ) ≤ ENNReal.ofReal ε := by
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨G, hG_open, hEG, hG_est⟩ :=
    exists_open_compact_pu_coneCurveLengthSup_le_of_le_one hE_comp hE_pu hT hε₀_pos hε₀_le1
  refine ⟨G, hG_open, hEG, fun γ K hK hcone ↦ ?_⟩
  refine (hG_est γ K hK ?_).trans (ENNReal.ofReal_le_ofReal hε₀_le)
  filter_upwards [hcone] with t ht hdiff
  calc
    ε₀ * ‖deriv γ t‖ * ‖T‖ ≤ ε * ‖deriv γ t‖ * ‖T‖ := by
      gcongr
    _ ≤ T (deriv γ t) := ht hdiff

/-- Supremum form of `exists_open_compact_pu_coneCurveLengthSup_le`: every compact
purely `1`-unrectifiable subset `E` of `X` admits an open neighborhood `G ⊇ E` with
`coneCurveLengthSup G T ε ≤ ENNReal.ofReal ε`. -/
theorem exists_open_compact_pu_coneCurveLengthSup_le' {E : Set X} (hE_comp : IsCompact E)
    (hE_pu : PurelyUnrectifiable 1 E) {T : StrongDual ℝ X} (hT : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set X, IsOpen G ∧ E ⊆ G ∧ coneCurveLengthSup G T ε ≤ ENNReal.ofReal ε := by
  obtain ⟨G, hG_open, hEG, hG_est⟩ :=
    exists_open_compact_pu_coneCurveLengthSup_le hE_comp hE_pu hT hε
  exact ⟨G, hG_open, hEG,
    coneCurveLengthSup_le_iff.mpr fun γ ⟨K, hK⟩ hcone ↦ hG_est γ K hK (Eventually.of_forall hcone)⟩

end CompactPurelyUnrectifiable

end Papers.arxiv_2504_04117

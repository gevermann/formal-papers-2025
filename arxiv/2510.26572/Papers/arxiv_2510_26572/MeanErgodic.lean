module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.Besicovitch

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Group.CountableAction

/-!
# Mean Ergodic Theorem in `L¹(μ)` Along Arbitrary Left Følner Sequences

This module establishes the von Neumann / amenable mean ergodic theorem in `L¹(μ)` along any
left Følner sequence `F` (`tendsto_l1_folnerAverage_of_ergodicSMul`), used in the proof of
Theorem 2.6 (`\label{thm:Besicovitch-quasi-genericity-and-ergodicity}`) of `arXiv:2510.26572`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

section MeanErgodic

private lemma smulMeasurePreserving {G X : Type*} [MeasurableSpace X] [SMul G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] (g : G) :
    MeasurePreserving (g • · : X → X) μ μ where
  measurable := measurable_const_smul g
  map_eq := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul g) hs]
    exact SMulInvariantMeasure.measure_preimage_smul g hs

private noncomputable def koopmanOp {G X : Type*} [MeasurableSpace X] [SMul G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] (g : G) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (smulMeasurePreserving μ g)

private lemma koopmanOp_ae_eq {G X : Type*} [MeasurableSpace X] [SMul G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    (g : G) (u : Lp ℝ 2 μ) :
    ((koopmanOp μ g u : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun y ↦ (u : X → ℝ) (g • y) :=
  Lp.coeFn_compMeasurePreserving u (smulMeasurePreserving μ g)

private lemma koopmanOp_inv_koopmanOp {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    (g : G) (u : Lp ℝ 2 μ) :
    koopmanOp μ g (koopmanOp μ g⁻¹ u) = u := by
  refine Lp.ext_iff.mpr ?_
  have hz2_shift := (smulMeasurePreserving μ g).quasiMeasurePreserving.ae (koopmanOp_ae_eq μ g⁻¹ u)
  filter_upwards [koopmanOp_ae_eq μ g (koopmanOp μ g⁻¹ u), hz2_shift] with z hz1 hz2
  rw [hz1, hz2, inv_smul_smul]

private lemma koopmanOp_mul {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    (g₁ g₂ : G) (u : Lp ℝ 2 μ) :
    koopmanOp μ g₁ (koopmanOp μ g₂ u) = koopmanOp μ (g₂ * g₁) u := by
  refine Lp.ext_iff.mpr ?_
  have hz2_shift :=
    (smulMeasurePreserving μ g₁).quasiMeasurePreserving.ae (koopmanOp_ae_eq μ g₂ u)
  filter_upwards [koopmanOp_ae_eq μ g₁ (koopmanOp μ g₂ u), hz2_shift,
    koopmanOp_ae_eq μ (g₂ * g₁) u] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, mul_smul]

private noncomputable def invariantSubmodule (G X : Type*) [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] :
    Submodule ℝ (Lp ℝ 2 μ) :=
  ⨅ g : G, LinearMap.ker ((koopmanOp μ g).toLinearMap - LinearMap.id)

private noncomputable def coboundarySubmodule (G X : Type*) [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] :
    Submodule ℝ (Lp ℝ 2 μ) :=
  ⨆ g : G, LinearMap.range ((koopmanOp μ g⁻¹).toLinearMap - LinearMap.id)

private lemma isClosed_invariantSubmodule (G X : Type*) [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] :
    IsClosed (invariantSubmodule G X μ : Set (Lp ℝ 2 μ)) := by
  have heq : (invariantSubmodule G X μ : Set (Lp ℝ 2 μ)) =
      ⋂ g : G, (LinearMap.ker ((koopmanOp μ g).toLinearMap - LinearMap.id) : Set (Lp ℝ 2 μ)) := by
    ext v; simp [invariantSubmodule]
  rw [heq]
  refine isClosed_iInter fun g ↦ ?_
  exact isClosed_eq ((koopmanOp μ g).continuous.sub continuous_id) continuous_const

private lemma coboundarySubmodule_orthogonal_eq (G X : Type*) [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ] :
    (coboundarySubmodule G X μ)ᗮ = invariantSubmodule G X μ := by
  ext y
  simp only [coboundarySubmodule, invariantSubmodule, Submodule.mem_orthogonal,
    Submodule.mem_iSup, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro hy g
    have horth : ∀ x : Lp ℝ 2 μ, inner ℝ ((koopmanOp μ g⁻¹) x - x) y = 0 := fun x ↦
      hy _ ((Submodule.mem_iSup _).mp
        (Submodule.mem_iSup_of_mem g (LinearMap.mem_range.mpr ⟨x, rfl⟩)))
    apply eq_of_sub_eq_zero
    dsimp only [LinearMap.sub_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap]
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have h1 := horth ((koopmanOp μ g) y - y)
    have hiso : inner ℝ ((koopmanOp μ g⁻¹) ((koopmanOp μ g) y - y)) y =
        inner ℝ ((koopmanOp μ g) y - y) ((koopmanOp μ g) y) := by
      calc inner ℝ ((koopmanOp μ g⁻¹) ((koopmanOp μ g) y - y)) y
          = inner ℝ ((koopmanOp μ g) ((koopmanOp μ g⁻¹) ((koopmanOp μ g) y - y)))
              ((koopmanOp μ g) y) := ((koopmanOp μ g).inner_map_map _ _).symm
        _ = inner ℝ ((koopmanOp μ g) y - y) ((koopmanOp μ g) y) := by
            rw [koopmanOp_inv_koopmanOp]
    have h2 := horth y
    have hinner1 := inner_sub_left (𝕜 := ℝ)
      ((koopmanOp μ g⁻¹) ((koopmanOp μ g) y - y)) ((koopmanOp μ g) y - y) y
    have hinner2 := inner_sub_left (𝕜 := ℝ) ((koopmanOp μ g) y) y ((koopmanOp μ g) y)
    have hinner3 := inner_sub_right (𝕜 := ℝ) ((koopmanOp μ g) y - y) ((koopmanOp μ g) y) y
    linarith
  · intro hy w hw
    let N : Submodule ℝ (Lp ℝ 2 μ) :=
      { carrier := {w : Lp ℝ 2 μ | inner ℝ w y = 0}
        zero_mem' := by
          change inner ℝ 0 y = 0
          exact inner_zero_left y
        add_mem' := fun ha hb ↦ by
          change inner ℝ (_ + _) y = 0
          rw [inner_add_left, ha, hb, add_zero]
        smul_mem' := fun c _ ha ↦ by
          change inner ℝ (c • _) y = 0
          rw [inner_smul_left, ha, mul_zero] }
    refine hw N fun g _ hx ↦ ?_
    rcases hx with ⟨x, hx_eq⟩
    rw [← hx_eq]
    change inner ℝ ((koopmanOp μ g⁻¹) x - x) y = 0
    have hiso : inner ℝ ((koopmanOp μ g⁻¹) x) y = inner ℝ x ((koopmanOp μ g) y) := by
      calc inner ℝ ((koopmanOp μ g⁻¹) x) y
          = inner ℝ ((koopmanOp μ g) ((koopmanOp μ g⁻¹) x)) ((koopmanOp μ g) y) :=
            ((koopmanOp μ g).inner_map_map _ _).symm
        _ = inner ℝ x ((koopmanOp μ g) y) := by rw [koopmanOp_inv_koopmanOp]
    have hyg : (koopmanOp μ g) y = y := hy g
    rw [inner_sub_left, hiso, hyg, sub_self]

private noncomputable def projVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [CompleteSpace K] (w : H) : H :=
  K.starProjection w

private lemma projVec_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [CompleteSpace K] (w : H) :
    projVec K w ∈ K :=
  Submodule.starProjection_apply_mem K w

private lemma sub_projVec_mem_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [CompleteSpace K] (w : H) :
    w - projVec K w ∈ Kᗮ :=
  Submodule.sub_starProjection_mem_orthogonal w

private lemma mem_closure_coboundary_of_mem_orthogonal {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] (μ : Measure X)
    [SMulInvariantMeasure G X μ] {w : Lp ℝ 2 μ}
    (hw : w ∈ (invariantSubmodule G X μ)ᗮ) :
    w ∈ closure (coboundarySubmodule G X μ : Set (Lp ℝ 2 μ)) := by
  let K : Submodule ℝ (Lp ℝ 2 μ) := (coboundarySubmodule G X μ).topologicalClosure
  have : CompleteSpace K :=
    (coboundarySubmodule G X μ).isClosed_topologicalClosure.completeSpace_coe
  have hw₀_K : projVec K w ∈ K := projVec_mem K w
  let w₀ : Lp ℝ 2 μ := projVec K w
  let w₁ : Lp ℝ 2 μ := w - w₀
  have hw₁_Korth : w₁ ∈ Kᗮ := sub_projVec_mem_orthogonal K w
  have hw₁_I : w₁ ∈ invariantSubmodule G X μ := by
    rw [← coboundarySubmodule_orthogonal_eq]
    exact Submodule.orthogonal_le (Submodule.le_topologicalClosure _) hw₁_Korth
  have h1 : inner ℝ w w₁ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hw₁_I hw
  have h2 : inner ℝ w₀ w₁ = 0 := Submodule.inner_right_of_mem_orthogonal hw₀_K hw₁_Korth
  have hw₁_zero : w₁ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    dsimp [w₁]
    rw [inner_sub_left]
    linarith
  have hw_eq : w = w₀ := sub_eq_zero.mp hw₁_zero
  rw [hw_eq]
  exact hw₀_K

private lemma ae_eq_integral_of_mem_invariantSubmodule {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}
    [IsProbabilityMeasure μ] [ErgodicSMul G X μ] {v₀ : Lp ℝ 2 μ}
    (hv₀ : v₀ ∈ invariantSubmodule G X μ) :
    ∀ᵐ y ∂μ, (v₀ : X → ℝ) y = ∫ z, (v₀ : X → ℝ) z ∂μ := by
  have hinv_v₀ : ∀ g : G, ∀ᵐ y ∂μ, (v₀ : X → ℝ) (g • y) = (v₀ : X → ℝ) y := by
    intro g
    have hUg : koopmanOp μ g v₀ = v₀ := by
      simp only [invariantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv₀
      exact hv₀ g
    filter_upwards [koopmanOp_ae_eq μ g v₀, Lp.ext_iff.mp hUg] with y hy1 hy2
    rw [← hy1]
    exact hy2
  have hhalf : ∀ (c : ℝ), c < ∫ z, (v₀ : X → ℝ) z ∂μ → ∀ᵐ y ∂μ, c < (v₀ : X → ℝ) y := by
    intro c hc
    have hnull : NullMeasurableSet {y : X | c < (v₀ : X → ℝ) y} μ :=
      nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable v₀).aemeasurable
    have hae_inv : ∀ g : G, (g • ·) ⁻¹' {y : X | c < (v₀ : X → ℝ) y} =ᵐ[μ]
        {y : X | c < (v₀ : X → ℝ) y} := fun g ↦ by
      filter_upwards [hinv_v₀ g] with y hy
      simp [hy]
    obtain ⟨s, hs_mem, hs_sub⟩ :=
      MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq G (μ := μ) hnull hae_inv
    by_cases hT : True ∈ s
    · filter_upwards [hs_mem] with y hy
      exact of_eq_true (hs_sub hy hT)
    · exfalso
      have hle_c : (v₀ : X → ℝ) ≤ᵐ[μ] fun _ ↦ c := by
        filter_upwards [hs_mem] with y hy
        exact le_of_not_gt fun hlt ↦ hT (eq_true hlt ▸ hy)
      have hint_le : ∫ z, (v₀ : X → ℝ) z ∂μ ≤ c := by
        calc ∫ z, (v₀ : X → ℝ) z ∂μ
            ≤ ∫ _z : X, c ∂μ :=
              integral_mono_ae ((Lp.memLp v₀).integrable one_le_two) (integrable_const c) hle_c
          _ = c := by simp
      linarith
  have hhalf' : ∀ (c : ℝ), ∫ z, (v₀ : X → ℝ) z ∂μ < c → ∀ᵐ y ∂μ, (v₀ : X → ℝ) y < c := by
    intro c hc
    have hnull : NullMeasurableSet {y : X | (v₀ : X → ℝ) y < c} μ :=
      nullMeasurableSet_lt (Lp.aestronglyMeasurable v₀).aemeasurable aemeasurable_const
    have hae_inv : ∀ g : G, (g • ·) ⁻¹' {y : X | (v₀ : X → ℝ) y < c} =ᵐ[μ]
        {y : X | (v₀ : X → ℝ) y < c} := fun g ↦ by
      filter_upwards [hinv_v₀ g] with y hy
      simp [hy]
    obtain ⟨s, hs_mem, hs_sub⟩ :=
      MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq G (μ := μ) hnull hae_inv
    by_cases hT : True ∈ s
    · filter_upwards [hs_mem] with y hy
      exact of_eq_true (hs_sub hy hT)
    · exfalso
      have hge_c : (fun _ : X ↦ c) ≤ᵐ[μ] (v₀ : X → ℝ) := by
        filter_upwards [hs_mem] with y hy
        exact le_of_not_gt fun hlt ↦ hT (eq_true hlt ▸ hy)
      have hint_ge : c ≤ ∫ z, (v₀ : X → ℝ) z ∂μ := by
        calc c = ∫ _z : X, c ∂μ := by simp
          _ ≤ ∫ z, (v₀ : X → ℝ) z ∂μ :=
              integral_mono_ae (integrable_const c) ((Lp.memLp v₀).integrable one_le_two) hge_c
      linarith
  have hlow : ∀ᵐ y ∂μ, ∀ k : ℕ,
      (∫ z, (v₀ : X → ℝ) z ∂μ) - 1 / ((k : ℝ) + 1) < (v₀ : X → ℝ) y :=
    ae_all_iff.mpr fun k ↦ hhalf _ (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  have hhigh : ∀ᵐ y ∂μ, ∀ k : ℕ,
      (v₀ : X → ℝ) y < (∫ z, (v₀ : X → ℝ) z ∂μ) + 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦ hhalf' _ (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  filter_upwards [hlow, hhigh] with y hly hhy
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (hhy k).le.trans (add_le_add_right hk.le _)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have := (hly k).le
    linarith

private noncomputable def folnerAvgOp {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    (F : Finset G) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
  (F.card : ℝ)⁻¹ • ∑ h ∈ F, (koopmanOp μ h).toLinearMap

private lemma folnerAvgOp_apply {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    (F : Finset G) (u : Lp ℝ 2 μ) :
    folnerAvgOp μ F u = (F.card : ℝ)⁻¹ • ∑ h ∈ F, koopmanOp μ h u := by
  simp [folnerAvgOp, LinearMap.sum_apply]

private lemma tendsto_folnerAverage_coboundary_zero {G X : Type*} [Group G] [DecidableEq G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ] {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {r : Lp ℝ 2 μ} (hr : r ∈ coboundarySubmodule G X μ) :
    Tendsto (fun n ↦ folnerAvgOp μ (F n) r) atTop (𝓝 0) := by
  let Nsub : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {u : Lp ℝ 2 μ | Tendsto (fun n ↦ folnerAvgOp μ (F n) u) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
        change Tendsto (fun n ↦ folnerAvgOp μ (F n) (u₁ + u₂)) atTop (𝓝 0)
        simp_rw [map_add]
        simpa using hu₁.add hu₂
      smul_mem' := fun c {u} hu ↦ by
        change Tendsto (fun n ↦ folnerAvgOp μ (F n) (c • u)) atTop (𝓝 0)
        simp_rw [map_smul]
        simpa using hu.const_smul c }
  refine (Submodule.mem_iSup _).mp hr Nsub fun g _ hx ↦ ?_
  rcases hx with ⟨x, hx_eq⟩
  rw [← hx_eq]
  change Tendsto (fun n ↦ folnerAvgOp μ (F n) ((koopmanOp μ g⁻¹) x - x)) atTop (𝓝 0)
  simp_rw [folnerAvgOp_apply]
  rw [Metric.tendsto_atTop]
  intro η hη
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨0, fun n _ ↦ ?_⟩
    simpa using hη
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hF.2 g⁻¹) (η / ‖x‖) (div_pos hη hx_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hsum_cancel : ∑ h ∈ F n, koopmanOp μ h ((koopmanOp μ g⁻¹) x - x) =
        (∑ k ∈ g⁻¹ • F n, koopmanOp μ k x) - ∑ h ∈ F n, koopmanOp μ h x := by
      simp only [map_sub, Finset.sum_sub_distrib]
      congr 1
      have hg_eq : g⁻¹ • F n = (F n).image (fun h : G ↦ g⁻¹ * h) := rfl
      rw [hg_eq, Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel hab)]
      exact Finset.sum_congr rfl fun h _ ↦ koopmanOp_mul μ h g⁻¹ x
    rw [hsum_cancel]
    have hdiff_sdiff : (∑ k ∈ g⁻¹ • F n, koopmanOp μ k x) - ∑ h ∈ F n, koopmanOp μ h x =
        (∑ k ∈ (g⁻¹ • F n) \ F n, koopmanOp μ k x) - ∑ h ∈ F n \ (g⁻¹ • F n), koopmanOp μ h x := by
      have h1 := Finset.sum_sdiff (f := fun k ↦ koopmanOp μ k x)
        (Finset.inter_subset_left (s₁ := g⁻¹ • F n) (s₂ := F n))
      have h2 := Finset.sum_sdiff (f := fun k ↦ koopmanOp μ k x)
        (Finset.inter_subset_right (s₁ := g⁻¹ • F n) (s₂ := F n))
      rw [Finset.sdiff_inter_self_left] at h1
      rw [Finset.sdiff_inter_self_right] at h2
      rw [← h1, ← h2]
      exact add_sub_add_right_eq_sub _ _ _
    rw [hdiff_sdiff]
    have hdisj : Disjoint ((g⁻¹ • F n) \ F n) (F n \ (g⁻¹ • F n)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hnorm_le : ‖(∑ k ∈ (g⁻¹ • F n) \ F n, koopmanOp μ k x) -
        ∑ h ∈ F n \ (g⁻¹ • F n), koopmanOp μ h x‖ ≤
        ((symmDiff (g⁻¹ • F n) (F n)).card : ℝ) * ‖x‖ := by
      calc ‖(∑ k ∈ (g⁻¹ • F n) \ F n, koopmanOp μ k x) -
              ∑ h ∈ F n \ (g⁻¹ • F n), koopmanOp μ h x‖
          ≤ ‖∑ k ∈ (g⁻¹ • F n) \ F n, koopmanOp μ k x‖ +
              ‖∑ h ∈ F n \ (g⁻¹ • F n), koopmanOp μ h x‖ :=
            norm_sub_le _ _
        _ ≤ (∑ k ∈ (g⁻¹ • F n) \ F n, ‖koopmanOp μ k x‖) +
              ∑ h ∈ F n \ (g⁻¹ • F n), ‖koopmanOp μ h x‖ :=
            add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
        _ = (∑ _k ∈ (g⁻¹ • F n) \ F n, ‖x‖) + ∑ _h ∈ F n \ (g⁻¹ • F n), ‖x‖ := by
            congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ (koopmanOp (G := G) μ k).norm_map x
        _ = (((g⁻¹ • F n) \ F n).card : ℝ) * ‖x‖ +
              ((F n \ (g⁻¹ • F n)).card : ℝ) * ‖x‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((symmDiff (g⁻¹ • F n) (F n)).card : ℝ) * ‖x‖ := by
            have hcard : (symmDiff (g⁻¹ • F n) (F n)).card =
                ((g⁻¹ • F n) \ F n).card + (F n \ (g⁻¹ • F n)).card :=
              Finset.card_union_of_disjoint hdisj
            rw [hcard, Nat.cast_add, add_mul]
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 n))
    calc ((F n).card : ℝ)⁻¹ * ‖(∑ k ∈ (g⁻¹ • F n) \ F n, koopmanOp μ k x) -
          ∑ h ∈ F n \ (g⁻¹ • F n), koopmanOp μ h x‖
        ≤ ((F n).card : ℝ)⁻¹ * (((symmDiff (g⁻¹ • F n) (F n)).card : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hFn_pos.le)
      _ = (((symmDiff (g⁻¹ • F n) (F n)).card : ℝ) / ((F n).card : ℝ)) * ‖x‖ := by ring
      _ < (η / ‖x‖) * ‖x‖ := by
          have hdist := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
          exact mul_lt_mul_of_pos_right hdist hx_pos
      _ = η := div_mul_cancel₀ η hx_pos.ne'

variable {G X : Type*} [Group G] [DecidableEq G] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Mean ergodic theorem in `L¹(μ)` along any left Følner sequence** for an ergodic
`G`-invariant probability measure `μ`. -/
theorem tendsto_l1_folnerAverage_of_ergodicSMul [CompactSpace X]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (f : ContinuousMap X ℝ) :
    Tendsto (fun n ↦ ∫ y, |((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, f (h • y) - ∫ z, f z ∂μ| ∂μ)
      atTop (𝓝 0) := by
  let I := invariantSubmodule G X μ
  have : CompleteSpace I := (isClosed_invariantSubmodule G X μ).completeSpace_coe
  let v : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ f
  have hv₀_mem : projVec I v ∈ I := projVec_mem I v
  let v₀ : Lp ℝ 2 μ := projVec I v
  let w : Lp ℝ 2 μ := v - v₀
  have hw_mem : w ∈ Iᗮ := sub_projVec_mem_orthogonal I v
  have hint_v₀_eq : ∫ z, (v₀ : X → ℝ) z ∂μ = ∫ z, f z ∂μ := by
    have horth_const :
        inner ℝ w (ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X (1 : ℝ))) = 0 := by
      refine Submodule.inner_left_of_mem_orthogonal ?_ hw_mem
      simp only [I, invariantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      intro g
      refine Lp.ext_iff.mpr ?_
      have h1_shift := (smulMeasurePreserving μ g).quasiMeasurePreserving.ae
        (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (ContinuousMap.const X (1 : ℝ)) (p := 2) (μ := μ))
      filter_upwards [koopmanOp_ae_eq μ g
        (ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X (1 : ℝ))),
        h1_shift,
        ContinuousMap.coeFn_toLp (𝕜 := ℝ) (ContinuousMap.const X (1 : ℝ)) (p := 2) (μ := μ)]
        with z hz1 hz2 hz3
      rw [LinearIsometry.coe_toLinearMap, hz1, hz2, hz3]
      simp only [ContinuousMap.const_apply]
    have hinner_eq : ∀ u : Lp ℝ 2 μ,
        inner ℝ u (ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X (1 : ℝ))) =
          ∫ z, (u : X → ℝ) z ∂μ := by
      intro u
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (ContinuousMap.const X (1 : ℝ))
        (p := 2) (μ := μ)] with z hz
      rw [hz]
      simp only [ContinuousMap.const_apply, RCLike.inner_apply, conj_trivial, one_mul]
    have hsub_int : ∫ z, (v : X → ℝ) z ∂μ - ∫ z, (v₀ : X → ℝ) z ∂μ = 0 := by
      rw [← hinner_eq v, ← hinner_eq v₀, ← inner_sub_left]
      exact horth_const
    have hv_int : ∫ z, (v : X → ℝ) z ∂μ = ∫ z, f z ∂μ :=
      integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) f (p := 2) (μ := μ))
    linarith
  have hw_tendsto : Tendsto (fun n ↦ folnerAvgOp μ (F n) w) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr_mem, hwr⟩ :=
      Metric.mem_closure_iff.mp (mem_closure_coboundary_of_mem_orthogonal μ hw_mem)
        (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hwr
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_folnerAverage_coboundary_zero hF hr_mem) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hsplit_w : folnerAvgOp μ (F n) w =
        folnerAvgOp μ (F n) (w - r) + folnerAvgOp μ (F n) r := by
      rw [← map_add, sub_add_cancel]
    rw [hsplit_w]
    have hnorm₁ : ‖folnerAvgOp μ (F n) (w - r)‖ ≤ ‖w - r‖ := by
      rw [folnerAvgOp_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 n))
      calc ((F n).card : ℝ)⁻¹ * ‖∑ h ∈ F n, koopmanOp μ h (w - r)‖
          ≤ ((F n).card : ℝ)⁻¹ * ∑ _h ∈ F n, ‖w - r‖ := by
            gcongr
            exact (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun h _ ↦ ((koopmanOp (G := G) μ h).norm_map _).le)
        _ = ((F n).card : ℝ)⁻¹ * (((F n).card : ℝ) * ‖w - r‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ‖w - r‖ := by field_simp [hFn_pos.ne']
    have hnorm₂ := hN n hn
    rw [dist_zero_right] at hnorm₂
    calc ‖folnerAvgOp μ (F n) (w - r) + folnerAvgOp μ (F n) r‖
        ≤ ‖folnerAvgOp μ (F n) (w - r)‖ + ‖folnerAvgOp μ (F n) r‖ := norm_add_le _ _
      _ ≤ ‖w - r‖ + ‖folnerAvgOp μ (F n) r‖ := add_le_add_left hnorm₁ _
      _ < ε / 2 + ε / 2 := add_lt_add hwr hnorm₂
      _ = ε := add_halves ε
  have hl1_tendsto :
      Tendsto (fun n ↦ ‖folnerAvgOp μ (F n) w‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hw_tendsto
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hl1_tendsto
  have hae_eq : ∀ᵐ y ∂μ,
      |((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, f (h • y) - ∫ z, f z ∂μ| =
        ‖(folnerAvgOp μ (F n) w : Lp ℝ 2 μ) y‖ := by
    have hae_fin : ∀ᵐ y ∂μ, ∀ h ∈ F n, (((koopmanOp μ h v : Lp ℝ 2 μ) : X → ℝ) y) = f (h • y) := by
      refine (eventually_all_finset (F n)).mpr fun h _ ↦ ?_
      have hf_shift := (smulMeasurePreserving μ h).quasiMeasurePreserving.ae
        (ContinuousMap.coeFn_toLp (𝕜 := ℝ) f (p := 2) (μ := μ))
      filter_upwards [koopmanOp_ae_eq μ h v, hf_shift] with y hy1 hy2
      rw [hy1, hy2]
    have hae_fin_v₀ : ∀ᵐ y ∂μ, ∀ h ∈ F n,
        (((koopmanOp μ h v₀ : Lp ℝ 2 μ) : X → ℝ) y) = (v₀ : X → ℝ) y := by
      refine (eventually_all_finset (F n)).mpr fun h _ ↦ ?_
      have hv₀_shift := (smulMeasurePreserving μ h).quasiMeasurePreserving.ae
        (ae_eq_integral_of_mem_invariantSubmodule hv₀_mem)
      filter_upwards [koopmanOp_ae_eq μ h v₀, hv₀_shift,
        ae_eq_integral_of_mem_invariantSubmodule hv₀_mem] with y hy1 hy2 hy3
      rw [hy1, hy2, hy3]
    have hae_sum : ∀ᵐ y ∂μ,
        (folnerAvgOp μ (F n) w : Lp ℝ 2 μ) y =
          ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, (f (h • y) - (v₀ : X → ℝ) y) := by
      have hae_sum_w : ∀ᵐ y ∂μ,
          (folnerAvgOp μ (F n) w : Lp ℝ 2 μ) y =
            ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, (((koopmanOp μ h w : Lp ℝ 2 μ) : X → ℝ) y) := by
        rw [folnerAvgOp_apply]
        have h1 : (((F n).card : ℝ)⁻¹ • ∑ h ∈ F n, koopmanOp μ h w : Lp ℝ 2 μ) =ᵐ[μ]
            fun y ↦ ((F n).card : ℝ)⁻¹ * (∑ h ∈ F n, koopmanOp μ h w : Lp ℝ 2 μ) y :=
          Lp.coeFn_smul _ _
        have h2 : (∑ h ∈ F n, koopmanOp μ h w : Lp ℝ 2 μ) =ᵐ[μ]
            fun y ↦ ∑ h ∈ F n, (((koopmanOp μ h w : Lp ℝ 2 μ) : X → ℝ) y) := by
          induction F n using Finset.induction_on with
          | empty =>
              filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
              rw [Finset.sum_empty, hy, Pi.zero_apply, Finset.sum_empty]
          | insert a s ha ih =>
              rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add (koopmanOp μ a w) (∑ h ∈ s, koopmanOp μ h w), ih]
                with y hya hys
              rw [hya, Pi.add_apply, hys, Finset.sum_insert ha]
        filter_upwards [h1, h2] with y hy1 hy2
        rw [hy1, hy2]
      have hae_Uh_w : ∀ᵐ y ∂μ, ∀ h ∈ F n,
          (((koopmanOp μ h w : Lp ℝ 2 μ) : X → ℝ) y) =
            (((koopmanOp μ h v : Lp ℝ 2 μ) : X → ℝ) y) -
              (((koopmanOp μ h v₀ : Lp ℝ 2 μ) : X → ℝ) y) := by
        refine (eventually_all_finset (F n)).mpr fun h _ ↦ ?_
        have : koopmanOp μ h w = koopmanOp μ h v - koopmanOp μ h v₀ := map_sub (koopmanOp μ h) v v₀
        rw [this]
        exact Lp.coeFn_sub _ _
      filter_upwards [hae_sum_w, hae_Uh_w, hae_fin, hae_fin_v₀] with y hsw hUw hfv hfv₀
      rw [hsw]
      congr 1
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [hUw h hh, hfv h hh, hfv₀ h hh]
    filter_upwards [hae_sum, ae_eq_integral_of_mem_invariantSubmodule hv₀_mem] with y hy hv₀y
    rw [hy, Real.norm_eq_abs]
    congr 1
    have hcard_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 n))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hcard_pos.ne', one_mul, hv₀y, hint_v₀_eq]
  rw [integral_congr_ae hae_eq]
  let u : Lp ℝ 2 μ := folnerAvgOp μ (F n) w
  calc ∫ y, ‖(u : X → ℝ) y‖ ∂μ
      = (∫⁻ y, ‖(u : X → ℝ) y‖ₑ ∂μ).toReal :=
        integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)
    _ = (eLpNorm (u : X → ℝ) 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    _ ≤ (eLpNorm (u : X → ℝ) 2 μ).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    _ = ‖u‖ := (Lp.norm_def u).symm

end MeanErgodic

end Papers.arxiv_2510_26572

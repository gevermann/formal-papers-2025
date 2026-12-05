module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.SmoothZariskiTangent
public import PaperLib.Topology.Grassmannian.SubspaceBundle
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# Complex Grassmannian $q$-Core and Local Submanifold Dimension Bounds

This module formalizes Remark 2.8 of Gian Maria Dall'Ara, Samuele Mongodi, and John N. Treuer,
*The Levi $q$-core and Property ($P_q$)* (`arXiv:2505.17693`), extending the Grassmannian
$q$-core, transfinite stratification, and local submanifold dimension bounds to closed complex
distributions `𝒟 : M → Submodule ℂ V` on subsets `M : Set V` (in particular, $C^\infty$ real
hypersurfaces) of finite-dimensional complex normed spaces `V`.

## Main declarations

- `Papers.arxiv_2505_17693.complexifiedZariskiTangentSubspace`,
  `Papers.arxiv_2505_17693.mem_complexifiedZariskiTangentSubspace_iff_smoothZariski`,
  `Papers.arxiv_2505_17693.complexSubmanifoldTangentSubspace`: complexified smooth Zariski
  tangent space and maximal complex tangent subspace `H_y F = T_y F ⊓ (I • T_y F)`.
- `Papers.arxiv_2505_17693.complexGrassmannianDerived`,
  `Papers.arxiv_2505_17693.complexGrassmannianDerivedIter`,
  `Papers.arxiv_2505_17693.complexGrassmannianDerivedIter_succ_eq_inter`,
  `Papers.arxiv_2505_17693.complexGrassmannianCore`,
  `Papers.arxiv_2505_17693.complexGrassmannianQCore`: complex Grassmannian derived set,
  transfinite iteration, back-to-the-roots formula, and complex Grassmannian $q$-core.
- `Papers.arxiv_2505_17693.complexSupportLevel`,
  `Papers.arxiv_2505_17693.complexDiffOrdinals`,
  `Papers.arxiv_2505_17693.complex_univ_eq_union_supportDiff_union_support_grassmannianQCore`,
  `Papers.arxiv_2505_17693.complex_exists_local_submanifold_finrank_inter_lt_zero`,
  `Papers.arxiv_2505_17693.complex_exists_local_submanifold_finrank_inter_lt`: complex
  transfinite decomposition and local submanifold dimension bounds (Remark 2.8).
-/

@[expose] public section

open Bundle Filter Function Module PaperLib Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2505_17693

section ComplexHelpers

private lemma gfpApprox_of_isSuccLimit_eq_iInter_c
    {α_t : Type*} (Φ : Set α_t →o Set α_t) (ℱ : Set α_t) {α : Ordinal} (hα : Order.IsSuccLimit α) :
    OrdinalApprox.gfpApprox Φ ℱ α = ⋂ β < α, OrdinalApprox.gfpApprox Φ ℱ β := by
  have h := OrdinalApprox.gfpApprox_of_isSuccLimit Φ (x := ℱ) hα
  change OrdinalApprox.gfpApprox Φ ℱ α = ⨅ β : Set.Iio α, OrdinalApprox.gfpApprox Φ ℱ β at h
  rw [h]; ext v; simp only [iInf_eq_iInter, mem_iInter, Subtype.forall, mem_Iio]

private lemma gfpApprox_isClosed_c
    {α_t : Type*} [TopologicalSpace α_t]
    (Φ : Set α_t →o Set α_t) (hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢) (hΦ_closed : ∀ 𝒢, IsClosed 𝒢 → IsClosed (Φ 𝒢))
    {ℱ : Set α_t} (hℱ : IsClosed ℱ) (α : Ordinal) :
    IsClosed (OrdinalApprox.gfpApprox Φ ℱ α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · simpa only [OrdinalApprox.gfpApprox_zero] using hℱ
    · rw [Order.succ_eq_add_one, OrdinalApprox.gfpApprox_add_one Φ (hΦ_sub _)]
      exact hΦ_closed _ (ih β (Order.lt_succ β))
    · rw [gfpApprox_of_isSuccLimit_eq_iInter_c Φ ℱ hlim]
      exact isClosed_iInter fun β ↦ isClosed_iInter fun hβ ↦ ih β hβ

private lemma gfpApprox_succ_eq_inter_c
    {𝕜 : Type*} [Ring 𝕜] {q : ℕ} {F : Type*} {B : Type*}
    {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (Ψ : Set B → Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (hΨ_mono : Monotone Ψ)
    (hΦ_eq : ∀ 𝒢, Φ 𝒢 = 𝒢 ∩ Ψ (Grassmannian.SubspaceBundle.support 𝒢))
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (β : Ordinal) :
    OrdinalApprox.gfpApprox Φ ℱ (β + 1) =
      Ψ (Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ β)) ∩ ℱ := by
  have hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢 := fun 𝒢 ↦ (hΦ_eq 𝒢).symm ▸ inter_subset_left
  rw [OrdinalApprox.gfpApprox_add_one Φ (hΦ_sub _), hΦ_eq]; ext v; simp only [mem_inter_iff]
  refine ⟨fun ⟨hvβ, hvΨ⟩ ↦ ⟨hvΨ, OrdinalApprox.gfpApprox_le Φ hvβ⟩, fun ⟨hvΨ, hvℱ⟩ ↦ ?_⟩
  suffices h : ∀ β,
      v ∈ Ψ (Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ β)) →
        v ∈ OrdinalApprox.gfpApprox Φ ℱ β from ⟨h β hvΨ, hvΨ⟩
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hvΨ
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
    · simpa only [OrdinalApprox.gfpApprox_zero] using hvℱ
    · rw [Order.succ_eq_add_one] at *
      have hvΨγ := hΨ_mono (image_mono (OrdinalApprox.gfpApprox_anti_right Φ (Order.le_succ γ))) hvΨ
      rw [OrdinalApprox.gfpApprox_add_one Φ (hΦ_sub _), hΦ_eq]
      exact ⟨ih γ (Order.lt_succ γ) hvΨγ, hvΨγ⟩
    · rw [gfpApprox_of_isSuccLimit_eq_iInter_c Φ ℱ hlim, mem_iInter]; intro γ
      rw [mem_iInter]; intro hγ
      exact ih γ hγ (hΨ_mono (image_mono (OrdinalApprox.gfpApprox_anti_right Φ (le_of_lt hγ))) hvΨ)

private lemma countable_gfpApprox_supportDiff_c
    {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {B : Type*} [TopologicalSpace B] [SecondCountableTopology B]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢) (hΦ_closed : ∀ 𝒢, IsClosed 𝒢 → IsClosed (Φ 𝒢))
    {ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)} (hℱ : IsClosed ℱ) :
    {α < Ordinal.omega 1 |
      Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α) ≠
        Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))}.Countable := by
  obtain ⟨γ, hγ, hstab⟩ := Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle
    Φ ℱ (hΦ_sub _) (gfpApprox_isClosed_c Φ hΦ_sub hΦ_closed hℱ)
  refine (Cardinal.countable_Iio_of_lt_omega_one hγ).mono fun α hα ↦ ?_
  rw [mem_Iio]; by_contra hle; rw [not_lt] at hle; apply hα.2
  rw [hstab (α + 1) (hle.trans (Order.le_succ α)), hstab α hle]

private lemma isCompact_fiber_univ_c
    {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] (x : B) :
    IsCompact
      ({v : Grassmannian.SubspaceBundle 𝕜 q F E | v ∈ Set.univ ∧ v.proj = x}) := by
  set e := trivializationAt F E x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let φ : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F) →
      Grassmannian.SubspaceBundle 𝕜 q F E :=
    fun W ↦ (Grassmannian.SubspaceBundle.chart 𝕜 q e).symm (x, W)
  have hφ_cont : Continuous φ :=
    (Grassmannian.SubspaceBundle.chart 𝕜 q e).continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_id) fun W ↦ by
        rw [Grassmannian.SubspaceBundle.chart_target]; exact ⟨hx, mem_univ W⟩
  have hrange : Set.range φ =
      {v : Grassmannian.SubspaceBundle 𝕜 q F E | v ∈ Set.univ ∧ v.proj = x} := by
    ext v; simp only [mem_range, mem_ofPred_eq, mem_univ, true_and]
    refine ⟨by rintro ⟨W, rfl⟩; exact Grassmannian.SubspaceBundle.proj_chart_symm e (x, W),
      fun hv ↦ ⟨((Grassmannian.SubspaceBundle.chart 𝕜 q e) v).2, ?_⟩⟩
    have hv_src : v ∈ (Grassmannian.SubspaceBundle.chart 𝕜 q e).source := by
      rw [Grassmannian.SubspaceBundle.chart_source, mem_preimage, hv]; exact hx
    have hp_eq : (x, ((Grassmannian.SubspaceBundle.chart 𝕜 q e) v).2) =
        (Grassmannian.SubspaceBundle.chart 𝕜 q e) v := Prod.ext hv.symm rfl
    dsimp only [φ]; rw [hp_eq]; exact (Grassmannian.SubspaceBundle.chart 𝕜 q e).left_inv hv_src
  rw [← hrange]; exact isCompact_range hφ_cont

private lemma univ_eq_union_gfpApprox_supportDiff_union_support_core_c
    {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {B : Type*} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢) (hΦ_closed : ∀ 𝒢, IsClosed 𝒢 → IsClosed (Φ 𝒢))
    {ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)} (hℱ : IsClosed ℱ) :
    (Set.univ : Set B) =
      (Set.univ \ Grassmannian.SubspaceBundle.support ℱ) ∪
        (⋃ α ∈ {α < Ordinal.omega 1 |
            Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α) ≠
              Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))},
          Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α) \
            Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))) ∪
        Grassmannian.SubspaceBundle.support (⋂ α : Ordinal, OrdinalApprox.gfpApprox Φ ℱ α) := by
  let S : Ordinal → Set B :=
    fun α ↦ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α)
  let core : Set (Grassmannian.SubspaceBundle 𝕜 q F E) :=
    ⋂ α : Ordinal, OrdinalApprox.gfpApprox Φ ℱ α
  apply Subset.antisymm _ (subset_univ _); intro x _
  by_cases hx0 : x ∈ S 0
  · by_cases hxc : x ∈ Grassmannian.SubspaceBundle.support core
    · exact Or.inr hxc
    · left; right
      obtain ⟨γ, hγ, hstab⟩ := Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle
        Φ ℱ (hΦ_sub _) (gfpApprox_isClosed_c Φ hΦ_sub hΦ_closed hℱ)
      have hcore : core = OrdinalApprox.gfpApprox Φ ℱ γ := by
        apply Subset.antisymm (iInter_subset (fun α ↦ OrdinalApprox.gfpApprox Φ ℱ α) γ)
        intro v hv; rw [mem_iInter]; intro α
        rcases le_total α γ with hαγ | hγα
        · exact OrdinalApprox.gfpApprox_anti_right Φ hαγ hv
        · exact (hstab α hγα).symm ▸ hv
      let S_bad : Set Ordinal := {β : Ordinal | x ∉ S β}
      have hγ_bad : γ ∈ S_bad := by
        change x ∉ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ γ)
        rwa [← hcore]
      let α₀ : Ordinal := sInf S_bad
      have hα₀_mem : α₀ ∈ S_bad := csInf_mem ⟨γ, hγ_bad⟩
      have hα₀_le_γ : α₀ ≤ γ := csInf_le' hγ_bad
      have hα₀_ne_zero : α₀ ≠ 0 := fun h0 ↦ hα₀_mem (h0 ▸ hx0)
      have hα₀_not_lim : ¬ Order.IsSuccLimit α₀ := by
        intro hlim; apply hα₀_mem
        change x ∈ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α₀)
        rw [Grassmannian.SubspaceBundle.mem_support_iff]
        let K : Set.Iio α₀ → Set (Grassmannian.SubspaceBundle 𝕜 q F E) :=
          fun β ↦ {v ∈ OrdinalApprox.gfpApprox Φ ℱ β.1 | v.proj = x}
        have hK_closed : ∀ β : Set.Iio α₀, IsClosed (K β) := fun β ↦
          (gfpApprox_isClosed_c Φ hΦ_sub hΦ_closed hℱ β.1).inter
            (isClosed_singleton.preimage Grassmannian.SubspaceBundle.continuous_proj)
        have hK_compact : ∀ β : Set.Iio α₀, IsCompact (K β) := fun β ↦
          (isCompact_fiber_univ_c (E := E) x).of_isClosed_subset
            (hK_closed β) fun _ hv ↦ ⟨mem_univ _, hv.2⟩
        have hK_ne : ∀ β : Set.Iio α₀, (K β).Nonempty := fun β ↦ by
          by_contra hnot
          have hbad : β.1 ∈ S_bad := by
            change x ∉ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ β.1)
            rw [Grassmannian.SubspaceBundle.mem_support_iff]; exact hnot
          exact not_le_of_gt β.2 (csInf_le' hbad)
        have hdir : Directed (· ⊇ ·) K := fun β₁ β₂ ↦
          ⟨⟨max β₁.1 β₂.1, mem_Iio.mpr (max_lt β₁.2 β₂.2)⟩,
            fun _ hv ↦ ⟨OrdinalApprox.gfpApprox_anti_right Φ (le_max_left _ _) hv.1, hv.2⟩,
            fun _ hv ↦ ⟨OrdinalApprox.gfpApprox_anti_right Φ (le_max_right _ _) hv.1, hv.2⟩⟩
        have : Nonempty (Set.Iio α₀) := ⟨⟨0, hlim.bot_lt⟩⟩
        obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          K hdir hK_ne hK_compact hK_closed
        rw [mem_iInter] at hv; refine ⟨v, ?_, (hv ⟨0, hlim.bot_lt⟩).2⟩
        rw [gfpApprox_of_isSuccLimit_eq_iInter_c Φ ℱ hlim, mem_iInter]; intro β
        rw [mem_iInter]; intro hβ; exact (hv ⟨β, hβ⟩).1
      rcases Ordinal.zero_or_succ_or_isSuccLimit α₀ with h0 | ⟨α, hsucc⟩ | hlim
      · exact absurd h0 hα₀_ne_zero
      · have hα₀_eq : α₀ = α + 1 := by rw [← hsucc, Order.succ_eq_add_one]
        have hxα : x ∈ S α := by
          by_contra hnot; have hbad : α ∈ S_bad := hnot
          have hle : α₀ ≤ α := csInf_le' hbad; rw [hα₀_eq] at hle
          exact not_le_of_gt (Order.lt_succ α) hle
        have hxα1 : x ∉ S (α + 1) := hα₀_eq ▸ hα₀_mem
        have hα_lt : α < Ordinal.omega 1 := by
          rw [hα₀_eq] at hα₀_le_γ
          exact lt_of_lt_of_le (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α)
            (hα₀_le_γ.trans (le_of_lt hγ))
        refine mem_biUnion ⟨hα_lt, fun hsupp_eq ↦ hxα1 ?_⟩ ⟨hxα, hxα1⟩
        change x ∈ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))
        rw [← hsupp_eq]; exact hxα
      · exact absurd hlim hα₀_not_lim
  · left; left; refine ⟨mem_univ x, ?_⟩; simpa only [S, OrdinalApprox.gfpApprox_zero] using hx0

private lemma continuous_snd_trivial_totalSpace_c {X : Type*} [TopologicalSpace X]
    {G : Type*} [TopologicalSpace G] :
    Continuous (fun z : TotalSpace G (Bundle.Trivial X G) ↦ z.2) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX; let eTriv := trivializationAt G (Bundle.Trivial X G) x₀
    exact continuous_snd.comp (continuous_iff_continuousAt.mpr fun z ↦
      eTriv.continuousOn.continuousAt (isOpen_univ.mem_nhds (mem_univ z)))
  · rw [not_nonempty_iff] at hX; rw [continuous_iff_continuousAt]; intro z; exact hX.elim z.proj

private lemma submanifoldTangentSubspace_le_ker_mfderiv_of_vanish_c
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {r : ℕ∞ω} (hr : 1 ≤ r)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F U : Set M} {g : M → G} (hU : IsOpen U) (hg : ContMDiffOn I 𝓘(ℝ, G) r g U)
    (hgF : ∀ z ∈ F, g z = 0) {y : M} (hyU : y ∈ U) :
    Manifold.submanifoldTangentSubspace I F y ≤
      LinearMap.ker (mfderiv I 𝓘(ℝ, G) g y).toLinearMap := by
  rw [Manifold.submanifoldTangentSubspace_def]
  refine Submodule.span_le.2 fun v hv ↦ ?_
  change mfderiv I 𝓘(ℝ, G) g y v = 0
  let φ : E → G := g ∘ (extChartAt I y).symm
  let p : E := extChartAt I y y
  have hmd : MDifferentiableAt I 𝓘(ℝ, G) g y :=
    (hg.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hr)
  have hφ_diff : DifferentiableAt ℝ φ p := by
    have h1 := hmd.differentiableWithinAt_writtenInExtChartAt
    rw [I.range_eq_univ, differentiableWithinAt_univ] at h1; exact h1
  have hmf_eq : mfderiv I 𝓘(ℝ, G) g y v = fderiv ℝ φ p v := by
    rw [hmd.mfderiv, I.range_eq_univ, fderivWithin_univ]; rfl
  rw [hmf_eq]; change (fderiv ℝ φ p v : G) = (0 : G)
  obtain ⟨α, l, hl, c, w, hw0, hmem, hcw⟩ := exists_fun_of_mem_tangentConeAt hv
  have hpw : Tendsto (fun n ↦ p + w n) l (𝓝 p) := by
    simpa only [add_zero] using tendsto_const_nhds.add hw0
  have hφ_zero : ∀ z ∈ extChartAt I y '' (F ∩ (extChartAt I y).source), φ z = 0 := by
    rintro z ⟨x', ⟨hx'F, hx'src⟩, rfl⟩
    simp only [φ, Function.comp_apply, (extChartAt I y).left_inv hx'src]; exact hgF x' hx'F
  have hφp : φ p = 0 := tendsto_nhds_unique (hφ_diff.continuousAt.tendsto.comp hpw)
    (tendsto_const_nhds.congr' (hmem.mono fun n hn ↦ (hφ_zero _ hn).symm))
  rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add (α := ℝ) fun ε hε ↦ ?_
  rw [zero_add]
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have ho_n : ∀ᶠ n in l, ‖φ (p + w n) - φ p - fderiv ℝ φ p (w n)‖ ≤ δ * ‖w n‖ := by
    filter_upwards [hpw.eventually (hφ_diff.hasFDerivAt.isLittleO.def hδ)] with n hn
    have hsub : p + w n - p = w n := by abel
    rwa [hsub] at hn
  have hbound : ∀ᶠ n in l, ‖fderiv ℝ φ p (c n • w n)‖ ≤ δ * ‖c n • w n‖ := by
    filter_upwards [hmem, ho_n] with n hwn hle
    rw [hφ_zero _ hwn, hφp, sub_zero, zero_sub, norm_neg] at hle
    calc ‖fderiv ℝ φ p (c n • w n)‖ = ‖c n‖ * ‖fderiv ℝ φ p (w n)‖ := by
          rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖c n‖ * (δ * ‖w n‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = δ * ‖c n • w n‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
  calc ‖fderiv ℝ φ p v‖ ≤ δ * ‖v‖ := le_of_tendsto_of_tendsto
        (((fderiv ℝ φ p).continuous.norm).continuousAt.tendsto.comp hcw)
        (tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp hcw)) hbound
    _ ≤ δ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := div_mul_cancel₀ ε (by positivity)

end ComplexHelpers

section ComplexDistributions

/-- The complexified smooth Zariski tangent subspace of a subset `S ⊆ M` at `x : M` inside an
ambient complex normed space `V` (`M : Set V`), defined via the `ℂ`-linear extensions
`StrongDual.extendRCLike (fderiv ℝ (f : V → ℝ) x.1)` of differentials of smooth real functions
vanishing on `S`. -/
def complexifiedZariskiTangentSubspace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (S : Set M) (x : M) : Submodule ℂ V where
  carrier := {v : V |
    ∀ f : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y ∈ S, f y.1 = 0) →
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (f : V → ℝ) x.1) v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hu hv f hf := by rw [map_add, hu f hf, hv f hf, add_zero]
  smul_mem' c {v} hv f hf := by rw [map_smul, hv f hf, smul_zero]

/-- Membership characterization for `complexifiedZariskiTangentSubspace`. -/
@[simp, grind =]
theorem mem_complexifiedZariskiTangentSubspace_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {M : Set V} {S : Set M} {x : M} {v : V} :
    v ∈ complexifiedZariskiTangentSubspace V S x ↔
      ∀ f : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯,
        (∀ y ∈ S, f y.1 = 0) →
          StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (f : V → ℝ) x.1) v = 0 :=
  Iff.rfl

/-- Characterization of `complexifiedZariskiTangentSubspace V S x` as the maximal complex
subspace `T_x S ⊓ (I • T_x S)` of the ambient real smooth Zariski tangent space of `S` at `x`. -/
theorem mem_complexifiedZariskiTangentSubspace_iff_smoothZariski {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {M : Set V} {S : Set M} {x : M} {v : V} :
    v ∈ complexifiedZariskiTangentSubspace V S x ↔
      v ∈ Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) (Subtype.val '' S) x.1 ∧
        Complex.I • v ∈ Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) (Subtype.val '' S) x.1 := by
  have hne_top : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have hmf_eq : ∀ (f : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯) (w : V),
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f x.1) w = fderiv ℝ (f : V → ℝ) x.1 w := by
    intro f w; have hmd := (f.contMDiff.mdifferentiable hne_top) x.1
    rw [hmd.mfderiv, 𝓘(ℝ, V).range_eq_univ, fderivWithin_univ]; rfl
  rw [mem_complexifiedZariskiTangentSubspace_iff]
  refine ⟨fun h ↦ ⟨Manifold.mem_smoothZariskiTangentSubspace_iff.mpr ?_,
      Manifold.mem_smoothZariskiTangentSubspace_iff.mpr ?_⟩, fun ⟨h1, h2⟩ f hf ↦ ?_⟩
  · rintro f hfS
    have hf : ∀ y ∈ S, f y.1 = 0 := fun y hy ↦ hfS y.1 ⟨y, hy, rfl⟩
    have hc := congrArg Complex.re (h f hf)
    simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, one_mul, sub_self, sub_zero, Complex.zero_re] at hc
    rw [hmf_eq]; exact hc
  · rintro f hfS
    have hf : ∀ y ∈ S, f y.1 = 0 := fun y hy ↦ hfS y.1 ⟨y, hy, rfl⟩
    have hc := congrArg Complex.im (h f hf)
    simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
      Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      zero_mul, Complex.I_im, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im] at hc
    rw [hmf_eq]; exact hc
  · have hfS : ∀ z ∈ (Subtype.val '' S : Set V), f z = 0 := by
      rintro _ ⟨y, hy, rfl⟩; exact hf y hy
    have h1' := Manifold.mem_smoothZariskiTangentSubspace_iff.mp h1 f hfS
    have h2' := Manifold.mem_smoothZariskiTangentSubspace_iff.mp h2 f hfS
    rw [hmf_eq] at h1' h2'
    simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
      h1', h2']
    change ((0 : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = 0
    rw [Complex.ofReal_zero, mul_zero, sub_self]

/-- Monotonicity of `complexifiedZariskiTangentSubspace` with respect to subset inclusion. -/
theorem complexifiedZariskiTangentSubspace_mono (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] {M : Set V} {S₁ S₂ : Set M} (hS : S₁ ⊆ S₂) (x : M) :
    complexifiedZariskiTangentSubspace V S₁ x ≤ complexifiedZariskiTangentSubspace V S₂ x :=
  fun _ hv f hf ↦ hv f fun y hy ↦ hf y (hS hy)

/-- Outside a closed subset `S` of a closed subset `M ⊆ V`,
`complexifiedZariskiTangentSubspace V S x` collapses to `⊥`. -/
theorem complexifiedZariskiTangentSubspace_eq_bot_of_isClosed_notMem {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Set V}
    (hM : IsClosed M) {S : Set M} (hS : IsClosed S) {x : M} (hx : x ∉ S) :
    complexifiedZariskiTangentSubspace V S x = ⊥ := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hS_closed : IsClosed (Subtype.val '' S : Set V) :=
    hM.isClosedEmbedding_subtypeVal.isClosedMap S hS
  have hx_not : x.1 ∉ (Subtype.val '' S : Set V) := by
    rintro ⟨y, hyS, hyx⟩; exact hx ((Subtype.ext hyx) ▸ hyS)
  rw [eq_bot_iff]; intro v hv
  rw [mem_complexifiedZariskiTangentSubspace_iff_smoothZariski,
    Manifold.smoothZariskiTangentSubspace_eq_bot_of_isClosed_notMem hS_closed hx_not] at hv
  exact hv.1

/-- For every subset `S ⊆ M`, the total space of `complexifiedZariskiTangentSubspace V S` is
closed in `TotalSpace V (Bundle.Trivial M V)`. -/
theorem isClosed_totalSpace_complexifiedZariskiTangentSubspace (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Set V} (S : Set M) :
    IsClosed {z : TotalSpace V (Bundle.Trivial M V) |
      z.2 ∈ complexifiedZariskiTangentSubspace V S z.proj} := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have heq : {z : TotalSpace V (Bundle.Trivial M V) |
      z.2 ∈ complexifiedZariskiTangentSubspace V S z.proj} =
      ⋂ (f : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯) (_ : ∀ y ∈ S, f y.1 = 0),
        {z : TotalSpace V (Bundle.Trivial M V) |
          StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (f : V → ℝ) z.proj.1) z.2 = 0} := by
    ext z; simp only [mem_ofPred_eq, mem_complexifiedZariskiTangentSubspace_iff, mem_iInter]
  rw [heq]
  refine isClosed_iInter fun f ↦ isClosed_iInter fun (_ : ∀ y ∈ S, f y.1 = 0) ↦ ?_
  have hfd_cont : Continuous (fderiv ℝ (f : V → ℝ)) :=
    (contMDiff_iff_contDiff.mp f.contMDiff).continuous_fderiv (by simp)
  have hext_cont : Continuous fun u : V ↦
      StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (f : V → ℝ) u) :=
    (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := V)).continuous.comp hfd_cont
  have hproj_cont : Continuous (fun z : TotalSpace V (Bundle.Trivial M V) ↦ z.proj.1) :=
    continuous_subtype_val.comp (FiberBundle.continuous_proj V (Bundle.Trivial M V))
  exact isClosed_singleton.preimage
    ((hext_cont.comp hproj_cont).clm_apply continuous_snd_trivial_totalSpace_c)

/-- The maximal complex tangent subspace `H_y F = T_y F ⊓ (I • T_y F)` of a subset `F ⊆ M ⊆ V` at
`y : M`. -/
def complexSubmanifoldTangentSubspace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (F : Set M) (y : M) : Submodule ℂ V where
  carrier := {v : V |
    v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) (Subtype.val '' F) y.1 ∧
      Complex.I • v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) (Subtype.val '' F) y.1}
  zero_mem' := ⟨Submodule.zero_mem _, by rw [smul_zero]; exact Submodule.zero_mem _⟩
  add_mem' hu hv :=
    ⟨Submodule.add_mem _ hu.1 hv.1, by rw [smul_add]; exact Submodule.add_mem _ hu.2 hv.2⟩
  smul_mem' c {v} hv := by
    have hsmul : c • v = c.re • v + c.im • (Complex.I • v) := by
      calc c • v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • v := by rw [Complex.re_add_im]
        _ = (c.re : ℂ) • v + ((c.im : ℂ) * Complex.I) • v := add_smul _ _ _
        _ = c.re • v + c.im • (Complex.I • v) := by
          rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
    have hIsmul : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
      calc Complex.I • (c • v) = Complex.I • (c.re • v + c.im • (Complex.I • v)) := by rw [hsmul]
        _ = Complex.I • (c.re • v) + Complex.I • (c.im • (Complex.I • v)) := smul_add _ _ _
        _ = c.re • (Complex.I • v) + c.im • ((Complex.I * Complex.I) • v) := by
          rw [smul_comm Complex.I c.re v, smul_comm Complex.I c.im (Complex.I • v), mul_smul]
        _ = (-c.im) • v + c.re • (Complex.I • v) := by
          rw [Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul, add_comm]
    exact ⟨hsmul ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hv.1)
        (Submodule.smul_mem _ _ hv.2),
      hIsmul ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hv.1)
        (Submodule.smul_mem _ _ hv.2)⟩

/-- At every point `y ∈ F` of a `C^∞` embedded submanifold `F ⊆ M ⊆ V`, the complexified smooth
Zariski tangent subspace coincides with `complexSubmanifoldTangentSubspace V F y`. -/
theorem complexifiedZariskiTangentSubspace_eq_complexSubmanifoldTangentSubspace {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Set V} {d : ℕ}
    {F : Set M} (hF : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ d (Subtype.val '' F))
    {y : M} (hy : y ∈ F) :
    complexifiedZariskiTangentSubspace V F y = complexSubmanifoldTangentSubspace V F y := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  ext v
  rw [mem_complexifiedZariskiTangentSubspace_iff_smoothZariski,
    Manifold.smoothZariskiTangentSubspace_eq_submanifoldTangentSubspace hF ⟨y, hy, rfl⟩]
  rfl

/-- The complex Grassmannian derived set `ℱ' = ℱ ∩ Gr_q^ℂ(ℂ T S_ℱ)` of a subset
`ℱ ⊆ Gr_q^ℂ(M × V)`. -/
def complexGrassmannianDerived (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) :
    Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V)) :=
  ℱ ∩ Grassmannian.inducedGrassmannian ℂ q V
    (complexifiedZariskiTangentSubspace V (Grassmannian.SubspaceBundle.support ℱ))

/-- Defining formula for `complexGrassmannianDerived`. -/
theorem complexGrassmannianDerived_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) :
    complexGrassmannianDerived V ℱ =
      ℱ ∩ Grassmannian.inducedGrassmannian ℂ q V
        (complexifiedZariskiTangentSubspace V (Grassmannian.SubspaceBundle.support ℱ)) :=
  rfl

/-- Order endomorphism corresponding to `complexGrassmannianDerived`. -/
def complexGrassmannianDerivedHom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (M : Set V) (q : ℕ) :
    Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V)) →o
      Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V)) where
  toFun := complexGrassmannianDerived V
  monotone' _ _ hℱ _ hv :=
    ⟨hℱ hv.1, hv.2.trans (complexifiedZariskiTangentSubspace_mono V (image_mono hℱ) _)⟩

/-- Closedness preservation for `complexGrassmannianDerived`. -/
theorem isClosed_complexGrassmannianDerived {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Set V} {q : ℕ}
    {ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))} (hℱ : IsClosed ℱ) :
    IsClosed (complexGrassmannianDerived V ℱ) :=
  hℱ.inter (Grassmannian.isClosed_inducedGrassmannian
    (isClosed_totalSpace_complexifiedZariskiTangentSubspace V _))

/-- Transfinite sequence `ℱ^α` of complex Grassmannian derived sets. -/
def complexGrassmannianDerivedIter (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) (α : Ordinal) :
    Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V)) :=
  OrdinalApprox.gfpApprox (complexGrassmannianDerivedHom V M q) ℱ α

/-- Defining formula for `complexGrassmannianDerivedIter`. -/
theorem complexGrassmannianDerivedIter_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) (α : Ordinal) :
    complexGrassmannianDerivedIter V ℱ α =
      OrdinalApprox.gfpApprox (complexGrassmannianDerivedHom V M q) ℱ α :=
  rfl

/-- At `α = 0`, `complexGrassmannianDerivedIter V ℱ 0 = ℱ`. -/
@[simp]
theorem complexGrassmannianDerivedIter_zero (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) :
    complexGrassmannianDerivedIter V ℱ 0 = ℱ :=
  OrdinalApprox.gfpApprox_zero (complexGrassmannianDerivedHom V M q)

/-- At a limit ordinal `α`, `complexGrassmannianDerivedIter V ℱ α` is the intersection over all
`β < α`. -/
theorem complexGrassmannianDerivedIter_of_isSuccLimit (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V)))
    {α : Ordinal} (hα : Order.IsSuccLimit α) :
    complexGrassmannianDerivedIter V ℱ α =
      ⋂ β < α, complexGrassmannianDerivedIter V ℱ β :=
  gfpApprox_of_isSuccLimit_eq_iInter_c (complexGrassmannianDerivedHom V M q) ℱ hα

/-- **Complex back-to-the-roots lemma (`lem_backtotheroots`)**:
`ℱ^(β + 1) = Gr_q^ℂ(ℂ T S_{ℱ^β}) ∩ ℱ`. -/
theorem complexGrassmannianDerivedIter_succ_eq_inter (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) (β : Ordinal) :
    complexGrassmannianDerivedIter V ℱ (β + 1) =
      Grassmannian.inducedGrassmannian ℂ q V
        (complexifiedZariskiTangentSubspace V
          (Grassmannian.SubspaceBundle.support (complexGrassmannianDerivedIter V ℱ β))) ∩ ℱ :=
  gfpApprox_succ_eq_inter_c (complexGrassmannianDerivedHom V M q)
    (fun S ↦ Grassmannian.inducedGrassmannian ℂ q V (complexifiedZariskiTangentSubspace V S))
    (fun _ _ hS _ hv _ hw ↦ complexifiedZariskiTangentSubspace_mono V hS _ (hv hw))
    (fun _ ↦ rfl) ℱ β

/-- The **complex Grassmannian $q$-core** `ℭ(ℱ) = ⋂ α, ℱ^α` of a subset `ℱ ⊆ Gr_q^ℂ(M × V)`. -/
def complexGrassmannianCore (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) :
    Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V)) :=
  ⋂ α : Ordinal, complexGrassmannianDerivedIter V ℱ α

/-- Defining formula for `complexGrassmannianCore`. -/
theorem complexGrassmannianCore_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V))) :
    complexGrassmannianCore V ℱ = ⋂ α : Ordinal, complexGrassmannianDerivedIter V ℱ α :=
  rfl

/-- The **complex Grassmannian $q$-core** `ℭ_q(𝒟)` of a complex distribution
`𝒟 : M → Submodule ℂ V`. -/
def complexGrassmannianQCore (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ} (𝒟 : M → Submodule ℂ V) :
    Set (Grassmannian.SubspaceBundle ℂ q V (Bundle.Trivial M V)) :=
  complexGrassmannianCore V (Grassmannian.inducedGrassmannian ℂ q V 𝒟)

/-- Defining formula for `complexGrassmannianQCore`. -/
theorem complexGrassmannianQCore_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ} (𝒟 : M → Submodule ℂ V) :
    complexGrassmannianQCore (q := q) V 𝒟 =
      complexGrassmannianCore V (Grassmannian.inducedGrassmannian ℂ q V 𝒟) :=
  rfl

/-- Closedness of the complex Grassmannian $q$-core of a closed complex distribution. -/
theorem isClosed_complexGrassmannianQCore {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Set V} {q : ℕ} {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj}) :
    IsClosed (complexGrassmannianQCore (q := q) V 𝒟) :=
  isClosed_iInter fun α ↦
    gfpApprox_isClosed_c (complexGrassmannianDerivedHom V M q) (fun _ ↦ inter_subset_left)
      (fun _ ↦ isClosed_complexGrassmannianDerived)
      (Grassmannian.isClosed_inducedGrassmannian h𝒟) α

/-- If `complexGrassmannianQCore V 𝒟 = ∅`, its support is empty. -/
theorem support_complexGrassmannianQCore_eq_empty {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {M : Set V} {q : ℕ} (𝒟 : M → Submodule ℂ V)
    (h : complexGrassmannianQCore (q := q) V 𝒟 = ∅) :
    Grassmannian.SubspaceBundle.support (complexGrassmannianQCore (q := q) V 𝒟) = ∅ := by
  rw [h]; exact Set.image_empty _

/-- Every point in the support of `complexGrassmannianQCore V 𝒟` satisfies
`q ≤ Module.finrank ℂ ↥(𝒟 p ⊓ complexifiedZariskiTangentSubspace V S p)` where
`S = Grassmannian.SubspaceBundle.support (complexGrassmannianQCore V 𝒟)`. -/
theorem le_finrank_inter_complexifiedZariski_of_mem_support_qCore {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Set V} {q : ℕ}
    {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj})
    {p : M}
    (hp : p ∈ Grassmannian.SubspaceBundle.support (complexGrassmannianQCore (q := q) V 𝒟)) :
    q ≤ Module.finrank ℂ ↥(𝒟 p ⊓ complexifiedZariskiTangentSubspace V
      (Grassmannian.SubspaceBundle.support (complexGrassmannianQCore (q := q) V 𝒟)) p) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  obtain ⟨γ, _, hstab⟩ := Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle
    (complexGrassmannianDerivedHom V M q) (Grassmannian.inducedGrassmannian ℂ q V 𝒟)
    (fun _ h ↦ h.1)
    (gfpApprox_isClosed_c (complexGrassmannianDerivedHom V M q) (fun _ ↦ inter_subset_left)
      (fun _ ↦ isClosed_complexGrassmannianDerived)
      (Grassmannian.isClosed_inducedGrassmannian h𝒟))
  have hcore : complexGrassmannianQCore (q := q) V 𝒟 =
      complexGrassmannianDerivedIter V (Grassmannian.inducedGrassmannian ℂ q V 𝒟) γ := by
    apply Subset.antisymm (iInter_subset _ γ)
    intro v hv; rw [mem_iInter]; intro α
    rcases le_total α γ with hαγ | hγα
    · exact OrdinalApprox.gfpApprox_anti_right (complexGrassmannianDerivedHom V M q)
        (x := Grassmannian.inducedGrassmannian ℂ q V 𝒟) hαγ hv
    · change v ∈ OrdinalApprox.gfpApprox _ _ α; rw [hstab α hγα]; exact hv
  obtain ⟨v, hv, hvp⟩ := hp
  have hv_succ : v ∈ complexGrassmannianDerivedIter V
      (Grassmannian.inducedGrassmannian ℂ q V 𝒟) (γ + 1) := by
    rw [hcore] at hv
    rw [complexGrassmannianDerivedIter, hstab (γ + 1) (Order.le_succ γ)]; exact hv
  rw [complexGrassmannianDerivedIter_succ_eq_inter, ← hcore] at hv_succ
  rw [← Grassmannian.exists_mem_inducedGrassmannian_proj_eq_iff (F := V)
    (E := Bundle.Trivial M V)
    (fun y : M ↦ 𝒟 y ⊓ complexifiedZariskiTangentSubspace V
      (Grassmannian.SubspaceBundle.support (complexGrassmannianQCore (q := q) V 𝒟)) y) p]
  exact ⟨v, fun _ hw ↦ ⟨hv_succ.2 hw, hv_succ.1 hw⟩, hvp⟩

/-- The `α`-th support stratum of a complex distribution `𝒟 : M → Submodule ℂ V`. -/
def complexSupportLevel (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ} (𝒟 : M → Submodule ℂ V) (α : Ordinal) : Set M :=
  Grassmannian.SubspaceBundle.support
    (complexGrassmannianDerivedIter V (Grassmannian.inducedGrassmannian ℂ q V 𝒟) α)

/-- Defining formula for `complexSupportLevel`. -/
theorem complexSupportLevel_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ} (𝒟 : M → Submodule ℂ V) (α : Ordinal) :
    complexSupportLevel (q := q) V 𝒟 α = Grassmannian.SubspaceBundle.support
      (complexGrassmannianDerivedIter V (Grassmannian.inducedGrassmannian ℂ q V 𝒟) α) :=
  rfl

/-- Each complex support level `S_α` is closed in `M` when `𝒟` is closed. -/
theorem isClosed_complexSupportLevel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Set V} {q : ℕ} {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj}) (α : Ordinal) :
    IsClosed (complexSupportLevel (q := q) V 𝒟 α) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  exact Grassmannian.SubspaceBundle.isClosed_support
    (gfpApprox_isClosed_c (complexGrassmannianDerivedHom V M q) (fun _ ↦ inter_subset_left)
      (fun _ ↦ isClosed_complexGrassmannianDerived)
      (Grassmannian.isClosed_inducedGrassmannian h𝒟) α)

/-- Each complex difference stratum `S_α \ S_{α+1}` is locally closed in `M`. -/
theorem isLocallyClosed_complexSupportLevel_diff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Set V} {q : ℕ} {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj}) (α : Ordinal) :
    IsLocallyClosed
      (complexSupportLevel (q := q) V 𝒟 α \ complexSupportLevel (q := q) V 𝒟 (α + 1)) :=
  ⟨(complexSupportLevel (q := q) V 𝒟 (α + 1))ᶜ, complexSupportLevel (q := q) V 𝒟 α,
    (isClosed_complexSupportLevel (V := V) (q := q) h𝒟 (α + 1)).isOpen_compl,
    isClosed_complexSupportLevel (V := V) (q := q) h𝒟 α, sdiff_eq_compl_inter⟩

/-- The set of countable ordinals `α < Ordinal.omega 1` where
`complexSupportLevel V 𝒟 α ≠ complexSupportLevel V 𝒟 (α + 1)`. -/
def complexDiffOrdinals (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ} (𝒟 : M → Submodule ℂ V) : Set Ordinal :=
  {α < Ordinal.omega 1 |
    complexSupportLevel (q := q) V 𝒟 α ≠ complexSupportLevel (q := q) V 𝒟 (α + 1)}

/-- Defining formula for `complexDiffOrdinals`. -/
theorem complexDiffOrdinals_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {q : ℕ} (𝒟 : M → Submodule ℂ V) :
    complexDiffOrdinals (q := q) V 𝒟 = {α < Ordinal.omega 1 |
      complexSupportLevel (q := q) V 𝒟 α ≠ complexSupportLevel (q := q) V 𝒟 (α + 1)} :=
  rfl

/-- Countability of `complexDiffOrdinals V 𝒟` for a closed complex distribution `𝒟`. -/
theorem countable_complexDiffOrdinals {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Set V} {q : ℕ} {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj}) :
    (complexDiffOrdinals (q := q) V 𝒟).Countable := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  exact countable_gfpApprox_supportDiff_c (complexGrassmannianDerivedHom V M q)
    (fun _ ↦ inter_subset_left) (fun _ ↦ isClosed_complexGrassmannianDerived)
    (Grassmannian.isClosed_inducedGrassmannian h𝒟)

/-- **Remark 2.8 (transfinite decomposition `\eqref{eq_decomp}` in the complex case)**:
`M = (M \ S_0) ∪ (⋃ α ∈ A, S_α \ S_{α+1}) ∪ S_{ℭ_q(𝒟)}`. -/
theorem complex_univ_eq_union_supportDiff_union_support_grassmannianQCore {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Set V} {q : ℕ}
    {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj}) :
    (Set.univ : Set M) =
      (Set.univ \ complexSupportLevel (q := q) V 𝒟 0) ∪
        (⋃ α ∈ complexDiffOrdinals (q := q) V 𝒟,
          complexSupportLevel (q := q) V 𝒟 α \ complexSupportLevel (q := q) V 𝒟 (α + 1)) ∪
        Grassmannian.SubspaceBundle.support (complexGrassmannianQCore (q := q) V 𝒟) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  simpa only [complexSupportLevel, complexDiffOrdinals, complexGrassmannianQCore,
    complexGrassmannianCore, complexGrassmannianDerivedIter, OrdinalApprox.gfpApprox_zero] using
    univ_eq_union_gfpApprox_supportDiff_union_support_core_c
      (complexGrassmannianDerivedHom V M q)
      (fun _ ↦ inter_subset_left) (fun _ ↦ isClosed_complexGrassmannianDerived)
      (Grassmannian.isClosed_inducedGrassmannian h𝒟)

/-- **Remark 2.8 (complex Proposition `pro_holdimlessq`, `α = -1` stratum)**: for every
`x ∈ M \ S_0`, there exist an open neighborhood `U` of `x` and a local embedded submanifold
`F ⊆ U` (`F = U`) such that `dim_ℂ (𝒟_y ∩ H_y F) < q` for all `y ∈ U`. -/
theorem complex_exists_local_submanifold_finrank_inter_lt_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {m : ℕ} {M : Set V}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ m M) {q : ℕ} {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj}) {x : M}
    (hx : x ∈ Set.univ \ complexSupportLevel (q := q) V 𝒟 0) :
    ∃ (U F : Set M),
      IsOpen U ∧ x ∈ U ∧ F ⊆ U ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ m (Subtype.val '' F) ∧
      U ⊆ F ∧
      ∀ y ∈ U, Module.finrank ℂ ↥(𝒟 y ⊓ complexSubmanifoldTangentSubspace V F y) < q := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hx0 : x ∉ Grassmannian.SubspaceBundle.support
      (Grassmannian.inducedGrassmannian ℂ q V 𝒟) := by
    simpa only [complexSupportLevel, complexGrassmannianDerivedIter,
      OrdinalApprox.gfpApprox_zero] using hx.2
  obtain ⟨U₀, hU₀_nhds, hlt⟩ := (Grassmannian.notMem_support_inducedGrassmannian_iff h𝒟 x).mp hx0
  obtain ⟨U, hUU₀, hU_open, hxU⟩ := mem_nhds_iff.mp hU₀_nhds
  obtain ⟨U_V, hU_V_open, hU_eq⟩ := isOpen_induced_iff.mp hU_open
  have himg : (Subtype.val '' U : Set V) = M ∩ U_V := by
    ext v; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, exists_prop,
      mem_inter_iff, ← hU_eq, mem_preimage]
  refine ⟨U, U, hU_open, hxU, Subset.rfl, ?_, Subset.rfl, fun y hyU ↦ ?_⟩
  · rw [himg]; exact Manifold.isEmbeddedSubmanifold_inter_isOpen hM hU_V_open
  · exact (Submodule.finrank_mono
      (inf_le_left : 𝒟 y ⊓ complexSubmanifoldTangentSubspace V U y ≤ 𝒟 y)).trans_lt
        (hlt y (hUU₀ hyU))

private theorem exists_local_embeddedSubmanifold_subset_ambient {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ} {M : Set V}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ m M) {S : Set M} {x : M} (hx : x ∈ S) :
    ∃ (U_V F_V : Set V),
      IsOpen U_V ∧ x.1 ∈ U_V ∧ F_V ⊆ U_V ∧ F_V ⊆ M ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞
        (Module.finrank ℝ (Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) (Subtype.val '' S) x.1))
        F_V ∧
      (Subtype.val '' S) ∩ U_V ⊆ F_V ∧
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) F_V x.1 =
        Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) (Subtype.val '' S) x.1 := by
  let S_V : Set V := Subtype.val '' S
  let p : V := x.1
  have hpS : p ∈ S_V := ⟨x, hx, rfl⟩
  let T : Submodule ℝ V := Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) S_V p
  let d : ℕ := Module.finrank ℝ T
  let r : ℕ := Module.finrank ℝ V - d
  let r_M : ℕ := Module.finrank ℝ V - m
  have hne_top : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  obtain ⟨W_M, h_M, hW_M_open, hpW_M, hh_M_smooth, hMW_M, hsurj_M, _⟩ :=
    hM.exists_local_submersion (by simp : (1 : ℕ∞ω) ≤ ∞) x.2
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hW_M_open p hpW_M
  let b : ContDiffBump p :=
    { rIn := R / 3, rOut := R / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  have hb_supp : ∀ z : V, b.toFun z ≠ 0 → z ∈ W_M := fun z hbz ↦ hR_sub
    (Metric.ball_subset_ball (by linarith) (by
      by_contra hnot; rw [Metric.mem_ball, not_lt] at hnot
      exact hbz (b.zero_of_le_dist (by dsimp [b]; linarith))))
  let IS : Submodule ℝ C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯ :=
    { carrier := {f : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯ | ∀ z ∈ S_V, f z = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f₁ f₂} hf₁ hf₂ z hz ↦ by simp [hf₁ z hz, hf₂ z hz]
      smul_mem' := fun c {f} hf z hz ↦ by simp [hf z hz] }
  have hM_vanish : ∀ (j : Fin r_M),
      ∃ fj : IS,
        (∀ z : V, b.toFun z = 1 → fj.1 z = 0 → h_M z j = 0) ∧
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) fj.1 p : V →L[ℝ] ℝ) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r_M ↦ ℝ) j).comp
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r_M → ℝ) h_M p : V →L[ℝ] (Fin r_M → ℝ)) := by
    intro j
    have hj_smooth : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun z ↦ h_M z j) W_M :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r_M ↦ ℝ)
        j).contDiff.contMDiff.comp_contMDiffOn hh_M_smooth
    have hmul_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun z ↦ b.toFun z * h_M z j) := by
      rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]; intro z
      by_cases hz_ball : z ∈ Metric.ball p R
      · exact b.contDiff.contDiffAt.mul (contMDiffAt_iff_contDiffAt.mp
          (hj_smooth.contMDiffAt (hW_M_open.mem_nhds (hR_sub hz_ball))))
      · have hgerm0 : (fun w ↦ b.toFun w * h_M w j) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(Metric.isClosed_closedBall (x := p) (ε := R / 2)).isOpen_compl.mem_nhds
            (fun hm ↦ hz_ball (Metric.closedBall_subset_ball (by linarith) hm))] with w hw
          have hbw : b.toFun w = 0 := b.zero_of_le_dist (by
            rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hw; dsimp [b]; linarith)
          simp [hbw]
        exact contDiffAt_const.congr_of_eventuallyEq hgerm0
    let fjMap : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun z ↦ b.toFun z * h_M z j, hmul_smooth⟩
    have hfj_IS : fjMap ∈ IS := by
      rintro z ⟨y, _, rfl⟩
      by_cases hyW : y.1 ∈ W_M
      · have hhy : h_M y.1 = 0 := by
          have hmem := Set.ext_iff.1 hMW_M y.1
          simp only [mem_inter_iff, y.2, hyW, true_and, mem_ofPred_eq] at hmem; exact hmem.1 trivial
        change b.toFun y.1 * h_M y.1 j = 0; simp [hhy]
      · have hbw : b.toFun y.1 = 0 := by by_contra h0; exact hyW (hb_supp y.1 h0)
        change b.toFun y.1 * h_M y.1 j = 0; simp [hbw]
    refine ⟨⟨fjMap, hfj_IS⟩, fun z hbz hfz ↦ ?_, ?_⟩
    · change b.toFun z * h_M z j = 0 at hfz; rwa [hbz, one_mul] at hfz
    · have hg_germ : (fjMap : V → ℝ) =ᶠ[𝓝 p] fun z ↦ h_M z j := by
        filter_upwards [b.eventuallyEq_one] with z hz
        change b.toFun z * h_M z j = h_M z j; rw [hz, Pi.one_apply, one_mul]
      have hdh := (hh_M_smooth.contMDiffAt (hW_M_open.mem_nhds hpW_M)).mdifferentiableAt hne_top
      rw [hg_germ.mfderiv_eq]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r_M ↦ ℝ) j).hasMFDerivAt.comp p
        hdh.hasMFDerivAt).mfderiv
  let D : IS →ₗ[ℝ] (V →L[ℝ] ℝ) :=
    { toFun := fun f ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f.1 p : V →L[ℝ] ℝ)
      map_add' := fun f₁ f₂ ↦ mfderiv_add
        ((f₁.1.contMDiff.mdifferentiable hne_top) p) ((f₂.1.contMDiff.mdifferentiable hne_top) p)
      map_smul' := fun c f ↦ by
        have hcomp := ((ContinuousLinearMap.lsmul ℝ ℝ c).hasMFDerivAt.comp p
          ((f.1.contMDiff.mdifferentiable hne_top) p).hasMFDerivAt).mfderiv
        ext v; exact DFunLike.congr_fun hcomp v }
  let R_sub : Submodule ℝ (V →L[ℝ] ℝ) := LinearMap.range D
  let toDual : (V →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := ContinuousLinearMap.toLinearMap, invFun := LinearMap.toContinuousLinearMap,
      left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let W_dual : Submodule ℝ (Module.Dual ℝ V) := Submodule.map toDual.toLinearMap R_sub
  have hW_coann : W_dual.dualCoannihilator = T := by
    ext v; rw [Submodule.mem_dualCoannihilator]; dsimp only [W_dual, R_sub]
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_range]
    exact ⟨fun h f hf ↦ h (toDual (D ⟨f, hf⟩)) ⟨D ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩,
      by rintro h _ ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩; exact h f hf⟩
  have hfinR : Module.finrank ℝ R_sub = r := by
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq W_dual; rw [hW_coann] at h1
    have hRW := (toDual.submoduleMap R_sub).finrank_eq; dsimp only [W_dual] at h1; omega
  let fM : Fin r_M → IS := fun j ↦ Classical.choose (hM_vanish j)
  have hfM_vanish := fun j ↦ (Classical.choose_spec (hM_vanish j)).1
  have hfM_deriv := fun j ↦ (Classical.choose_spec (hM_vanish j)).2
  have hli_M : LinearIndependent ℝ (fun j : Fin r_M ↦ (⟨D (fM j), ⟨fM j, rfl⟩⟩ : R_sub)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : (∑ j : Fin r_M, c j • D (fM j)) = 0 := by simpa using congrArg Subtype.val hc
    intro j; obtain ⟨(v : V), hv⟩ := hsurj_M (Pi.single j (1 : ℝ))
    have h0 := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) hc0
    change (∑ j : Fin r_M, c j • D (fM j)) v = 0 at h0
    rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) v, map_sum] at h0
    have hterm : ∀ i : Fin r_M,
        ContinuousLinearMap.apply ℝ ℝ v (c i • D (fM i)) = if i = j then c j else 0 := fun i ↦ by
      rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]
      have hDfM : D (fM i) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r_M ↦ ℝ) i).comp
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r_M → ℝ) h_M p : V →L[ℝ] (Fin r_M → ℝ)) := hfM_deriv i
      rw [hDfM]
      change c i * ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r_M → ℝ) h_M ↑x) v i) = _
      have hvi := congrFun hv i
      rw [hvi, Pi.single_apply]; split_ifs with hij <;> simp [hij]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0; exact h0
  let R₀ : Submodule ℝ R_sub :=
    Submodule.span ℝ (Set.range (fun j : Fin r_M ↦ (⟨D (fM j), ⟨fM j, rfl⟩⟩ : R_sub)))
  have hfinR₀ : Module.finrank ℝ R₀ = r_M := by rw [finrank_span_eq_card hli_M, Fintype.card_fin]
  obtain ⟨R₁, hcompl⟩ := Submodule.exists_isCompl R₀
  have hfinR₁ : Module.finrank ℝ R₁ = r - r_M := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq R₀ R₁
    rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot] at hsum; omega
  let b₁ : Module.Basis (Fin (r - r_M)) ℝ R₁ := Module.finBasisOfFinrankEq ℝ R₁ hfinR₁
  let f₁ : Fin (r - r_M) → IS := fun k ↦ Classical.choose (b₁ k).1.2
  have hf₁_spec : ∀ k : Fin (r - r_M), D (f₁ k) = (b₁ k).1.1 :=
    fun k ↦ Classical.choose_spec (b₁ k).1.2
  let r' : ℕ := r_M + (r - r_M)
  have hr'_eq : r' = r := by
    have hr_ge : r_M ≤ r := (hfinR₀ ▸ Submodule.finrank_le R₀).trans_eq hfinR; omega
  let fAll : Fin r' → IS := Fin.addCases fM f₁
  let g : V → (Fin r' → ℝ) := fun z i ↦ (fAll i).1 z
  have hg_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) ∞ g :=
    contMDiff_pi_module_iff.2 fun i ↦ (fAll i).1.contMDiff
  have hspan_all : Submodule.span ℝ (Set.range (fun i : Fin r' ↦ D (fAll i))) = R_sub := by
    apply le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨fAll i, rfl⟩))
    intro L hLR
    obtain ⟨u₀, hu₀, u₁, hu₁, hu_eq⟩ := Submodule.mem_sup.mp
      (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : (⟨L, hLR⟩ : R_sub) ∈ R₀ ⊔ R₁)
    have h0_mem : u₀.1 ∈ Submodule.span ℝ (Set.range (fun i : Fin r' ↦ D (fAll i))) := by
      have hu₀' : u₀ ∈ R₀ := hu₀; rw [Submodule.mem_span_range_iff_exists_fun] at hu₀'
      rcases hu₀' with ⟨c, hc⟩
      rw [← congrArg Subtype.val hc, Submodule.coe_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [Submodule.coe_smul]
        have hcast : D (fAll (Fin.castAdd (r - r_M) j)) = D (fM j) := by
          dsimp only [fAll]; rw [Fin.addCases_left]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range.mpr ⟨Fin.castAdd (r - r_M) j, hcast⟩))
    have h1_mem : u₁.1 ∈ Submodule.span ℝ (Set.range (fun i : Fin r' ↦ D (fAll i))) := by
      let w₁ : R₁ := ⟨u₁, hu₁⟩
      have hrepr : (∑ k : Fin (r - r_M), b₁.repr w₁ k • (b₁ k).1.1) = u₁.1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg (fun x : R₁ ↦ x.1.1) (b₁.sum_repr w₁)
      rw [← hrepr]
      exact Submodule.sum_mem _ fun k _ ↦ by
        have hnat : D (fAll (Fin.natAdd r_M k)) = (b₁ k).1.1 := by
          dsimp only [fAll]; rw [Fin.addCases_right]; exact hf₁_spec k
        exact Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range.mpr ⟨Fin.natAdd r_M k, hnat⟩))
    have hu_val : u₀.1 + u₁.1 = L := congrArg Subtype.val hu_eq
    rw [← hu_val]; exact Submodule.add_mem _ h0_mem h1_mem
  have hg_mfderiv : ∀ (v : V) (i : Fin r'),
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p) v i = D (fAll i) v := by
    have hpi : HasFDerivAt g (ContinuousLinearMap.pi fun i ↦ D (fAll i)) p :=
      hasFDerivAt_pi.2 fun i ↦ by
        have hdiff : DifferentiableAt ℝ (fAll i).1 p :=
          (contMDiffAt_iff_contDiffAt.mp ((fAll i).1.contMDiff.contMDiffAt)).differentiableAt
            (by simp)
        have hmd := ((fAll i).1.contMDiff.mdifferentiable hne_top) p
        have hD : D (fAll i) = fderiv ℝ (fAll i).1 p := by
          change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fAll i).1 p : V →L[ℝ] ℝ) = fderiv ℝ (fAll i).1 p
          rw [hmd.mfderiv, 𝓘(ℝ, V).range_eq_univ, fderivWithin_univ]
          rfl
        rw [hD]; exact hdiff.hasFDerivAt
    have hmf_g : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p =
        (ContinuousLinearMap.pi fun i ↦ D (fAll i) : V →L[ℝ] (Fin r' → ℝ)) :=
      hpi.hasMFDerivAt.mfderiv
    intro v i
    exact congrFun (DFunLike.congr_fun hmf_g v) i
  have hker : LinearMap.ker
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p : V →L[ℝ] (Fin r' → ℝ)).toLinearMap = T := by
    ext (v : V)
    have hiff : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p) v = (0 : Fin r' → ℝ) ↔
        ∀ i : Fin r', (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p) v i = 0 :=
      ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p) v = (0 : Fin r' → ℝ) ↔ v ∈ T
    rw [hiff]; simp only [hg_mfderiv]
    refine ⟨fun hv ↦ ?_, fun hv i ↦ hv (fAll i).1 (fAll i).2⟩
    rw [← hW_coann, Submodule.mem_dualCoannihilator]
    rintro _ ⟨L, hLR, rfl⟩
    rw [← hspan_all, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hLR
    rcases hLR with ⟨c, rfl⟩; rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      change c i * D (fAll i) v = 0; rw [hv i, mul_zero]
  have hsurj : Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p) := by
    let L := (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r' → ℝ) g p : V →L[ℝ] (Fin r' → ℝ)).toLinearMap
    have hrr : Module.finrank ℝ (LinearMap.range L) + d = Module.finrank ℝ V := by
      have h0 := LinearMap.finrank_range_add_finrank_ker L; rwa [hker] at h0
    have hm_le : m ≤ Module.finrank ℝ V :=
      ((Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, V) ∞ m M).mp hM).1
    have hd_le : d ≤ Module.finrank ℝ V := Submodule.finrank_le T
    have hfin_range : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (Fin r' → ℝ) := by
      rw [Module.finrank_fin_fun ℝ]
      have hr'_val : r' = (Module.finrank ℝ V - m) +
          ((Module.finrank ℝ V - d) - (Module.finrank ℝ V - m)) := rfl
      omega
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin_range)
  have hsub := ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
    hg_smooth.contMDiffOn isOpen_univ (mem_univ p) (by simp : (1 : ℕ∞ω) ≤ ∞) hsurj
  obtain ⟨U_b, hU_b_sub, hU_b_open, hpU_b⟩ := mem_nhds_iff.mp b.eventuallyEq_one
  let U_V : Set V := hsub.domChart.source ∩ U_b ∩ W_M
  let F_V : Set V := {z ∈ U_V | g z = 0}
  have hU_V_open : IsOpen U_V := (hsub.domChart.open_source.inter hU_b_open).inter hW_M_open
  have hpU_V : p ∈ U_V := ⟨⟨hsub.mem_domChart_source, hpU_b⟩, hpW_M⟩
  have hF_V_sub_M : F_V ⊆ M := by
    intro z ⟨hzU_V, hgz⟩
    have hhz : h_M z = 0 := funext fun j ↦ by
      have hgj : (fAll (Fin.castAdd (r - r_M) j)).1 z = 0 := congrFun hgz _
      simp only [fAll, Fin.addCases_left] at hgj; exact hfM_vanish j z (hU_b_sub hzU_V.1.2) hgj
    have hmem := Set.ext_iff.1 hMW_M z
    simp only [mem_inter_iff, hzU_V.2, and_true, mem_ofPred_eq] at hmem; exact hmem.2 ⟨trivial, hhz⟩
  have hSUF : S_V ∩ U_V ⊆ F_V := fun z ⟨hzS, hzU_V⟩ ↦ ⟨hzU_V, funext fun i ↦ (fAll i).2 z hzS⟩
  have hFU_eq : F_V ∩ U_V = {z ∈ U_V | g z = 0} := by
    ext z; simp only [F_V, mem_inter_iff, mem_ofPred_eq]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
  have hsub_F : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ d F_V := by
    have h1 : ∀ (k : ℕ) (hk : k = r) (g₀ : V → (Fin k → ℝ)),
        ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin k → ℝ) ∞ g₀ →
        F_V ∩ U_V = {z ∈ U_V | g₀ z = 0} →
        (∀ y ∈ F_V, Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin k → ℝ) g₀ y)) →
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ d F_V := by
      rintro k rfl g₀ hg₀ hFU₀ hsurj₀
      exact Manifold.isEmbeddedSubmanifold_of_local_submersion (d := d) (by simp : (1 : ℕ∞ω) ≤ ∞)
        (Submodule.finrank_le T) fun y hyF ↦
          ⟨U_V, g₀, hU_V_open, hyF.1, hg₀.contMDiffOn, hFU₀, hsurj₀ y hyF⟩
    exact h1 r' hr'_eq g hg_smooth hFU_eq fun y hyF ↦
      hsub.surjective_mfderiv_of_mem (by simp) hyF.1.1.1
  refine ⟨U_V, F_V, hU_V_open, hpU_V, fun _ hz ↦ hz.1, hF_V_sub_M, ?_, hSUF, ?_⟩
  · change Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ d F_V
    exact hsub_F
  · rw [Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
      (by simp : (1 : ℕ∞ω) ≤ ∞) hU_V_open hpU_V (hSUF ⟨hpS, hpU_V⟩)
      hg_smooth.contMDiffOn hFU_eq hsurj, hker]

/-- **Remark 2.8 (complex Proposition `pro_holdimlessq`, `α ∈ A` strata)**: for every
`α ∈ complexDiffOrdinals V 𝒟` and `x ∈ S_α \ S_{α+1}`, there exist an open neighborhood `U` of
`x` and a `C^∞` embedded submanifold `F ⊆ U` (`F ⊆ M ⊆ V`) such that `S_α ∩ U ⊆ F` and
`dim_ℂ (𝒟_y ∩ H_y F) < q` for all `y ∈ U`. -/
theorem complex_exists_local_submanifold_finrank_inter_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {m : ℕ} {M : Set V}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ m M) {q : ℕ} {𝒟 : M → Submodule ℂ V}
    (h𝒟 : IsClosed {z : TotalSpace V (Bundle.Trivial M V) | z.2 ∈ 𝒟 z.proj})
    {α : Ordinal} {x : M}
    (hx : x ∈ complexSupportLevel (q := q) V 𝒟 α \ complexSupportLevel (q := q) V 𝒟 (α + 1)) :
    ∃ (d : ℕ) (U F : Set M),
      IsOpen U ∧ x ∈ U ∧ F ⊆ U ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ d (Subtype.val '' F) ∧
      complexSupportLevel (q := q) V 𝒟 α ∩ U ⊆ F ∧
      ∀ y ∈ U, Module.finrank ℂ ↥(𝒟 y ⊓ complexSubmanifoldTangentSubspace V F y) < q := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hne_top : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  set Sα := complexSupportLevel (q := q) V 𝒟 α
  have hxSα : x ∈ Sα := hx.1
  have hfin_x : Module.finrank ℂ ↥(𝒟 x ⊓ complexifiedZariskiTangentSubspace V Sα x) < q := by
    rw [← not_le, ← Grassmannian.exists_mem_inducedGrassmannian_proj_eq_iff
      (F := V) (E := Bundle.Trivial M V)
      (fun y : M ↦ 𝒟 y ⊓ complexifiedZariskiTangentSubspace V Sα y) x]
    rintro ⟨p, hp, hpx⟩; apply hx.2
    rw [complexSupportLevel, complexGrassmannianDerivedIter_succ_eq_inter]
    exact ⟨p, ⟨fun _ hv ↦ (hp hv).2, fun _ hv ↦ (hp hv).1⟩, hpx⟩
  set d := Module.finrank ℝ
    (Manifold.smoothZariskiTangentSubspace 𝓘(ℝ, V) (Subtype.val '' Sα) x.1)
  obtain ⟨U₀_V, F₀_V, hU₀_V_open, hxU₀_V, _, hF₀_V_sub_M, hF₀_emb, hS_sub_V, hF₀_tan⟩ :=
    exists_local_embeddedSubmanifold_subset_ambient hM hxSα
  set r := Module.finrank ℝ V - d
  obtain ⟨W_V, g, hW_V_open, hxW_V, hg_smooth, hFW_V, _, hker_x⟩ :=
    hF₀_emb.exists_local_submersion (by simp : (1 : ℕ∞ω) ≤ ∞)
      (hS_sub_V ⟨⟨x, hxSα, rfl⟩, hxU₀_V⟩)
  let B₀ : Set M := Subtype.val ⁻¹' (U₀_V ∩ W_V)
  have hB₀_open : IsOpen B₀ := (hU₀_V_open.inter hW_V_open).preimage continuous_subtype_val
  have hxB₀ : x ∈ B₀ := ⟨hxU₀_V, hxW_V⟩
  let dg : V → (V →L[ℝ] (Fin r → ℝ)) :=
    fun u ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r → ℝ) g u : V →L[ℝ] (Fin r → ℝ))
  let gExt : V → (Fin r → (V →L[ℂ] ℂ)) := fun u i ↦
    StrongDual.extendRCLike
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp (dg u))
  let 𝒢 : B₀ → Submodule ℂ V := fun y ↦
    𝒟 y.1 ⊓ ⨅ i : Fin r, LinearMap.ker (gExt y.1.1 i).toLinearMap
  have h𝒢_closed : IsClosed {z : TotalSpace V (Bundle.Trivial B₀ V) | z.2 ∈ 𝒢 z.proj} := by
    have hsnd_val : Continuous fun z : TotalSpace V (Bundle.Trivial B₀ V) ↦ z.2 :=
      continuous_snd_trivial_totalSpace_c
    have hproj_B : Continuous fun z : TotalSpace V (Bundle.Trivial B₀ V) ↦ z.proj.1 :=
      continuous_subtype_val.comp (FiberBundle.continuous_proj V (Bundle.Trivial B₀ V))
    have htoM_cont : Continuous fun z : TotalSpace V (Bundle.Trivial B₀ V) ↦
        @TotalSpace.mk' M (Bundle.Trivial M V) V z.proj.1 z.2 := by
      let eM := trivializationAt V (Bundle.Trivial M V) x
      exact (eM.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (hproj_B.prodMk hsnd_val) fun _ ↦ mem_univ _).congr fun _ ↦ rfl
    have hfd_cont : ContinuousOn (fderiv ℝ g) W_V :=
      (contMDiffOn_iff_contDiffOn.mp hg_smooth).continuousOn_fderiv_of_isOpen hW_V_open (by simp)
    have hdg_eq : ∀ u ∈ W_V, dg u = fderiv ℝ g u := fun u hu ↦ by
      have hmd := (hg_smooth.contMDiffAt (hW_V_open.mem_nhds hu)).mdifferentiableAt hne_top
      dsimp only [dg]; rw [hmd.mfderiv, 𝓘(ℝ, V).range_eq_univ, fderivWithin_univ]; rfl
    have heq : {z : TotalSpace V (Bundle.Trivial B₀ V) | z.2 ∈ 𝒢 z.proj} =
        ((fun z : TotalSpace V (Bundle.Trivial B₀ V) ↦
          @TotalSpace.mk' M (Bundle.Trivial M V) V z.proj.1 z.2) ⁻¹'
          {p : TotalSpace V (Bundle.Trivial M V) | p.2 ∈ 𝒟 p.proj}) ∩
        ⋂ i : Fin r, ((fun z : TotalSpace V (Bundle.Trivial B₀ V) ↦
          gExt z.proj.1.1 i z.2) ⁻¹' ({0} : Set ℂ)) := by
      ext z; simp only [𝒢, mem_ofPred_eq, Submodule.mem_inf, Submodule.mem_iInf,
        LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_inter_iff, mem_preimage,
        mem_iInter, mem_singleton_iff]
    rw [heq]; refine (h𝒟.preimage htoM_cont).inter (isClosed_iInter fun i ↦ ?_)
    have hrow_cont : Continuous fun z : TotalSpace V (Bundle.Trivial B₀ V) ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
          (fderiv ℝ g z.proj.1.1) :=
      ((ContinuousLinearMap.compL ℝ V (Fin r → ℝ) ℝ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i)).continuous.comp
        (hfd_cont.comp_continuous (continuous_subtype_val.comp hproj_B) fun z ↦ z.proj.2.2)
    have hext_cont : Continuous fun z : TotalSpace V (Bundle.Trivial B₀ V) ↦
        gExt z.proj.1.1 i :=
      ((StrongDual.extendRCLikeL (𝕜 := ℂ) (F := V)).continuous.comp hrow_cont).congr fun z ↦ by
        dsimp only [gExt]; rw [hdg_eq z.proj.1.1 z.proj.2.2]; rfl
    exact isClosed_singleton.preimage (hext_cont.clm_apply hsnd_val)
  have hker_gExt : ∀ (u : V) (v : V),
      v ∈ (⨅ i : Fin r, LinearMap.ker (gExt u i).toLinearMap) ↔
        v ∈ LinearMap.ker (dg u).toLinearMap ∧
          Complex.I • v ∈ LinearMap.ker (dg u).toLinearMap := by
    intro u v; simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      gExt, StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    · have hc := congrArg Complex.re (h i)
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, one_mul, sub_self, sub_zero, Pi.zero_apply,
        Complex.zero_re] using hc
    · have hc := congrArg Complex.im (h i)
      simpa only [Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add, zero_sub, neg_eq_zero,
        Pi.zero_apply, Complex.zero_im] using hc
    · rw [congrFun h1 i, congrFun h2 i]; simp
  let V_open : Set B₀ := {y : B₀ | Module.finrank ℂ (𝒢 y) < q}
  have hx_mem_V : (⟨x, hxB₀⟩ : B₀) ∈ V_open := by
    change Module.finrank ℂ (𝒢 ⟨x, hxB₀⟩) < q
    have h𝒢_x : 𝒢 ⟨x, hxB₀⟩ = 𝒟 x ⊓ complexifiedZariskiTangentSubspace V Sα x := by
      ext v; simp only [𝒢, Submodule.mem_inf, hker_gExt x.1 v,
        mem_complexifiedZariskiTangentSubspace_iff_smoothZariski]
      change v ∈ 𝒟 x ∧ v ∈ LinearMap.ker (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r → ℝ) g x.1).toLinearMap ∧
        Complex.I • v ∈ LinearMap.ker (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin r → ℝ) g x.1).toLinearMap ↔ _
      rw [hker_x, hF₀_tan]
    rw [h𝒢_x]; exact hfin_x
  let U : Set M := (Subtype.val : B₀ → M) '' V_open
  have hU_open : IsOpen U :=
    hB₀_open.isOpenMap_subtype_val V_open (Grassmannian.isOpen_setOf_finrank_lt h𝒢_closed)
  have hUU₀ : U ⊆ Subtype.val ⁻¹' U₀_V := by rintro _ ⟨y, _, rfl⟩; exact y.2.1
  have hUW : U ⊆ Subtype.val ⁻¹' W_V := by rintro _ ⟨y, _, rfl⟩; exact y.2.2
  let F : Set M := (Subtype.val ⁻¹' F₀_V) ∩ U
  have himg_F : (Subtype.val '' F : Set V) = F₀_V ∩ (Subtype.val '' U) := by
    ext z; simp only [F, mem_image, mem_inter_iff, mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hzM, hzF₀, hzU⟩ ↦ ⟨hzF₀, hzM, hzU⟩, fun ⟨hzF₀, hzM, hzU⟩ ↦ ⟨hzM, hzF₀, hzU⟩⟩
  obtain ⟨U_V_open, hU_V_open_isOpen, hU_V_open_eq⟩ := isOpen_induced_iff.mp hU_open
  have himg_U : (Subtype.val '' U : Set V) = M ∩ U_V_open := by
    ext z; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, exists_prop,
      mem_inter_iff, ← hU_V_open_eq, mem_preimage]
  have hF_emb_V : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ∞ d (Subtype.val '' F) := by
    rw [himg_F, himg_U, ← inter_assoc, inter_eq_left.mpr hF₀_V_sub_M]
    exact Manifold.isEmbeddedSubmanifold_inter_isOpen hF₀_emb hU_V_open_isOpen
  have hgF : ∀ z ∈ Subtype.val '' F, g z = 0 := by
    rintro _ ⟨y, ⟨hyF₀, hyU⟩, rfl⟩
    have hyFW : y.1 ∈ F₀_V ∩ W_V := ⟨hyF₀, hUW hyU⟩; rw [hFW_V] at hyFW; exact hyFW.2
  refine ⟨d, U, F, hU_open, ⟨⟨x, hxB₀⟩, hx_mem_V, rfl⟩, inter_subset_right, hF_emb_V,
    fun z ⟨hzS, hzU⟩ ↦ ⟨hS_sub_V ⟨⟨z, hzS, rfl⟩, hUU₀ hzU⟩, hzU⟩, fun y hyU ↦ ?_⟩
  obtain ⟨yB, hyBV, rfl⟩ := hyU
  have htan_le : complexSubmanifoldTangentSubspace V F yB.1 ≤
      ⨅ i : Fin r, LinearMap.ker (gExt yB.1.1 i).toLinearMap := by
    intro v hv; rw [hker_gExt]
    have hreal_le := submanifoldTangentSubspace_le_ker_mfderiv_of_vanish_c 𝓘(ℝ, V)
      (by simp : (1 : ℕ∞ω) ≤ ∞) hW_V_open hg_smooth hgF (hUW ⟨yB, hyBV, rfl⟩)
    exact ⟨hreal_le hv.1, hreal_le hv.2⟩
  exact (Submodule.finrank_mono (inf_le_inf_left (𝒟 yB.1) htan_le)).trans_lt hyBV

end ComplexDistributions

end Papers.arxiv_2505_17693

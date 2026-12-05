module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.OpenSubgroup
public import Papers.arxiv_2511_13908.ExtremalSigmaCompact
public import TauCeti.MeasureTheory.Group.OpenSubgroup

import PaperLib.RepresentationTheory.PositiveDefinite.Basic

/-!
# Open Subgroup Reduction and General Existence of Extremal Functions

This module formalizes the second half of Section 4.3 (`main.tex:614-713`) of Ramabulana's paper
*"Delsarte-type extremal problems and convolution roots on homogeneous spaces"*
(`arXiv:2511.13908v1`):

* **Lemma 12 (`restrictextendKbi_restrict`, `restrictextendKbi_extend_complex`,
  `restrictextendKbi_extend`, `main.tex:625-631`)**: preservation of `K`-bi-invariance under
  subgroup restriction and trivial extension.
* **Lemma 13 (`extensionlemma`, `main.tex:635-640`)** and **Lemma 14 (`restrictionlemma`,
  `main.tex:642-644`)**: preservation of `F_GK` under open-subgroup trivial extension and
  restriction.
* **Lemma 15 (`sigma_compact_lemma`, `main.tex:651-653`)** and **Lemma 16 (`Kreduction`,
  `main.tex:655-698`)**: `σ`-compact open subgroup reduction `C_GK μ K U V = C_GK μ_H K_H U_H V_H`.
* **Theorem 17 (`generalKtheorem`, `main.tex:699-710`)** and **Theorem 18 (`generalKtheorem_quot`,
  `main.tex:712-713`)**: existence of extremal functions for `C_GK μ K U V` and `C_quot μ K U V` on
  general locally compact Hausdorff groups.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ENNReal

namespace Papers.arxiv_2511_13908

/-- Real-valued trivial extension `φ̃ : G → ℝ` of `φ : H → ℝ` by `0` outside `H ≤ G`
(`main.tex:616-622`). -/
def realTrivialExtension {G : Type*} [Group G] (H : Subgroup G) (φ : H → ℝ) (g : G) : ℝ :=
  (H.trivialExtension (fun h : H ↦ (φ h : ℂ)) g).re

theorem coe_realTrivialExtension {G : Type*} [Group G] (H : Subgroup G) (φ : H → ℝ) (g : G) :
    (realTrivialExtension H φ g : ℂ) = H.trivialExtension (fun h : H ↦ (φ h : ℂ)) g := by
  by_cases hg : g ∈ H
  · simp [realTrivialExtension, Subgroup.trivialExtension_of_mem H _ hg]
  · simp [realTrivialExtension, Subgroup.trivialExtension_of_notMem H _ hg]

@[simp]
theorem realTrivialExtension_of_mem {G : Type*} [Group G] (H : Subgroup G) (φ : H → ℝ)
    {g : G} (hg : g ∈ H) : realTrivialExtension H φ g = φ ⟨g, hg⟩ := by
  simp [realTrivialExtension, Subgroup.trivialExtension_of_mem H _ hg]

@[simp]
theorem realTrivialExtension_of_notMem {G : Type*} [Group G] (H : Subgroup G) (φ : H → ℝ)
    {g : G} (hg : g ∉ H) : realTrivialExtension H φ g = 0 := by
  simp [realTrivialExtension, Subgroup.trivialExtension_of_notMem H _ hg]

theorem realTrivialExtension_coe {G : Type*} [Group G] (H : Subgroup G) (φ : H → ℝ) (h : H) :
    realTrivialExtension H φ h = φ h :=
  realTrivialExtension_of_mem H φ h.2

theorem realTrivialExtension_one {G : Type*} [Group G] (H : Subgroup G) (φ : H → ℝ) :
    realTrivialExtension H φ 1 = φ 1 :=
  realTrivialExtension_of_mem H φ H.one_mem

/-- Topological group isomorphism `K ≃ₜ* K.subgroupOf H` when `K ≤ H`. -/
def subgroupOfHomeoMulEquiv {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G)
    {K : Subgroup G} (hKH : K ≤ H) : K ≃ₜ* K.subgroupOf H where
  toFun k := ⟨⟨k.1, hKH k.2⟩, Subgroup.mem_subgroupOf.mpr k.2⟩
  invFun k := ⟨k.1.1, Subgroup.mem_subgroupOf.mp k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)
  continuous_invFun :=
    continuous_induced_rng.mpr
      ((continuous_subtype_val (p := (· ∈ H))).comp
        (continuous_subtype_val (p := (· ∈ K.subgroupOf H))))

/-- **Lemma 12(i) (`restrictextendKbi_restrict`, `main.tex:628`)**: restricting a `K`-bi-invariant
function `f : G → E` to a subgroup `H` yields a `(K.subgroupOf H)`-bi-invariant function. -/
theorem restrictextendKbi_restrict {G E : Type*} [Group G] (K H : Subgroup G)
    {f : G → E} (hf : TauCeti.IsBiInvariant K f) :
    TauCeti.IsBiInvariant (K.subgroupOf H) (fun h : H ↦ f h) := by
  rw [TauCeti.isBiInvariant_iff]
  intro h k₁ k₂
  have hk₁ : ((k₁ : H) : G) ∈ K := Subgroup.mem_subgroupOf.mp k₁.2
  have hk₂ : ((k₂ : H) : G) ∈ K := Subgroup.mem_subgroupOf.mp k₂.2
  exact hf.apply h ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩

/-- **Lemma 12(ii), complex-valued (`restrictextendKbi_extend_complex`, `main.tex:629`)**: trivial
extension `H.trivialExtension f : G → ℂ` of a `(K.subgroupOf H)`-bi-invariant function is
`K`-bi-invariant. -/
theorem restrictextendKbi_extend_complex {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    {f : H → ℂ} (hf : TauCeti.IsBiInvariant (K.subgroupOf H) f) :
    TauCeti.IsBiInvariant K (H.trivialExtension f) := by
  rw [TauCeti.isBiInvariant_iff]
  intro g k₁ k₂
  have hk₁H : (k₁ : G) ∈ H := hKH k₁.2
  have hk₂H : (k₂ : G) ∈ H := hKH k₂.2
  by_cases hg : g ∈ H
  · have hmulH : (k₁ : G) * g * (k₂ : G) ∈ H := H.mul_mem (H.mul_mem hk₁H hg) hk₂H
    rw [Subgroup.trivialExtension_of_mem H f hmulH, Subgroup.trivialExtension_of_mem H f hg]
    let k₁' : K.subgroupOf H := ⟨⟨k₁, hk₁H⟩, Subgroup.mem_subgroupOf.mpr k₁.2⟩
    let k₂' : K.subgroupOf H := ⟨⟨k₂, hk₂H⟩, Subgroup.mem_subgroupOf.mpr k₂.2⟩
    exact hf.apply ⟨g, hg⟩ k₁' k₂'
  · have hmul_not : (k₁ : G) * g * (k₂ : G) ∉ H := fun hmem ↦ by
      have hg' : (k₁ : G)⁻¹ * ((k₁ : G) * g * (k₂ : G)) * (k₂ : G)⁻¹ ∈ H :=
        H.mul_mem (H.mul_mem (H.inv_mem hk₁H) hmem) (H.inv_mem hk₂H)
      exact hg (by simpa [mul_assoc] using hg')
    rw [Subgroup.trivialExtension_of_notMem H f hmul_not,
      Subgroup.trivialExtension_of_notMem H f hg]

/-- **Lemma 12(ii), real-valued (`restrictextendKbi_extend`, `main.tex:629`)**: trivial extension
`realTrivialExtension H f : G → ℝ` of a `(K.subgroupOf H)`-bi-invariant function is
`K`-bi-invariant. -/
theorem restrictextendKbi_extend {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H)
    {f : H → ℝ} (hf : TauCeti.IsBiInvariant (K.subgroupOf H) f) :
    TauCeti.IsBiInvariant K (realTrivialExtension H f) := by
  have hfℂ : TauCeti.IsBiInvariant (K.subgroupOf H) (fun h : H ↦ (f h : ℂ)) := by
    rw [TauCeti.isBiInvariant_iff]
    intro h k₁ k₂
    exact congrArg Complex.ofReal (hf.apply h k₁ k₂)
  have hextℂ := restrictextendKbi_extend_complex hKH hfℂ
  rw [TauCeti.isBiInvariant_iff]
  intro g k₁ k₂
  exact congrArg Complex.re (hextℂ.apply g k₁ k₂)

/-- **Lemma 13 (`extensionlemma`, `main.tex:635-640`)**: for an open subgroup `H : OpenSubgroup G`
containing `K`, if `φ ∈ F_GK (K.subgroupOf H) (U ∩ H) (V ∩ H)`, then `realTrivialExtension H φ ∈
F_GK K U V`. -/
theorem extensionlemma {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} (H : OpenSubgroup G) (hKH : K ≤ H.toSubgroup) {U V : Set G} {φ : H → ℝ}
    (hφ : φ ∈ F_GK (K.subgroupOf H.toSubgroup) (((↑) : H → G) ⁻¹' U) (((↑) : H → G) ⁻¹' V)) :
    realTrivialExtension H.toSubgroup φ ∈ F_GK K U V := by
  obtain ⟨hP1, hU_supp, hV_supp⟩ := mem_F_GK_iff.mp hφ
  obtain ⟨hP, h1⟩ := mem_P1_GK_iff.mp hP1
  obtain ⟨hφ_cont, hφ_pd, hφ_bi⟩ := mem_P_GK_iff.mp hP
  rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
  refine ⟨⟨⟨?_, ?_, restrictextendKbi_extend hKH hφ_bi⟩, ?_⟩, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ H.toSubgroup
    · let xH : H := ⟨x, hx⟩
      rw [ContinuousAt, realTrivialExtension_of_mem H.toSubgroup φ hx,
        ← H.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq xH, tendsto_map'_iff]
      exact (hφ_cont.tendsto xH).congr fun y ↦
        (realTrivialExtension_coe H.toSubgroup φ y).symm
    · have hopen_compl : IsOpen (H : Set G)ᶜ := H.isClosed.isOpen_compl
      have hev : realTrivialExtension H.toSubgroup φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen_compl.mem_nhds hx] with y hy
        exact realTrivialExtension_of_notMem H.toSubgroup φ hy
      exact (continuousAt_const : ContinuousAt (0 : G → ℝ) x).congr hev.symm
  · rw [isRealPositiveDefinite_iff]
    have hcoe := funext (coe_realTrivialExtension H.toSubgroup φ)
    rw [hcoe]
    exact (Subgroup.isPositiveType_trivialExtension_iff H.toSubgroup _).mpr
      (isRealPositiveDefinite_iff.mp hφ_pd)
  · rw [realTrivialExtension_one, h1]
  · let S : Set G := ((↑) : H → G) '' tsupport (posPartFun φ)
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff]
      have hcompl : Sᶜ = (H : Set G)ᶜ ∪ ((↑) : H → G) '' (tsupport (posPartFun φ))ᶜ := by
        ext g
        simp only [S, mem_compl_iff, mem_image, SetLike.mem_coe, mem_union]
        by_cases hg : g ∈ H
        · refine ⟨fun hnot ↦ Or.inr ⟨⟨g, hg⟩, fun hm ↦ hnot ⟨⟨g, hg⟩, hm, rfl⟩, rfl⟩, ?_⟩
          rintro (hg_not | ⟨y, hy_not, rfl⟩)
          · exact (hg_not hg).elim
          · rintro ⟨z, hz, hzy⟩
            exact hy_not (Subtype.ext hzy ▸ hz)
        · exact ⟨fun _ ↦ Or.inl hg, fun _ ⟨y, _, hy⟩ ↦ hg (hy ▸ y.2)⟩
      rw [hcompl]
      exact H.isClosed.isOpen_compl.union
        (H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (isClosed_tsupport _).isOpen_compl)
    have hS_sub : S ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      exact hU_supp hy
    have hsupp_sub : Function.support (posPartFun (realTrivialExtension H.toSubgroup φ)) ⊆ S := by
      intro g hg
      by_cases hgH : g ∈ H.toSubgroup
      · refine ⟨⟨g, hgH⟩, subset_tsupport _ ?_, rfl⟩
        simpa [posPartFun_apply, realTrivialExtension_of_mem H.toSubgroup φ hgH] using hg
      · exfalso
        apply hg
        simp [posPartFun_apply, realTrivialExtension_of_notMem H.toSubgroup φ hgH]
    exact (closure_minimal hsupp_sub hS_closed).trans hS_sub
  · let S : Set G := ((↑) : H → G) '' tsupport (negPartFun φ)
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff]
      have hcompl : Sᶜ = (H : Set G)ᶜ ∪ ((↑) : H → G) '' (tsupport (negPartFun φ))ᶜ := by
        ext g
        simp only [S, mem_compl_iff, mem_image, SetLike.mem_coe, mem_union]
        by_cases hg : g ∈ H
        · refine ⟨fun hnot ↦ Or.inr ⟨⟨g, hg⟩, fun hm ↦ hnot ⟨⟨g, hg⟩, hm, rfl⟩, rfl⟩, ?_⟩
          rintro (hg_not | ⟨y, hy_not, rfl⟩)
          · exact (hg_not hg).elim
          · rintro ⟨z, hz, hzy⟩
            exact hy_not (Subtype.ext hzy ▸ hz)
        · exact ⟨fun _ ↦ Or.inl hg, fun _ ⟨y, _, hy⟩ ↦ hg (hy ▸ y.2)⟩
      rw [hcompl]
      exact H.isClosed.isOpen_compl.union
        (H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (isClosed_tsupport _).isOpen_compl)
    have hS_sub : S ⊆ V := by
      rintro _ ⟨y, hy, rfl⟩
      exact hV_supp hy
    have hsupp_sub : Function.support (negPartFun (realTrivialExtension H.toSubgroup φ)) ⊆ S := by
      intro g hg
      by_cases hgH : g ∈ H.toSubgroup
      · refine ⟨⟨g, hgH⟩, subset_tsupport _ ?_, rfl⟩
        simpa [negPartFun_apply, realTrivialExtension_of_mem H.toSubgroup φ hgH] using hg
      · exfalso
        apply hg
        simp [negPartFun_apply, realTrivialExtension_of_notMem H.toSubgroup φ hgH]
    exact (closure_minimal hsupp_sub hS_closed).trans hS_sub

/-- **Lemma 14 (`restrictionlemma`, `main.tex:642-644`)**: if `φ ∈ F_GK K U V` and `H ≤ G`, then
`φ|_H ∈ F_GK (K.subgroupOf H) (U ∩ H) (V ∩ H)`. -/
theorem restrictionlemma {G : Type*} [Group G] [TopologicalSpace G] (K H : Subgroup G)
    {U V : Set G} {φ : G → ℝ} (hφ : φ ∈ F_GK K U V) :
    (fun h : H ↦ φ h) ∈ F_GK (K.subgroupOf H) (((↑) : H → G) ⁻¹' U) (((↑) : H → G) ⁻¹' V) := by
  obtain ⟨hP1, hU_supp, hV_supp⟩ := mem_F_GK_iff.mp hφ
  obtain ⟨hP, h1⟩ := mem_P1_GK_iff.mp hP1
  obtain ⟨hφ_cont, hφ_pd, hφ_bi⟩ := mem_P_GK_iff.mp hP
  rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
  refine ⟨⟨⟨hφ_cont.comp continuous_subtype_val,
    isRealPositiveDefinite_iff.mpr ((isRealPositiveDefinite_iff.mp hφ_pd).restrict_subgroup H),
    restrictextendKbi_restrict K H hφ_bi⟩, h1⟩, ?_, ?_⟩
  · have hpre : Function.support (posPartFun (fun h : H ↦ φ h)) ⊆
        ((↑) : H → G) ⁻¹' tsupport (posPartFun φ) := fun h hh ↦
      subset_tsupport _ (by simpa [posPartFun_apply] using hh)
    exact (closure_minimal hpre
      ((isClosed_tsupport _).preimage continuous_subtype_val)).trans
      (Set.preimage_mono hU_supp)
  · have hpre : Function.support (negPartFun (fun h : H ↦ φ h)) ⊆
        ((↑) : H → G) ⁻¹' tsupport (negPartFun φ) := fun h hh ↦
      subset_tsupport _ (by simpa [negPartFun_apply] using hh)
    exact (closure_minimal hpre
      ((isClosed_tsupport _).preimage continuous_subtype_val)).trans
      (Set.preimage_mono hV_supp)

/-- **Lemma 15 (`sigma_compact_lemma`, `main.tex:651-653`)**: a subset `U ⊆ G` of a locally compact
group `G` with outer-regular Haar measure `μ` is `σ`-finite (`SigmaFinite (μ.restrict U)`) if and
only if it is contained in an open `σ`-compact subgroup `H : OpenSubgroup G`. -/
theorem sigma_compact_lemma {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.OuterRegular] (U : Set G) :
    SigmaFinite (μ.restrict U) ↔ ∃ H : OpenSubgroup G, U ⊆ H ∧ IsSigmaCompact (H : Set G) :=
  MeasureTheory.isSigmaCompact_openSubgroup_subset_iff μ U

/-- **Lemma 16 (`Kreduction`, `main.tex:655-698`)**: for any `σ`-finite `K`-bi-invariant identity
neighborhood `U ⊆ G` and any `V ⊆ G`, there exists an open `σ`-compact subgroup `H : OpenSubgroup
G` containing `U` and `K` such that `C_GK μ K U V = C_GK μ_H K_H (U ∩ H) (V ∩ H)`. -/
theorem Kreduction {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.OuterRegular] (K : Subgroup G) [CompactSpace K]
    {U : Set G} (hU_sigma : SigmaFinite (μ.restrict U)) (hU_bi : IsBiInvariantSet K U)
    (hU_nhds : U ∈ 𝓝 (1 : G)) (V : Set G) :
    ∃ H : OpenSubgroup G, U ⊆ H ∧ K ≤ H.toSubgroup ∧ IsSigmaCompact (H : Set G) ∧
      C_GK μ K U V = C_GK (μ.comap ((↑) : H → G)) (K.subgroupOf H.toSubgroup)
        (((↑) : H → G) ⁻¹' U) (((↑) : H → G) ⁻¹' V) := by
  have hK_comp : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨H₁, hUH₁, hH₁_sigma⟩ := (MeasureTheory.isSigmaCompact_openSubgroup_subset_iff μ U).mp
    hU_sigma
  obtain ⟨H₂, hKH₂, hH₂_sigma⟩ := hK_comp.isSigmaCompact.exists_openSubgroup
  let H_seq : ℕ → OpenSubgroup G := fun n ↦ if n = 0 then H₁ else H₂
  have hseq_sigma : ∀ n : ℕ, IsSigmaCompact (H_seq n : Set G) := fun n ↦ by
    by_cases hn : n = 0 <;> simp [H_seq, hn, hH₁_sigma, hH₂_sigma]
  obtain ⟨H, hleH, hH_sigma⟩ := OpenSubgroup.exists_isSigmaCompact_le hseq_sigma
  have hUH : U ⊆ H := hUH₁.trans (by simpa [H_seq] using hleH 0)
  have hKH : K ≤ H.toSubgroup := by
    intro k hk
    exact hleH 1 (by simpa [H_seq] using hKH₂ hk)
  refine ⟨H, hUH, hKH, hH_sigma, ?_⟩
  let μH : Measure H := μ.comap ((↑) : H → G)
  let KH : Subgroup H := K.subgroupOf H.toSubgroup
  let UH : Set H := ((↑) : H → G) ⁻¹' U
  let VH : Set H := ((↑) : H → G) ⁻¹' V
  have : CompactSpace KH := (subgroupOfHomeoMulEquiv H.toSubgroup hKH).compactSpace
  have : LocallyCompactSpace H := H.isClosed.locallyCompactSpace
  have hUH_nhds : UH ∈ 𝓝 (1 : H) := continuous_subtype_val.continuousAt hU_nhds
  have hUH_bi : IsBiInvariantSet KH UH := hU_bi.preimage_subgroup H.toSubgroup
  obtain ⟨φ₀H, hφ₀H_mem, _, _, hφ₀H_pos⟩ :=
    exists_nonneg_hasCompactSupport_mem_F_GK μH KH hUH_nhds hUH_bi VH
  let SG : Set ℝ := (fun φ ↦ ∫ g, φ g ∂μ) '' F_GK K U V
  let SH : Set ℝ := (fun φ ↦ ∫ x : H, φ x ∂μH) '' F_GK KH UH VH
  have hSH_sub_SG : SH ⊆ SG := by
    rintro _ ⟨h, hh_mem, rfl⟩
    refine ⟨realTrivialExtension H.toSubgroup h, extensionlemma H hKH hh_mem, ?_⟩
    have hae0 : realTrivialExtension H.toSubgroup h =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
      filter_upwards [ae_restrict_mem H.isClosed.isOpen_compl.measurableSet] with g hg
      exact realTrivialExtension_of_notMem H.toSubgroup h hg
    simpa [μH] using H.integral_eq_comap hae0
  have hSG_le_SH : ∀ r ∈ SG, ∃ s ∈ SH, r ≤ s := by
    rintro _ ⟨f, hf_mem, rfl⟩
    by_cases hf_int : Integrable f μ
    · refine ⟨∫ x : H, f x ∂μH,
        ⟨fun x : H ↦ f x, restrictionlemma K H.toSubgroup hf_mem, rfl⟩, ?_⟩
      have hsplit := (integral_add_compl H.isOpen.measurableSet hf_int).symm
      have hcompl_nonpos : ∫ g in (H : Set G)ᶜ, f g ∂μ ≤ 0 := by
        refine setIntegral_nonpos H.isClosed.isOpen_compl.measurableSet fun g hg_not ↦ ?_
        have hgU : g ∉ U := fun hm ↦ hg_not (hUH hm)
        have hnot : g ∉ tsupport (posPartFun f) := fun hm ↦ hgU ((mem_F_GK_iff.mp hf_mem).2.1 hm)
        have h0 := image_eq_zero_of_notMem_tsupport hnot
        rwa [posPartFun_apply, max_eq_right_iff] at h0
      have hind_eq : ∫ g in (H : Set G), f g ∂μ = ∫ x : H, f x ∂μH := by
        rw [← integral_indicator H.isOpen.measurableSet]
        have hae0 : (H : Set G).indicator f =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
          filter_upwards [ae_restrict_mem H.isClosed.isOpen_compl.measurableSet] with g hg
          exact indicator_of_notMem hg f
        rw [H.integral_eq_comap hae0]
        exact integral_congr_ae (.of_forall fun x ↦ indicator_of_mem x.2 f)
      linarith
    · dsimp only
      rw [integral_undef hf_int]
      exact ⟨∫ x : H, φ₀H x ∂μH, ⟨φ₀H, hφ₀H_mem, rfl⟩, hφ₀H_pos.le⟩
  have hSH_ne : SH.Nonempty := ⟨∫ x : H, φ₀H x ∂μH, φ₀H, hφ₀H_mem, rfl⟩
  have hSG_ne : SG.Nonempty := hSH_ne.mono hSH_sub_SG
  rw [C_GK_def, C_GK_def]
  change sSup SG = sSup SH
  by_cases hbddG : BddAbove SG
  · have hbddH : BddAbove SH := hbddG.mono hSH_sub_SG
    refine le_antisymm ?_ (csSup_le_csSup hbddG hSH_ne hSH_sub_SG)
    refine csSup_le hSG_ne fun r hr ↦ ?_
    obtain ⟨s, hs, hrs⟩ := hSG_le_SH r hr
    exact hrs.trans (le_csSup hbddH hs)
  · have hbddH : ¬ BddAbove SH := fun ⟨M, hM⟩ ↦ hbddG ⟨M, fun r hr ↦ by
      obtain ⟨s, hs, hrs⟩ := hSG_le_SH r hr
      exact hrs.trans (hM hs)⟩
    rw [Real.sSup_of_not_bddAbove hbddG, Real.sSup_of_not_bddAbove hbddH]

/-- **Theorem 17 (`generalKtheorem`, `main.tex:699-710`)**: on any locally compact Hausdorff group
`G` with regular Haar measure `μ`, compact subgroup `K`, closed `K`-bi-invariant identity
neighborhood `U` of finite Haar measure, and closed subset `V ⊆ G`, there exists an extremal
function `φ ∈ F_GK K U V` attaining `C_GK μ K U V`. -/
theorem generalKtheorem {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    {U V : Set G} (hU_closed : IsClosed U) (hU_bi : IsBiInvariantSet K U)
    (hU_nhds : U ∈ 𝓝 (1 : G)) (hU_fin : μ U ≠ ⊤) (hV_closed : IsClosed V) :
    ∃ φ ∈ F_GK K U V, ∫ g, φ g ∂μ = C_GK μ K U V := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hU_fin.lt_top⟩
  obtain ⟨H, _, hKH, hH_sigma, hC_eq⟩ :=
    Kreduction μ K (inferInstance : SigmaFinite (μ.restrict U)) hU_bi hU_nhds V
  let μH : Measure H := μ.comap ((↑) : H → G)
  let KH : Subgroup H := K.subgroupOf H.toSubgroup
  let UH : Set H := ((↑) : H → G) ⁻¹' U
  let VH : Set H := ((↑) : H → G) ⁻¹' V
  have : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.mp hH_sigma
  have : LocallyCompactSpace H := H.isClosed.locallyCompactSpace
  have : CompactSpace KH := (subgroupOfHomeoMulEquiv H.toSubgroup hKH).compactSpace
  have hUH_fin : μH UH ≠ ⊤ := by
    have hemb := H.measurableEmbedding_coe
    rw [Measure.comap_apply _ hemb.injective (fun s hs ↦ hemb.measurableSet_image.mpr hs) _
      (hU_closed.preimage continuous_subtype_val).measurableSet]
    exact ((measure_mono (Set.image_preimage_subset _ U)).trans_lt hU_fin.lt_top).ne
  obtain ⟨fH, hfH_mem, hfH_int⟩ :=
    Ksigmacompactcase μH KH (hU_closed.preimage continuous_subtype_val)
      (hU_bi.preimage_subgroup H.toSubgroup) (continuous_subtype_val.continuousAt hU_nhds) hUH_fin
      (hV_closed.preimage continuous_subtype_val)
  let φ := realTrivialExtension H.toSubgroup fH
  refine ⟨φ, extensionlemma H hKH hfH_mem, ?_⟩
  have hae0 : φ =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
    filter_upwards [ae_restrict_mem H.isClosed.isOpen_compl.measurableSet] with g hg
    exact realTrivialExtension_of_notMem H.toSubgroup fH hg
  have hint_eq : ∫ g, φ g ∂μ = ∫ x : H, fH x ∂μH := by
    simpa [φ, μH] using H.integral_eq_comap hae0
  rw [hint_eq, hfH_int, hC_eq]

/-- **Theorem 18 (`generalKtheorem_quot`, `main.tex:712-713`)**: on any locally compact Hausdorff
group `G` with regular Haar measure `μ`, compact subgroup `K`, closed `K`-bi-invariant identity
neighborhood `U` of finite Haar measure, and closed subset `V ⊆ G`, there exists an extremal
kernel `Φ ∈ F_quot K U V` attaining `C_quot μ K U V`. -/
theorem generalKtheorem_quot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {U V : Set G} (hU_closed : IsClosed U) (hU_bi : IsBiInvariantSet K U)
    (hU_nhds : U ∈ 𝓝 (1 : G)) (hU_fin : μ U ≠ ⊤) (hV_closed : IsClosed V) :
    ∃ Φ ∈ F_quot K U V,
      ∫ y : G ⧸ K, Φ (QuotientGroup.mk 1) y ∂(quotMeasure μ K) = C_quot μ K U V := by
  obtain ⟨φ, hφ_mem, hφ_int⟩ :=
    generalKtheorem μ K hU_closed hU_bi hU_nhds hU_fin hV_closed
  obtain ⟨hP1, hU_supp, hV_supp⟩ := mem_F_GK_iff.mp hφ_mem
  obtain ⟨hP, h1⟩ := mem_P1_GK_iff.mp hP1
  let Φ := (correspondence_real K ⟨φ, hP⟩).1
  have hΦ_PG : Φ ∈ PG_quot G K := (correspondence_real K ⟨φ, hP⟩).2
  have hΦ_cont : Continuous (Function.uncurry Φ) := (mem_PG_quot_iff.mp hΦ_PG).1
  have hΦ_inv : IsGInvariantKernel K Φ := (mem_PG_quot_iff.mp hΦ_PG).2.2
  have hbi_eq : biInvariantOfKernel K Φ = φ := by
    ext g
    simp [Φ]
  have hΦ_mem : Φ ∈ F_quot K U V := by
    rw [mem_F_quot_iff, mem_P1G_quot_iff]
    refine ⟨⟨hΦ_PG, fun q ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact (support_diag_one_iff hΦ_inv).mpr (by rwa [hbi_eq]) g
    · rw [(kernelSupport_posNegPart_eq_tsupport K Φ).1, hbi_eq]
      exact hU_supp
    · rw [(kernelSupport_posNegPart_eq_tsupport K Φ).2, hbi_eq]
      exact hV_supp
  refine ⟨Φ, hΦ_mem, ?_⟩
  rw [← support_integral_eq_real μ K hΦ_cont, hbi_eq, hφ_int, turanconstants μ K U V]

end Papers.arxiv_2511_13908

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.IsometryTranslations
public import Papers.arxiv_2502_14813.StationaryIndepTrans

/-!
# Dense Conjugacy Classes in Pointwise Stabilizers $G_{\mathrm{cl}(B)}$

Completes Section 6 (`\label{sec:isomgroup}`, `hyperbolicUrysohn.tex:706-719`) of Katrin Tent,
*On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`), proving the second part of Proposition 6.7:
for every $\delta \ge 0$ and every nonempty finite subset $B \subseteq \mathbb{H}_\delta$, the
pointwise stabilizer
$$
  G_{\mathrm{cl}(B)} =
    \mathrm{fixingSubgroup}\bigl(\mathrm{Isom}(\mathbb{H}_\delta),\, \mathrm{cl}(B)\bigr)
$$
has a dense conjugacy class.

The proof combines the Tent--Ziegler / Kechris--Rosendal Baire-category criterion
(`Metric.exists_dense_conjugacyClass_iff`) on the Polish group $G_{\mathrm{cl}(B)}$ with the local
stationary independence relation `StationaryIndepH` on $\mathbb{H}_\delta$.
We also record the specialization to finite $\delta$-closed subsets, the combined statement of
Proposition 6.7, and the sharpness of `B.Nonempty` (when $B = \emptyset$, $\mathrm{cl}(\emptyset)
= \emptyset$ and $G_{\mathrm{cl}(\emptyset)} \cong G$ has no dense conjugacy class).

## Main declarations

- `exists_dense_conjugacyClass_fixingSubgroup_markedClosureH`
- `exists_dense_conjugacyClass_fixingSubgroup_of_isDeltaClosed`
- `not_dense_and_stabilizer_dense_conjugacyClass_universalHyperbolicSpace`
- `not_exists_dense_conjugacyClass_fixingSubgroup_markedClosureH_empty`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{prop:not dense}` (second sentence and proof via `\label{prop:SIR}`).

## Formalization Notes

None (in `\label{prop:not dense}`, `B.Nonempty` matches the domain of `\mathrm{cl}(B)` in
`\label{cor: marked closure}` and `\label{def:SIR}`).
-/

public section

open Filter Function Metric MulAction Set TopologicalSpace Topology

namespace Papers.arxiv_2502_14813

section StabilizerDenseConjugacy

private lemma stationaryIndepH_mono_right {δ : ℝ} {hδ : 0 ≤ δ}
    {A B C₀ C : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hInd : StationaryIndepH hδ A B C) (hSub : C₀ ⊆ C) :
    StationaryIndepH hδ A B C₀ := by
  have hEq : C₀ ∪ C = C := Set.union_eq_right.mpr hSub
  exact ((stationaryIndepH_union_right_iff hδ).mp (hEq.symm ▸ hInd)).1

private lemma stationaryIndepH_mono_left {δ : ℝ} {hδ : 0 ≤ δ}
    {A₀ A B C : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hInd : StationaryIndepH hδ A B C) (hSub : A₀ ⊆ A) :
    StationaryIndepH hδ A₀ B C :=
  (stationaryIndepH_comm hδ).mp
    (stationaryIndepH_mono_right ((stationaryIndepH_comm hδ).mp hInd) hSub)

private lemma stationaryIndepH_of_markedClosure_eq_left {δ : ℝ} {hδ : 0 ≤ δ}
    {A₁ A₂ B C : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hA₁ : A₁.Finite)
    (hEq : markedClosure (universalHyperbolicSpace.{0} δ hδ) (A₁ ∪ B) =
      markedClosure (universalHyperbolicSpace.{0} δ hδ) (A₂ ∪ B))
    (hInd : StationaryIndepH hδ A₂ B C) :
    StationaryIndepH hδ A₁ B C := by
  let H := universalHyperbolicSpace.{0} δ hδ
  rw [stationaryIndepH_iff_dist_eq hδ] at hInd ⊢
  rcases hInd with ⟨hA₂, hBfin, hBne, hCfin, hUn, hDist⟩
  have hABC₁ : markedClosure H (A₁ ∪ B ∪ C) ∈ H.distinguished :=
    markedClosureH_mem_distinguished hδ ((hA₁.union hBfin).union hCfin)
      (hBne.mono (Set.subset_union_right.trans Set.subset_union_left))
  have hABC₂ : markedClosure H (A₂ ∪ B ∪ C) ∈ H.distinguished :=
    markedClosureH_mem_distinguished hδ ((hA₂.union hBfin).union hCfin)
      (hBne.mono (Set.subset_union_right.trans Set.subset_union_left))
  have hEqC : markedClosureH hδ (A₁ ∪ B ∪ C) = markedClosureH hδ (A₂ ∪ B ∪ C) := by
    change markedClosure H ((A₁ ∪ B) ∪ C) = markedClosure H ((A₂ ∪ B) ∪ C)
    rw [← markedClosure_union_left hABC₁, hEq, markedClosure_union_left hABC₂]
  have hEqL : markedClosureH hδ (A₁ ∪ B) = markedClosureH hδ (A₂ ∪ B) := hEq
  refine ⟨hA₁, hBfin, hBne, hCfin, ?_, fun hB_dc x hx y hy ↦ ?_⟩
  · rw [hEqC, hEqL]; exact hUn
  · rw [hEqL] at hx; exact hDist hB_dc x hx y hy

private lemma fixing_apply_eq {δ : ℝ} {hδ : 0 ≤ δ}
    {S : Set (universalHyperbolicSpace.{0} δ hδ)}
    (g : fixingSubgroup (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) S)
    {x : universalHyperbolicSpace.{0} δ hδ} (hx : x ∈ S) :
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) x = x :=
  (mem_fixingSubgroup_iff _).mp g.2 x hx

private lemma image_eq_self_of_fixing {δ : ℝ} {hδ : 0 ≤ δ}
    {S : Set (universalHyperbolicSpace.{0} δ hδ)}
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
    (hfix : ∀ x ∈ S, g x = x) :
    g '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [hfix x hx]
  · intro hy; exact ⟨y, hy, hfix y hy⟩

private noncomputable def restrictIsoOfFixesBase {δ : ℝ} (hδ : 0 ≤ δ)
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
    {X B₀ : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hXB₀ : markedClosure (universalHyperbolicSpace.{0} δ hδ) (X ∪ B₀) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished)
    (hgXB₀ : markedClosure (universalHyperbolicSpace.{0} δ hδ) (g '' X ∪ B₀) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished)
    (hfix : ∀ b ∈ B₀, g b = b) :
    MarkedMetricIso
      ((universalHyperbolicSpace.{0} δ hδ).restrict
        (markedClosure (universalHyperbolicSpace.{0} δ hδ) (X ∪ B₀)) hXB₀)
      ((universalHyperbolicSpace.{0} δ hδ).restrict
        (markedClosure (universalHyperbolicSpace.{0} δ hδ) (g '' X ∪ B₀)) hgXB₀) :=
  let H := universalHyperbolicSpace.{0} δ hδ
  let σ := markedMetricIsoOfIsometryEquivH hδ g
  have hImgEq : σ '' markedClosure H (X ∪ B₀) = markedClosure H (g '' X ∪ B₀) := by
    rw [← markedClosure_image_aut σ (X ∪ B₀)]
    change markedClosure H (g '' (X ∪ B₀)) = markedClosure H (g '' X ∪ B₀)
    rw [Set.image_union, image_eq_self_of_fixing g hfix]
  (restrictAutIso H σ hXB₀).trans
    (restrictCongrEq H ((σ.image_mem_distinguished_iff _).mpr hXB₀) hgXB₀ hImgEq)

private lemma restrictIsoOfFixesBase_apply {δ : ℝ} (hδ : 0 ≤ δ)
    (g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
    {X B₀ : Set (universalHyperbolicSpace.{0} δ hδ)}
    (hXB₀ : markedClosure (universalHyperbolicSpace.{0} δ hδ) (X ∪ B₀) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished)
    (hgXB₀ : markedClosure (universalHyperbolicSpace.{0} δ hδ) (g '' X ∪ B₀) ∈
      (universalHyperbolicSpace.{0} δ hδ).distinguished)
    (hfix : ∀ b ∈ B₀, g b = b)
    (z : (universalHyperbolicSpace.{0} δ hδ).restrict
      (markedClosure (universalHyperbolicSpace.{0} δ hδ) (X ∪ B₀)) hXB₀) :
    (restrictIsoOfFixesBase hδ g hXB₀ hgXB₀ hfix z).1 = g z.1 := rfl

/-- **Proposition 6.7, second part.** For every $\delta \ge 0$ and every
nonempty finite subset $B \subseteq \mathbb{H}_\delta$, the pointwise stabilizer
$G_{\mathrm{cl}(B)} = \mathrm{fixingSubgroup}(\mathrm{Aut}(\mathbb{H}_\delta), \mathrm{cl}(B))$ has
a dense conjugacy class. -/
theorem exists_dense_conjugacyClass_fixingSubgroup_markedClosureH {δ : ℝ} (hδ : 0 ≤ δ)
    {B : Set (universalHyperbolicSpace.{0} δ hδ)} (hBfin : B.Finite) (hBne : B.Nonempty) :
    ∃ g : fixingSubgroup
        (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
        (markedClosureH hδ B),
      Dense {x | ∃ h, x = h * g * h⁻¹} := by
  let H := universalHyperbolicSpace.{0} δ hδ
  let G := H ≃ᵢ H
  let B₀ : Set H := markedClosureH hδ B
  let GB := fixingSubgroup G B₀
  have _ : SecondCountableTopology GB :=
    secondCountableTopology_fixingSubgroup_universalHyperbolicSpace δ hδ B₀
  have _ : BaireSpace GB :=
    baireSpace_fixingSubgroup_universalHyperbolicSpace δ hδ B₀
  have hB₀_dist : B₀ ∈ H.distinguished := markedClosureH_mem_distinguished hδ hBfin hBne
  have hB₀_fin : B₀.Finite := finite_markedClosureH hδ hBfin hBne
  have hB₀_ne : B₀.Nonempty := nonempty_markedClosure hBne
  have hB₀_cl : markedClosure H B₀ = B₀ := markedClosure_of_mem_distinguished hB₀_dist
  have hopen := isOpen_stabilizer_universalHyperbolicSpace δ hδ
  have hL := isMarkedFraisseLimit_universalHyperbolicSpace.{0} δ hδ
  rw [Metric.exists_dense_conjugacyClass_iff]
  intro U V hU_open ⟨u₀, hu₀⟩ hV_open ⟨v₀, hv₀⟩
  obtain ⟨FU, hFU⟩ := (Metric.mem_nhds_fixingSubgroup_isometryEquiv_iff_finset_eq hopen B₀).mp
    (hU_open.mem_nhds hu₀)
  obtain ⟨FV, hFV⟩ := (Metric.mem_nhds_fixingSubgroup_isometryEquiv_iff_finset_eq hopen B₀).mp
    (hV_open.mem_nhds hv₀)
  let A₁ : Set H := (FU : Set H)
  let A₂ : Set H := (u₀ : G) '' A₁
  let C₁ : Set H := (FV : Set H)
  let C₂ : Set H := (v₀ : G) '' C₁
  let A : Set H := A₁ ∪ A₂
  let C : Set H := C₁ ∪ C₂
  have hA₁_fin : A₁.Finite := FU.finite_toSet
  have hA₂_fin : A₂.Finite := hA₁_fin.image _
  have hC₁_fin : C₁.Finite := FV.finite_toSet
  have hC₂_fin : C₂.Finite := hC₁_fin.image _
  have hA_fin : A.Finite := hA₁_fin.union hA₂_fin
  have hC_fin : C.Finite := hC₁_fin.union hC₂_fin
  obtain ⟨A', hAB₀, hA'B₀, φ, -, hFixφ, hIndA'⟩ :=
    exists_stationaryIndepH hδ hA_fin hB₀_fin hB₀_ne hC_fin
  obtain ⟨κ, hκ⟩ := hL.homogeneous _ _ hAB₀ hA'B₀ φ
  let k_iso : G := κ.toIsometryEquiv
  have hk_fix : ∀ b ∈ B₀, k_iso b = b := fun b hb ↦ by
    have hb_cl : b ∈ markedClosure H B₀ := subset_markedClosure B₀ hb
    have hb_AB : b ∈ markedClosure H (A ∪ B₀) :=
      markedClosure_mono Set.subset_union_right hb_cl
    exact (hκ ⟨b, hb_AB⟩).trans (hFixφ ⟨b, hb_cl⟩)
  let k : GB := ⟨k_iso, (mem_fixingSubgroup_iff G).mpr hk_fix⟩
  have hkA_cl_eq : markedClosure H (k_iso '' A ∪ B₀) = markedClosure H (A' ∪ B₀) := by
    have h1 : k_iso '' A ∪ B₀ = κ '' (A ∪ B₀) := by
      change k_iso '' A ∪ B₀ = k_iso '' (A ∪ B₀)
      rw [Set.image_union k_iso A B₀, image_eq_self_of_fixing k_iso hk_fix]
    rw [h1, markedClosure_image_aut κ (A ∪ B₀)]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change κ x ∈ markedClosure H (A' ∪ B₀)
      rw [hκ ⟨x, hx⟩]
      exact (φ ⟨x, hx⟩).2
    · intro hz
      obtain ⟨x, hx⟩ := φ.surjective ⟨z, hz⟩
      exact ⟨x.1, x.2, (hκ x).trans (congrArg Subtype.val hx)⟩
  have hInd_kA : StationaryIndepH hδ (k_iso '' A) B₀ C :=
    stationaryIndepH_of_markedClosure_eq_left (hA_fin.image _) hkA_cl_eq hIndA'
  have hkA₁_sub : k_iso '' A₁ ⊆ k_iso '' A := Set.image_mono Set.subset_union_left
  have hkA₂_sub : k_iso '' A₂ ⊆ k_iso '' A := Set.image_mono Set.subset_union_right
  have hInd₁₁ : StationaryIndepH hδ (k_iso '' A₁) B₀ C₁ :=
    stationaryIndepH_mono_right (stationaryIndepH_mono_left hInd_kA hkA₁_sub)
      Set.subset_union_left
  have hInd₂₁ : StationaryIndepH hδ (k_iso '' A₂) B₀ C₁ :=
    stationaryIndepH_mono_right (stationaryIndepH_mono_left hInd_kA hkA₂_sub)
      Set.subset_union_left
  have hInd₂₁_symm : StationaryIndepH hδ C₁ B₀ (k_iso '' A₂) :=
    (stationaryIndepH_comm hδ).mp hInd₂₁
  have hInd₂₂_symm : StationaryIndepH hδ C₂ B₀ (k_iso '' A₂) :=
    (stationaryIndepH_comm hδ).mp
      (stationaryIndepH_mono_right (stationaryIndepH_mono_left hInd_kA hkA₂_sub)
        Set.subset_union_right)
  let α_gb : GB := k * u₀ * k⁻¹
  let α_iso : G := (α_gb : G)
  have hα_fix : ∀ b ∈ B₀, α_iso b = b := fun b hb ↦ fixing_apply_eq α_gb hb
  have hα_apply_k : ∀ x : H, α_iso (k_iso x) = k_iso ((u₀ : G) x) := fun x ↦ by
    change (k_iso * (u₀ : G) * k_iso⁻¹) (k_iso x) = k_iso ((u₀ : G) x)
    change k_iso ((u₀ : G) (k_iso⁻¹ (k_iso x))) = k_iso ((u₀ : G) x)
    rw [k_iso.inv_apply_self]
  have hα_img : α_iso '' (k_iso '' A₁) = k_iso '' A₂ := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hα_apply_k x]
      exact ⟨(u₀ : G) x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨k_iso x, ⟨x, hx, rfl⟩, hα_apply_k x⟩
  have hkA₁B₀ : markedClosure H (k_iso '' A₁ ∪ B₀) ∈ H.distinguished :=
    markedClosureH_mem_distinguished hδ ((hA₁_fin.image _).union hB₀_fin)
      (hB₀_ne.mono Set.subset_union_right)
  have hkA₂B₀ : markedClosure H (k_iso '' A₂ ∪ B₀) ∈ H.distinguished :=
    markedClosureH_mem_distinguished hδ ((hA₂_fin.image _).union hB₀_fin)
      (hB₀_ne.mono Set.subset_union_right)
  have hαkA₁B₀ : markedClosure H (α_iso '' (k_iso '' A₁) ∪ B₀) ∈ H.distinguished := by
    rwa [hα_img]
  let φ₁ : MarkedMetricIso
      (H.restrict (markedClosure H (k_iso '' A₁ ∪ B₀)) hkA₁B₀)
      (H.restrict (markedClosure H (k_iso '' A₂ ∪ B₀)) hkA₂B₀) :=
    (restrictIsoOfFixesBase hδ α_iso hkA₁B₀ hαkA₁B₀ hα_fix).trans
      (restrictCongrEq H hαkA₁B₀ hkA₂B₀ (by rw [hα_img]))
  have hφ₁_apply : ∀ z : H.restrict (markedClosure H (k_iso '' A₁ ∪ B₀)) hkA₁B₀,
      (φ₁ z).1 = α_iso z.1 := fun _ ↦ rfl
  have hφ₁_fix : ∀ b : markedClosure H B₀,
      (φ₁ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1 := fun b ↦
    hα_fix b.1 (markedClosure_subset hB₀_dist Subset.rfl b.2)
  obtain ⟨hABC₁, hDBC₁, ψ₁, hψ₁_left, hψ₁_right⟩ :=
    StationaryIndepH.iso_union φ₁ hφ₁_fix hInd₁₁ hInd₂₁
  obtain ⟨w₁, hw₁⟩ := hL.homogeneous _ _ hABC₁ hDBC₁ ψ₁
  have hv₀_fix : ∀ b ∈ B₀, (v₀ : G) b = b := fun b hb ↦ fixing_apply_eq v₀ hb
  have hC₁B₀ : markedClosure H (C₁ ∪ B₀) ∈ H.distinguished :=
    markedClosureH_mem_distinguished hδ (hC₁_fin.union hB₀_fin)
      (hB₀_ne.mono Set.subset_union_right)
  have hC₂B₀ : markedClosure H (C₂ ∪ B₀) ∈ H.distinguished :=
    markedClosureH_mem_distinguished hδ (hC₂_fin.union hB₀_fin)
      (hB₀_ne.mono Set.subset_union_right)
  let φ₂ : MarkedMetricIso
      (H.restrict (markedClosure H (C₁ ∪ B₀)) hC₁B₀)
      (H.restrict (markedClosure H (C₂ ∪ B₀)) hC₂B₀) :=
    restrictIsoOfFixesBase hδ (v₀ : G) hC₁B₀ hC₂B₀ hv₀_fix
  have hφ₂_apply : ∀ z : H.restrict (markedClosure H (C₁ ∪ B₀)) hC₁B₀,
      (φ₂ z).1 = (v₀ : G) z.1 := fun _ ↦ rfl
  have hφ₂_fix : ∀ b : markedClosure H B₀,
      (φ₂ ⟨b.1, markedClosure_mono Set.subset_union_right b.2⟩).1 = b.1 := fun b ↦
    hv₀_fix b.1 (markedClosure_subset hB₀_dist Subset.rfl b.2)
  obtain ⟨hCBA₁, hCBA₂, ψ₂, hψ₂_left, hψ₂_right⟩ :=
    StationaryIndepH.iso_union φ₂ hφ₂_fix hInd₂₁_symm hInd₂₂_symm
  obtain ⟨w₂, hw₂⟩ := hL.homogeneous _ _ hCBA₁ hCBA₂ ψ₂
  let w_iso : G := w₂.toIsometryEquiv * w₁.toIsometryEquiv
  have hw₁_on_BC₁ : ∀ z ∈ B₀ ∪ C₁, w₁ z = z := fun z hz ↦ by
    have hz_cl : z ∈ markedClosure H (B₀ ∪ C₁) := subset_markedClosure (B₀ ∪ C₁) hz
    have hz_all : z ∈ markedClosure H (k_iso '' A₁ ∪ B₀ ∪ C₁) :=
      markedClosure_mono (Set.union_assoc (k_iso '' A₁) B₀ C₁ ▸ Set.subset_union_right) hz_cl
    exact (hw₁ ⟨z, hz_all⟩).trans (hψ₁_right ⟨z, hz_cl⟩)
  have hw₂_on_BkA₂ : ∀ z ∈ B₀ ∪ k_iso '' A₂, w₂ z = z := fun z hz ↦ by
    have hz_cl : z ∈ markedClosure H (B₀ ∪ k_iso '' A₂) :=
      subset_markedClosure (B₀ ∪ k_iso '' A₂) hz
    have hz_all : z ∈ markedClosure H (C₁ ∪ B₀ ∪ k_iso '' A₂) :=
      markedClosure_mono (Set.union_assoc C₁ B₀ (k_iso '' A₂) ▸ Set.subset_union_right) hz_cl
    exact (hw₂ ⟨z, hz_all⟩).trans (hψ₂_right ⟨z, hz_cl⟩)
  have hw_fix : ∀ b ∈ B₀, w_iso b = b := fun b hb ↦ by
    change w₂ (w₁ b) = b
    rw [hw₁_on_BC₁ b (Or.inl hb), hw₂_on_BkA₂ b (Or.inl hb)]
  let w : GB := ⟨w_iso, (mem_fixingSubgroup_iff G).mpr hw_fix⟩
  have hwV : w ∈ V := hFV fun y hy ↦ by
    have hyC₁ : y ∈ C₁ := hy
    have hy_cl : y ∈ markedClosure H (C₁ ∪ B₀) := subset_markedClosure (C₁ ∪ B₀) (Or.inl hyC₁)
    have hy_all : y ∈ markedClosure H (C₁ ∪ B₀ ∪ k_iso '' A₂) :=
      markedClosure_mono Set.subset_union_left hy_cl
    change w₂ (w₁ y) = (v₀ : G) y
    rw [hw₁_on_BC₁ y (Or.inr hyC₁)]
    exact (hw₂ ⟨y, hy_all⟩).trans ((hψ₂_left ⟨y, hy_cl⟩).trans (hφ₂_apply ⟨y, hy_cl⟩))
  let u' : GB := k⁻¹ * w * k
  have hu'U : u' ∈ U := hFU fun x hx ↦ by
    have hxA₁ : x ∈ A₁ := hx
    have hkx_mem : k_iso x ∈ k_iso '' A₁ := ⟨x, hxA₁, rfl⟩
    have hkx_cl : k_iso x ∈ markedClosure H (k_iso '' A₁ ∪ B₀) :=
      subset_markedClosure (k_iso '' A₁ ∪ B₀) (Or.inl hkx_mem)
    have hkx_all : k_iso x ∈ markedClosure H (k_iso '' A₁ ∪ B₀ ∪ C₁) :=
      markedClosure_mono Set.subset_union_left hkx_cl
    have hw₁_kx : w₁ (k_iso x) = k_iso ((u₀ : G) x) :=
      (hw₁ ⟨k_iso x, hkx_all⟩).trans
        ((hψ₁_left ⟨k_iso x, hkx_cl⟩).trans
          ((hφ₁_apply ⟨k_iso x, hkx_cl⟩).trans (hα_apply_k x)))
    have hku₀_mem : k_iso ((u₀ : G) x) ∈ k_iso '' A₂ := ⟨(u₀ : G) x, ⟨x, hxA₁, rfl⟩, rfl⟩
    have hw_kx : w_iso (k_iso x) = k_iso ((u₀ : G) x) := by
      change w₂ (w₁ (k_iso x)) = k_iso ((u₀ : G) x)
      rw [hw₁_kx, hw₂_on_BkA₂ _ (Or.inr hku₀_mem)]
    change k_iso⁻¹ (w_iso (k_iso x)) = (u₀ : G) x
    rw [hw_kx, k_iso.inv_apply_self]
  exact ⟨k, w, ⟨u', hu'U, by dsimp only [u']; group⟩, hwV⟩

/-- Specialization of Proposition 6.7 to any finite $\delta$-closed
subset $B \subseteq \mathbb{H}_\delta$: the pointwise stabilizer $G_B$ has a dense conjugacy class.
-/
theorem exists_dense_conjugacyClass_fixingSubgroup_of_isDeltaClosed {δ : ℝ} (hδ : 0 ≤ δ)
    {B : Set (universalHyperbolicSpace.{0} δ hδ)} (hBfin : B.Finite) (hBdc : IsDeltaClosed δ B) :
    ∃ g : fixingSubgroup (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ) B,
      Dense {x | ∃ h, x = h * g * h⁻¹} := by
  have hB_dist : B ∈ (universalHyperbolicSpace.{0} δ hδ).distinguished :=
    (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mpr ⟨hBfin, hBdc⟩
  have hEq : markedClosureH hδ B = B := markedClosure_of_mem_distinguished hB_dist
  rw [← hEq]
  exact exists_dense_conjugacyClass_fixingSubgroup_markedClosureH hδ hBfin hBdc.nonempty

/-- **Proposition 6.7, combined statement.** The full isometry group
$G = \mathrm{Aut}(\mathbb{H}_\delta)$ has no dense conjugacy class, whereas for every nonempty
finite subset $B \subseteq \mathbb{H}_\delta$, the pointwise stabilizer $G_{\mathrm{cl}(B)}$ has a
dense conjugacy class. -/
theorem not_dense_and_stabilizer_dense_conjugacyClass_universalHyperbolicSpace
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (¬ ∃ g : universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ,
      Dense {x | ∃ h, x = h * g * h⁻¹}) ∧
    (∀ B : Set (universalHyperbolicSpace.{0} δ hδ), B.Finite → B.Nonempty →
      ∃ g : fixingSubgroup
          (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
          (markedClosureH hδ B),
        Dense {x | ∃ h, x = h * g * h⁻¹}) :=
  ⟨not_exists_dense_conjugacyClass_universalHyperbolicSpace δ hδ,
    fun _ hBfin hBne ↦ exists_dense_conjugacyClass_fixingSubgroup_markedClosureH hδ hBfin hBne⟩

/-- Sharpness of `B.Nonempty` in Proposition 6.7: for $B = \emptyset$, $\mathrm{cl}(\emptyset) =
\emptyset$ in $\mathbb{H}_\delta$, so $G_{\mathrm{cl}(\emptyset)} = \top \cong G$ has no dense
conjugacy class. -/
theorem not_exists_dense_conjugacyClass_fixingSubgroup_markedClosureH_empty
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ¬ ∃ g : fixingSubgroup
        (universalHyperbolicSpace.{0} δ hδ ≃ᵢ universalHyperbolicSpace.{0} δ hδ)
        (markedClosureH hδ ∅),
      Dense {x | ∃ h, x = h * g * h⁻¹} := by
  let H := universalHyperbolicSpace.{0} δ hδ
  let G := H ≃ᵢ H
  obtain ⟨a, b, _, hab_ne, -, -, -⟩ := exists_nontrivial_stationaryIndepH hδ
  have ha_dist : ({a} : Set H) ∈ H.distinguished :=
    (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mpr
      ⟨Set.finite_singleton a, isDeltaClosed_singleton hδ a⟩
  have hb_dist : ({b} : Set H) ∈ H.distinguished :=
    (mem_distinguished_universalHyperbolicSpace_iff.{0} hδ).mpr
      ⟨Set.finite_singleton b, isDeltaClosed_singleton hδ b⟩
  have hcl_empty : markedClosureH hδ ∅ = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxa : x = a := Set.mem_singleton_iff.mp
      (mem_markedClosure_iff.mp hx {a} ha_dist (Set.empty_subset _))
    have hxb : x = b := Set.mem_singleton_iff.mp
      (mem_markedClosure_iff.mp hx {b} hb_dist (Set.empty_subset _))
    exact hab_ne (hxa.symm.trans hxb)
  rintro ⟨g, hg⟩
  refine not_exists_dense_conjugacyClass_universalHyperbolicSpace δ hδ ⟨(g : G), ?_⟩
  rw [dense_iff_inter_open]
  intro O hO ⟨x, hxO⟩
  have hx_mem : x ∈ fixingSubgroup G (markedClosureH hδ ∅) := by
    rw [hcl_empty, mem_fixingSubgroup_iff]
    rintro _ ⟨⟩
  have hPre_open : IsOpen ((Subtype.val : fixingSubgroup G (markedClosureH hδ ∅) → G) ⁻¹' O) :=
    hO.preimage continuous_subtype_val
  obtain ⟨y, hyO, h, rfl⟩ := hg.inter_open_nonempty _ hPre_open ⟨⟨x, hx_mem⟩, hxO⟩
  exact ⟨((h * g * h⁻¹ : fixingSubgroup G (markedClosureH hδ ∅)) : G), hyO, (h : G), rfl⟩

end StabilizerDenseConjugacy

end Papers.arxiv_2502_14813

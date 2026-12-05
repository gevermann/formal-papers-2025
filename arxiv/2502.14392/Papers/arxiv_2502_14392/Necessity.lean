module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Esson, Eleftherios Kastis, Bernd
   Schulze, "Orientation-Reversing Crystallographic Rigidity", arXiv:2502.14392,
   https://arxiv.org/abs/2502.14392, DOI: https://doi.org/10.1007/s00454-026-00873-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14392.Defs

/-!
# Necessity of Wallpaper-Tightness for Minimal Orbit Rigidity

This module proves subgroup-containment switching for gain multigraphs and establishes that every
minimally rigid gain multigraph over an orientation-reversing planar wallpaper subgroup `H ≤ pm`
(containing two linearly independent translations and a reflection or glide reflection, covering
$pm$, $cm$, and $pg$) is `H`-wallpaper-tight: its underlying multigraph is `(2, 1)`-tight, every
purely periodic subgraph is `(2, 2)`-sparse, and every balanced subgraph is `(2, 3)`-sparse.

## Main declarations

* `exists_isSwitchingEquiv_gain_mem_subgroup`,
  `exists_reflTransGen_switchVertex_gain_mem_subgroup`: subgroup-containment switching lemma in
  potential-switching and finite single-vertex-switching forms.
* `isWallpaperTight_of_isOrbitMinimallyRigid`: unified necessity of `IsWallpaperTight H M` for
  minimally rigid `H`-gain multigraphs under the planar wallpaper hypotheses.
* `isPmTight_of_isOrbitMinimallyRigid`, `isCmTight_of_isOrbitMinimallyRigid`,
  `isPgTight_of_isOrbitMinimallyRigid`: specializations to the wallpaper groups $pm$, $cm$, and
  $pg$.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Lemma `\ref{lemma:swicth}` (subgroup-containment
  switching), Section `\ref{SectionReflection}` Lemma `\ref{NecessityReflective}` (necessity of
  $\mathbb{Z}^2 \rtimes \mathcal{C}_s$-tightness), and Section 5 (`main.tex:1066–1071`, necessity
  for $pg$ and $cm$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open EuclideanGeometry Set
open scoped EuclideanGeometry Graph InnerProductSpace

/-! ### Subgroup-containment switching -/

section SubgroupSwitching

/-- If at every vertex `v` of a `Γ`-gain multigraph `M`, the gain space `M.gainSpace v` is
contained in a subgroup `Γ' ≤ Γ`, then `M` is switching equivalent to a gain multigraph all of
whose edge gains belong to `Γ'`. -/
theorem exists_isSwitchingEquiv_gain_mem_subgroup {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (Γ' : Subgroup Γ)
    (hΓ' : ∀ v : V(M.graph), M.gainSpace v ≤ Γ') :
    ∃ M' : Graph.GainGraph α β Γ, M.IsSwitchingEquiv M' ∧ ∀ e : E(M'.graph), M'.gain e ∈ Γ' :=
  M.exists_isSwitchingEquiv_mem_subgroup Γ' hΓ'

/-- On a gain multigraph with finite vertex set, if every gain space lies in `Γ' ≤ Γ`, then a
finite sequence of single-vertex switchings transforms `M` into a gain multigraph whose edge gains
all belong to `Γ'`. -/
theorem exists_reflTransGen_switchVertex_gain_mem_subgroup {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (hVfin : V(M.graph).Finite) (Γ' : Subgroup Γ)
    (hΓ' : ∀ v : V(M.graph), M.gainSpace v ≤ Γ') :
    ∃ M' : Graph.GainGraph α β Γ,
      Relation.ReflTransGen Graph.GainGraph.SwitchVertexStep M M' ∧
        ∀ e : E(M'.graph), M'.gain e ∈ Γ' := by
  obtain ⟨M', hsw, hmem⟩ := exists_isSwitchingEquiv_gain_mem_subgroup M Γ' hΓ'
  exact ⟨M', (Graph.GainGraph.isSwitchingEquiv_iff_reflTransGen_switchVertex hVfin).mp hsw, hmem⟩

end SubgroupSwitching

/-! ### Rank-nullity and subgraph independence helpers -/

section NecessityHelpers

private lemma finite_edgeSet_of_isOrbitIndep {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ}
    {ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hVfin : V(M.graph).Finite) (hind : IsOrbitIndep M ι) :
    E(M.graph).Finite := by
  obtain ⟨p, hli⟩ := hind
  by_contra hinf
  have _ : Infinite E(M.graph) := Set.infinite_coe_iff.mpr hinf
  have _ : Fintype V(M.graph) := hVfin.fintype
  let n := Module.finrank ℝ ((V(M.graph) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ)
  have hli_fin : LinearIndependent ℝ
      (affineOrbitRigidityRow M ι p ∘ Infinite.natEmbedding E(M.graph) ∘
        (Fin.val : Fin (n + 1) → ℕ)) :=
    hli.comp _ ((Infinite.natEmbedding E(M.graph)).injective.comp Fin.val_injective)
  have hle := hli_fin.fintype_card_le_finrank
  rw [Fintype.card_fin (n + 1)] at hle
  omega

private lemma finrank_configSpace_eq_two_mul_ncard {α : Type*} (S : Set α) (hS : S.Finite) :
    Module.finrank ℝ (S → EuclideanSpace ℝ (Fin 2)) = 2 * S.ncard := by
  have _ : Fintype S := hS.fintype
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_euclideanSpace_fin, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, mul_comm]

private lemma orbitRank_add_finrank_ker_eq_two_mul_ncard {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hVfin : V(M.graph).Finite) (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) :
    orbitRank M ι p + Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap M ι p)) =
      2 * V(M.graph).ncard := by
  have _ : Fintype V(M.graph) := hVfin.fintype
  have hrn := (affineOrbitRigidityMap M ι p).finrank_range_add_finrank_ker
  rwa [← orbitRank_def, finrank_configSpace_eq_two_mul_ncard V(M.graph) hVfin] at hrn

private lemma orbitRank_eq_ncard_of_linearIndependent {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ}
    {ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    {p : V(M.graph) → EuclideanSpace ℝ (Fin 2)} (hEfin : E(M.graph).Finite)
    (hli : LinearIndependent ℝ (affineOrbitRigidityRow M ι p)) :
    orbitRank M ι p = E(M.graph).ncard := by
  have _ : Fintype E(M.graph) := hEfin.fintype
  have hsurj := (linearIndependent_affineOrbitRigidityRow_iff_surjective M ι p hEfin).mp hli
  rw [orbitRank_def, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

private lemma linearIndependent_restrictSubgraph {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ}
    {ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    {p : V(M.graph) → EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ (affineOrbitRigidityRow M ι p))
    {G' : Graph α β} (hG' : G' ≤ M.graph) :
    LinearIndependent ℝ (affineOrbitRigidityRow (M.restrictSubgraph hG') ι
      (fun v ↦ p ⟨v.1, hG'.vertexSet_mono v.2⟩)) := by
  let M' := M.restrictSubgraph hG'
  let p' : V(M'.graph) → EuclideanSpace ℝ (Fin 2) := fun v ↦ p ⟨v.1, hG'.vertexSet_mono v.2⟩
  let resV : (V(M.graph) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      (V(M'.graph) → EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun u v ↦ u ⟨v.1, hG'.vertexSet_mono v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let inclE : E(M'.graph) → E(M.graph) := fun e ↦ ⟨e.1, hG'.edgeSet_mono e.2⟩
  have hinclE : Function.Injective inclE := by
    intro e₁ e₂ h
    exact Subtype.ext (congrArg (Subtype.val : E(M.graph) → β) h)
  have hli_sub : LinearIndependent ℝ (affineOrbitRigidityRow M ι p ∘ inclE) :=
    hli.comp inclE hinclE
  have hrow_eq : ∀ (e : E(M'.graph)) (u : V(M.graph) → EuclideanSpace ℝ (Fin 2)),
      affineOrbitRigidityRow M' ι p' e (resV u) =
        affineOrbitRigidityRow M ι p (inclE e) u := fun e u ↦ by
    have ht : (⟨(M'.orient.tail e).1, hG'.vertexSet_mono (M'.orient.tail e).2⟩ : V(M.graph)) =
        M.orient.tail (inclE e) := Subtype.ext (M.coe_restrictSubgraph_tail hG' e)
    have hh : (⟨(M'.orient.head e).1, hG'.vertexSet_mono (M'.orient.head e).2⟩ : V(M.graph)) =
        M.orient.head (inclE e) := Subtype.ext (M.coe_restrictSubgraph_head hG' e)
    have hg : M'.gain e = M.gain (inclE e) := M.restrictSubgraph_gain hG' e
    simp only [affineOrbitRigidityRow_apply, affineOrbitRigidityMap_apply, p', resV,
      LinearMap.coe_mk, AddHom.coe_mk, ht, hh, hg]
  rw [linearIndependent_iff] at hli_sub ⊢
  intro c hc
  refine hli_sub c (LinearMap.ext fun u ↦ ?_)
  rw [Finsupp.linearCombination_apply] at hc ⊢
  have h0 := congrArg (fun f : (V(M'.graph) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ ↦ f (resV u)) hc
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    Function.comp_apply] at h0 ⊢
  simpa only [M', p', hrow_eq] using h0

private lemma two_le_finrank_ker_of_all_linearPart_eq_one {α β Γ : Type*} [Group Γ]
    (N : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hVfin : V(N.graph).Finite) (hVne : V(N.graph).Nonempty)
    (p : V(N.graph) → EuclideanSpace ℝ (Fin 2))
    (hlin : ∀ e : E(N.graph), isometryLinearPart (ι (N.gain e)) = 1) :
    2 ≤ Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap N ι p)) := by
  have _ : Fintype V(N.graph) := hVfin.fintype
  obtain ⟨v₀, hv₀⟩ := hVne
  let trMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      LinearMap.ker (affineOrbitRigidityMap N ι p) :=
    { toFun := fun b ↦ ⟨fun _ ↦ b, LinearMap.mem_ker.mpr <| funext fun e ↦ by
        simp [affineOrbitRigidityMap_apply, hlin e]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have hinj : Function.Injective trMap := fun b₁ b₂ h ↦
    congrArg (fun u : V(N.graph) → EuclideanSpace ℝ (Fin 2) ↦ u ⟨v₀, hv₀⟩)
      (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_euclideanSpace_fin] at hle

private lemma three_le_finrank_ker_of_all_gain_eq_one {α β Γ : Type*} [Group Γ]
    (N : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hVfin : V(N.graph).Finite) (p : V(N.graph) → EuclideanSpace ℝ (Fin 2))
    (hgain : ∀ e : E(N.graph), N.gain e = 1)
    {u₁ u₂ : V(N.graph)} (hp_ne : p u₁ ≠ p u₂) :
    3 ≤ Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap N ι p)) := by
  have _ : Fintype V(N.graph) := hVfin.fintype
  let rotVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-x 1, x 0]
  have hmem : ∀ (ω : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      (fun v : V(N.graph) ↦ ω • rotVec (p v) + b) ∈
        LinearMap.ker (affineOrbitRigidityMap N ι p) := fun ω b ↦ by
    let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ ω • !₂[-x 1, x 0] + b
    have hw : IsInfinitesimalRigidMotion w :=
      (isInfinitesimalRigidMotion_finTwo_iff w).mpr ⟨ω, b, fun _ ↦ rfl⟩
    rw [LinearMap.mem_ker]
    ext e
    rw [Pi.zero_apply, affineOrbitRigidityMap_apply, hgain e, map_one, map_one,
      LinearIsometryEquiv.coe_one, id_eq]
    change ⟪p (N.orient.tail e) - p (N.orient.head e),
      w (p (N.orient.tail e)) - w (p (N.orient.head e))⟫_ℝ = 0
    rw [real_inner_comm]
    exact hw (p (N.orient.tail e)) (p (N.orient.head e))
  let rigMap : (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      LinearMap.ker (affineOrbitRigidityMap N ι p) :=
    { toFun := fun x ↦ ⟨fun v ↦ x.1 • rotVec (p v) + x.2, hmem x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun v ↦ by
        change (x.1 + y.1) • rotVec (p v) + (x.2 + y.2) =
          (x.1 • rotVec (p v) + x.2) + (y.1 • rotVec (p v) + y.2)
        rw [add_smul]; abel
      map_smul' := fun c x ↦ Subtype.ext <| funext fun v ↦ by
        change (c * x.1) • rotVec (p v) + c • x.2 = c • (x.1 • rotVec (p v) + x.2)
        rw [smul_add, smul_smul] }
  have hinj : Function.Injective rigMap := by
    rintro ⟨ω₁, b₁⟩ ⟨ω₂, b₂⟩ heq
    have hval := congrArg Subtype.val heq
    have hu₁ : ω₁ • rotVec (p u₁) + b₁ = ω₂ • rotVec (p u₁) + b₂ :=
      congrArg (fun f : V(N.graph) → EuclideanSpace ℝ (Fin 2) ↦ f u₁) hval
    have hu₂ : ω₁ • rotVec (p u₂) + b₁ = ω₂ • rotVec (p u₂) + b₂ :=
      congrArg (fun f : V(N.graph) → EuclideanSpace ℝ (Fin 2) ↦ f u₂) hval
    have hdiff : (ω₁ - ω₂) • (rotVec (p u₁) - rotVec (p u₂)) = 0 := by
      calc (ω₁ - ω₂) • (rotVec (p u₁) - rotVec (p u₂))
          = ((ω₁ • rotVec (p u₁) + b₁) - (ω₁ • rotVec (p u₂) + b₁)) -
              ((ω₂ • rotVec (p u₁) + b₂) - (ω₂ • rotVec (p u₂) + b₂)) := by
            rw [sub_smul, smul_sub, smul_sub]; abel
        _ = 0 := by rw [hu₁, hu₂, sub_self]
    have hrot_ne : rotVec (p u₁) - rotVec (p u₂) ≠ 0 := fun h0 ↦ hp_ne <| by
      have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
      have h01 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
      simp only [rotVec, PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h01
      ext i; fin_cases i
      · change p u₁ 0 = p u₂ 0; linarith
      · change p u₁ 1 = p u₂ 1; linarith
    have hω : ω₁ = ω₂ := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hrot_ne)
    subst hω
    exact Prod.ext rfl (add_left_cancel hu₁)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at hle

end NecessityHelpers

/-! ### Main necessity theorem and wallpaper specializations -/

section MainNecessity

/-- **Unified necessity theorem**: for any subgroup `H ≤ pmGroup` containing two linearly
independent pure translations `pmElem t₁₀ t₁₁ 1`, `pmElem t₂₀ t₂₁ 1` and a reflection or glide
reflection `pmElem r₀ r₁ (-1)`, every minimally `(H, H.subtype)`-orbit rigid gain multigraph `M`
with finite non-empty vertex set is `H`-wallpaper-tight. -/
theorem isWallpaperTight_of_isOrbitMinimallyRigid {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M H.subtype) :
    IsWallpaperTight H M := by
  have hEfin : E(M.graph).Finite := finite_edgeSet_of_isOrbitIndep hVfin hM.2
  obtain ⟨p, hp⟩ := exists_isOrbitGeneric_of_finite_edge M H.subtype hEfin
  have hli : LinearIndependent ℝ (affineOrbitRigidityRow M H.subtype p) :=
    (isOrbitIndep_iff_forall_isOrbitGeneric M H.subtype hEfin).mp hM.2 p hp
  have hMrk : orbitRank M H.subtype p = E(M.graph).ncard :=
    orbitRank_eq_ncard_of_linearIndependent hEfin hli
  have hMker : Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap M H.subtype p)) = 1 := by
    rw [isOrbitSymRigid_iff.mp (hM.1 p hp)]
    exact finrank_trivialAffineSymFlexSubmodule_eq_one H hH hdet hT₁ hT₂ hR M hVne p
  have hMrn := orbitRank_add_finrank_ker_eq_two_mul_ncard M H.subtype hVfin p
  rw [hMrk, hMker] at hMrn
  have h21_sparse : M.graph.IsKLSparse 2 1 := by
    rw [Graph.isKLSparse_iff_forall_subgraph hVfin hEfin]
    intro K hK ⟨e₀, he₀⟩
    obtain ⟨x₀, _, hx₀⟩ := K.exists_isLink_of_mem_edgeSet he₀
    have hVKne : V(K).Nonempty := ⟨x₀, hx₀.left_mem⟩
    have hVKfin : V(K).Finite := hVfin.subset hK.vertexSet_mono
    have hEKfin : E(K).Finite := hEfin.subset hK.edgeSet_mono
    let N := M.restrictSubgraph hK
    let pK : V(N.graph) → EuclideanSpace ℝ (Fin 2) := fun v ↦ p ⟨v.1, hK.vertexSet_mono v.2⟩
    have hKrk : orbitRank N H.subtype pK = E(K).ncard :=
      orbitRank_eq_ncard_of_linearIndependent hEKfin (linearIndependent_restrictSubgraph hli hK)
    have hKrn := orbitRank_add_finrank_ker_eq_two_mul_ncard N H.subtype hVKfin pK
    have hVN : V(N.graph).ncard = V(K).ncard := rfl
    have h1le : 1 ≤ Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap N H.subtype pK)) := by
      have _ : Fintype V(N.graph) := hVKfin.fintype
      have htriv := finrank_trivialAffineSymFlexSubmodule_eq_one H hH hdet hT₁ hT₂ hR N hVKne pK
      rw [← htriv]
      exact Submodule.finrank_mono
        (trivialAffineSymFlexSubmodule_le_ker_affineOrbitRigidityMap N H.subtype pK)
    rw [hKrk, hVN] at hKrn
    omega
  rw [isWallpaperTight_iff]
  refine ⟨Graph.isKLTight_iff.mpr ⟨h21_sparse, hMrn⟩, fun G' hG' hpp ↦ ?_, fun G' hG' hbal ↦ ?_⟩
  · rw [Graph.isKLSparse_iff_forall_subgraph (hVfin.subset hG'.vertexSet_mono)
      (hEfin.subset hG'.edgeSet_mono)]
    intro K hKG' ⟨e₀, he₀⟩
    have hKM : K ≤ M.graph := hKG'.trans hG'
    obtain ⟨x₀, _, hx₀⟩ := K.exists_isLink_of_mem_edgeSet he₀
    have hVKne : V(K).Nonempty := ⟨x₀, hx₀.left_mem⟩
    have hVKfin : V(K).Finite := hVfin.subset hKM.vertexSet_mono
    have hEKfin : E(K).Finite := hEfin.subset hKM.edgeSet_mono
    let N := M.restrictSubgraph hKM
    let pK : V(N.graph) → EuclideanSpace ℝ (Fin 2) := fun v ↦ p ⟨v.1, hKM.vertexSet_mono v.2⟩
    have hbalK : N.IsHomBalanced (subgroupReflectionSignHom hH) := by
      have hbalG' := (isPurelyPeriodic_iff_isHomBalanced hH (M.restrictSubgraph hG')).mp hpp
      simpa only [M.restrictSubgraph_restrictSubgraph hG' hKG'] using
        hbalG'.restrictSubgraph hKG'
    obtain ⟨η, hη⟩ := N.exists_switchPotential_mem_subgroup (subgroupReflectionSignHom hH).ker
      (N.isHomBalanced_def (subgroupReflectionSignHom hH) ▸ hbalK)
    let N' := N.switchPotential η
    let pK' : V(N'.graph) → EuclideanSpace ℝ (Fin 2) := fun v ↦ H.subtype (η v) (pK v)
    have hKrk : orbitRank N' H.subtype pK' = E(K).ncard :=
      (orbitRank_switchPotential N H.subtype η pK).trans
        (orbitRank_eq_ncard_of_linearIndependent hEKfin
          (linearIndependent_restrictSubgraph hli hKM))
    have hKrn := orbitRank_add_finrank_ker_eq_two_mul_ncard N' H.subtype hVKfin pK'
    have hVN' : V(N'.graph).ncard = V(K).ncard := rfl
    have h2le : 2 ≤ Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap N' H.subtype pK')) :=
      two_le_finrank_ker_of_all_linearPart_eq_one N' H.subtype hVKfin hVKne pK' fun e ↦
        (mem_ker_subgroupReflectionSignHom_iff hH (N'.gain e)).mp (hη e)
    rw [hKrk, hVN'] at hKrn
    omega
  · rw [Graph.isKLSparse_iff_forall_subgraph (hVfin.subset hG'.vertexSet_mono)
      (hEfin.subset hG'.edgeSet_mono)]
    intro K hKG' ⟨e₀, he₀⟩
    have hKM : K ≤ M.graph := hKG'.trans hG'
    have hVKfin : V(K).Finite := hVfin.subset hKM.vertexSet_mono
    have hEKfin : E(K).Finite := hEfin.subset hKM.edgeSet_mono
    let N := M.restrictSubgraph hKM
    let pK : V(N.graph) → EuclideanSpace ℝ (Fin 2) := fun v ↦ p ⟨v.1, hKM.vertexSet_mono v.2⟩
    have hbalK : N.IsBalanced := by
      simpa only [M.restrictSubgraph_restrictSubgraph hG' hKG'] using
        hbal.restrictSubgraph hKG'
    obtain ⟨η, hη⟩ := N.exists_switchPotential_mem_subgroup (⊥ : Subgroup H) fun v ↦ by
      rw [N.isBalanced_def.mp hbalK v]
    let N' := N.switchPotential η
    let pK' : V(N'.graph) → EuclideanSpace ℝ (Fin 2) := fun v ↦ H.subtype (η v) (pK v)
    have hgain1 : ∀ e : E(N'.graph), N'.gain e = 1 := fun e ↦ Subgroup.mem_bot.mp (hη e)
    have hKrk : orbitRank N' H.subtype pK' = E(K).ncard :=
      (orbitRank_switchPotential N H.subtype η pK).trans
        (orbitRank_eq_ncard_of_linearIndependent hEKfin
          (linearIndependent_restrictSubgraph hli hKM))
    have hli' : LinearIndependent ℝ (affineOrbitRigidityRow N' H.subtype pK') := by
      have _ : Fintype E(N'.graph) := hEKfin.fintype
      have htop : LinearMap.range (affineOrbitRigidityMap N' H.subtype pK') = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [← orbitRank_def, hKrk, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, Module.finrank_self, mul_one, Fintype.card_eq_nat_card,
          Nat.card_coe_set_eq]
        rfl
      exact (linearIndependent_affineOrbitRigidityRow_iff_surjective N' H.subtype pK'
        hEKfin).mpr (LinearMap.range_eq_top.mp htop)
    let e' : E(N'.graph) := ⟨e₀, he₀⟩
    have hp_ne : pK' (N'.orient.tail e') ≠ pK' (N'.orient.head e') := fun heq ↦
      hli'.ne_zero e' <| LinearMap.ext fun u ↦ by
        simp [affineOrbitRigidityRow_apply, affineOrbitRigidityMap_apply, hgain1 e', heq]
    have hKrn := orbitRank_add_finrank_ker_eq_two_mul_ncard N' H.subtype hVKfin pK'
    have hVN' : V(N'.graph).ncard = V(K).ncard := rfl
    have h3le := three_le_finrank_ker_of_all_gain_eq_one N' H.subtype hVKfin pK' hgain1 hp_ne
    rw [hKrk, hVN'] at hKrn
    omega

/-- Every minimally rigid `pmGroup`-gain multigraph (with finite non-empty vertex set) is
`pm`-tight. -/
theorem isPmTight_of_isOrbitMinimallyRigid {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pmGroup.subtype) :
    IsPmTight M :=
  (isPmTight_iff_isWallpaperTight M).mpr <|
    isWallpaperTight_of_isOrbitMinimallyRigid pmGroup le_rfl (by decide)
      ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ hVfin hVne hM

/-- Every minimally rigid `cmGroup`-gain multigraph (with finite non-empty vertex set) is
`cm`-tight. -/
theorem isCmTight_of_isOrbitMinimallyRigid {α β : Type*}
    {M : Graph.GainGraph α β cmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M cmGroup.subtype) :
    IsCmTight M :=
  (isCmTight_iff_isWallpaperTight M).mpr <|
    isWallpaperTight_of_isOrbitMinimallyRigid cmGroup cmGroup_le_pmGroup (by decide)
      ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩
      hVfin hVne hM

/-- Every minimally rigid `pgGroup`-gain multigraph (with finite non-empty vertex set) is
`pg`-tight. -/
theorem isPgTight_of_isOrbitMinimallyRigid {α β : Type*}
    {M : Graph.GainGraph α β pgGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M pgGroup.subtype) :
    IsPgTight M :=
  (isPgTight_iff_isWallpaperTight M).mpr <|
    isWallpaperTight_of_isOrbitMinimallyRigid pgGroup pgGroup_le_pmGroup (by decide)
      ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
      ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
      ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩
      hVfin hVne hM

end MainNecessity

end Papers.arxiv_2502_14392

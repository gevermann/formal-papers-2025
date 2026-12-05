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

public import Papers.arxiv_2502_14392.Extensions
public import Papers.arxiv_2502_14392.Necessity
public import Papers.arxiv_2502_14392.ReductionsStraight
public import Papers.arxiv_2502_14392.ReductionsTwoNbr
public import Papers.arxiv_2502_14392.ReductionsThreeNbr

/-!
# Inductive Constructibility and Main Rigidity Characterizations ($pm$, $cm$, $pg$)

This module proves the inductive constructive characterization of split-tight and wallpaper-tight
gain multigraphs, completes the proof of the main combinatorial characterization of minimal orbit
rigidity for $\mathbb{Z}^2 \rtimes \mathcal{C}_s = pm$, extends it to all orientation-reversing
wallpaper subgroups $H \le pm$ containing two linearly independent translations and a reflection or
glide reflection (in particular $pm$, $cm$, and $pg$), and constructs concrete non-degenerate
multi-vertex positive and sharpness witnesses.

## Main declarations

* `isSplitTight_iff_isConstructibleFromK11With`: a gain multigraph `M` over `[Group Γ]` with
  `χ : Γ →* ℤˣ` is `χ`-split-tight iff it is constructible from a `χ`-split-tight $K_1^1$ gain
  graph via gained $0$-, $1$-, and loop-$1$-extensions.
* `isWallpaperTight_iff_isConstructibleFromK11`, `isPmTight_iff_isConstructibleFromK11`:
  Henneberg constructibility characterization for any subgroup `H ≤ pmGroup` and for `pmGroup`.
* `isOrbitMinimallyRigid_pmGroup_iff_isPmTight`: `M` is minimally rigid for `pmGroup` (on a finite
  non-empty vertex set) iff `IsPmTight M` (Theorem `\ref{Reflective}`).
* `isOrbitMinimallyRigid_iff_isWallpaperTight_of_wallpaper`,
  `isOrbitMinimallyRigid_cmGroup_iff_isCmTight`, `isOrbitMinimallyRigid_pgGroup_iff_isPgTight`,
  `isOrbitMinimallyRigid_iff_isWallpaperTight_of_mem_pm_cm_pg`: unified and group-specific
  characterizations for $\Gamma \in \{pm, cm, pg\}$.
* Multi-vertex (`|V| = 2`) positive witnesses (`isPmTight_segmentWithLoopPm`,
  `isOrbitMinimallyRigid_segmentWithLoopPm`, `isCmTight_segmentWithLoopCm`,
  `isOrbitMinimallyRigid_segmentWithLoopCm`, `isPgTight_segmentWithLoopPg`,
  `isOrbitMinimallyRigid_segmentWithLoopPg`) and negative sharpness witnesses isolating each of the
  three tightness conditions (`not_isPmTight_overcountedBanana`,
  `not_isPmTight_purelyPeriodicLoop`, `not_isPmTight_k4WithExtraEdge`).

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Section `\ref{ReflectiveReductions}`
  Theorem `\ref{Induction}` (`main.tex:515–517, 1043–1049`), Theorem `\ref{Reflective}`
  (`main.tex:241–243, 1051–1053`), and Section 5 final theorem for $\Gamma \in \{pm, cm, pg\}$
  (`main.tex:1057–1071`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open EuclideanGeometry Set
open scoped EuclideanGeometry Graph

/-! ### Reduction-size helpers and inductive constructibility from $K_1^1$ -/

section InductionTheorem

private lemma isK11GainGraph_of_isSplitTight_of_ncard_eq_one {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    (hV : V(M.graph).ncard = 1) : IsK11GainGraph M := by
  obtain ⟨v, l, hv, he, hl, _⟩ := hM.bouquet_iff.mp hV
  exact (isK11GainGraph_iff).mpr ⟨v, l, hv, he, hl⟩

private lemma ncard_vertexSet_red_add_one {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M_red : Graph.GainGraph α β Γ} (hVfin : V(M.graph).Finite) {v₀ : α}
    (hstep : IsGainedZeroRedAt M M_red v₀ ∨ IsGainedOneRedAt M M_red v₀ ∨
      IsGainedLoopOneRedAtWith χ M M_red v₀) :
    V(M_red.graph).ncard + 1 = V(M.graph).ncard := by
  have hdel_eq : ∀ {hv₀ : v₀ ∈ V(M.graph)} (_ : V(M_red.graph) = V(M.graph.deleteVerts {v₀})),
      V(M_red.graph).ncard + 1 = V(M.graph).ncard := by
    intro hv₀ hVeq
    rw [hVeq]
    exact Graph.ncard_vertexSet_deleteVerts_singleton hv₀ hVfin
  rcases hstep with h0 | h1 | hl1
  · obtain ⟨hv₀, _, hdel, _⟩ := isGainedZeroExtAt_iff.mp (isGainedZeroRedAt_iff.mp h0)
    exact hdel_eq (hv₀ := hv₀) (by rw [← hdel]; rfl)
  · obtain ⟨hv₀, _, e, _, _, _, _, _, _, _, hdel, _⟩ :=
      isGainedOneExtAt_iff.mp (isGainedOneRedAt_iff.mp h1)
    exact hdel_eq (hv₀ := hv₀) (by
      have heq := congrArg (fun N : Graph.GainGraph α β Γ ↦ V(N.graph)) hdel
      change V((M.deleteVertex v₀).graph) = V((M_red.deleteEdge e.1).graph) at heq
      rw [M.deleteVertex_graph, M_red.deleteEdge_graph, Graph.vertexSet_deleteEdges] at heq
      exact heq.symm)
  · obtain ⟨hv₀, _, hdel, _⟩ :=
      isGainedLoopOneExtAtWith_iff.mp (isGainedLoopOneRedAtWith_iff.mp hl1)
    exact hdel_eq (hv₀ := hv₀) (by rw [← hdel]; rfl)

private lemma exists_gainedRed_isSplitTight {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ) (hV2 : 2 ≤ V(M.graph).ncard) :
    ∃ (M_red : Graph.GainGraph α β Γ) (v₀ : α),
      (IsGainedZeroRedAt M M_red v₀ ∨ IsGainedOneRedAt M M_red v₀ ∨
        IsGainedLoopOneRedAtWith χ M M_red v₀) ∧ M_red.IsSplitTight χ := by
  obtain ⟨v₀, hv₀, hd2 | hd3⟩ := hM.exists_degree_two_or_three hV2
  · obtain ⟨M_red, hred, htight⟩ := exists_isGainedZeroRedAt_of_degree_two hM hV2 hv₀ hd2
    exact ⟨M_red, v₀, Or.inl hred, htight⟩
  · by_cases hloop : (M.graph.loopSet v₀).Nonempty
    · obtain ⟨M_red, hred, htight⟩ :=
        exists_isGainedLoopOneRedAtWith_of_degree_three_loop hM hv₀ hd3 hloop
      exact ⟨M_red, v₀, Or.inr (Or.inr hred), htight⟩
    · have hloop_empty : M.graph.loopSet v₀ = ∅ := not_nonempty_iff_eq_empty.mp hloop
      have hEfin := hM.1.isKLSparse.finite_edgeSet
      have hinc_fin : (M.graph.incidenceSet v₀).Finite :=
        hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀)
      have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet hinc_fin
      rw [hloop_empty, ncard_empty, add_zero, Graph.incidenceCount_def] at hdeg
      have hinc_card : (M.graph.incidenceSet v₀).ncard = 3 := hdeg.symm.trans hd3
      let S : Set α := {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}
      have hS_fin : S.Finite := by
        refine (hM.1.isKLSparse.finite_vertexSet).subset fun w hw ↦ ?_
        exact hw.2.right_mem
      have hS_sub : S ⊆ (fun e : E(M.graph) ↦ (M.otherEnd v₀ e).1) ''
          {e : E(M.graph) | e.1 ∈ M.graph.incidenceSet v₀} := by
        rintro w ⟨hw_ne, f, hfl⟩
        have hfM : f ∈ E(M.graph) := hfl.edge_mem
        have hincf : M.graph.Inc f v₀ := hfl.inc_left
        refine ⟨⟨f, hfM⟩, (M.graph.mem_incidenceSet v₀ f).mpr hincf, ?_⟩
        exact (M.isLink_otherEnd_of_inc hincf).right_unique hfl
      have hS_le3 : S.ncard ≤ 3 := by
        calc S.ncard
            ≤ ((fun e : E(M.graph) ↦ (M.otherEnd v₀ e).1) ''
                {e : E(M.graph) | e.1 ∈ M.graph.incidenceSet v₀}).ncard :=
              ncard_le_ncard hS_sub ((hinc_fin.preimage Subtype.val_injective.injOn).image _)
          _ ≤ ({e : E(M.graph) | e.1 ∈ M.graph.incidenceSet v₀}).ncard :=
              ncard_image_le (hinc_fin.preimage Subtype.val_injective.injOn)
          _ ≤ (M.graph.incidenceSet v₀).ncard := by
              rw [← ncard_image_of_injective _ Subtype.val_injective]
              refine ncard_le_ncard ?_ hinc_fin
              rintro f ⟨e, he, rfl⟩
              exact he
          _ = 3 := hinc_card
      have hS_pos : 1 ≤ S.ncard := by
        obtain ⟨f, hf_inc⟩ := (ncard_pos hinc_fin).mp (by omega)
        have hincf : M.graph.Inc f v₀ := (M.graph.mem_incidenceSet v₀ f).mp hf_inc
        let e : E(M.graph) := ⟨f, hincf.edge_mem⟩
        have hnl : ¬ M.graph.IsLoopAt f v₀ := fun hl ↦
          notMem_empty f (hloop_empty ▸ (M.graph.mem_loopSet v₀ f).mpr hl)
        have hw_mem : (M.otherEnd v₀ e).1 ∈ S :=
          ⟨M.otherEnd_ne_of_not_isLoopAt hincf hnl, ⟨e.1, M.isLink_otherEnd_of_inc hincf⟩⟩
        exact (ncard_pos hS_fin).mpr ⟨_, hw_mem⟩
      interval_cases hnbr : S.ncard
      · obtain ⟨M_red, hred, htight⟩ :=
          exists_isGainedOneRedAt_of_degree_three_one_neighbour hM hv₀ hd3 hloop_empty hnbr
        exact ⟨M_red, v₀, Or.inr (Or.inl hred), htight⟩
      · obtain ⟨M_red, hred, htight⟩ :=
          exists_isGainedOneRedAt_of_degree_three_two_neighbours hM hv₀ hd3 hloop_empty hnbr
        exact ⟨M_red, v₀, Or.inr (Or.inl hred), htight⟩
      · obtain ⟨M_red, hred, htight⟩ :=
          exists_isGainedOneRedAt_of_degree_three_three_neighbours hM hv₀ hd3 hloop_empty hnbr
        exact ⟨M_red, v₀, Or.inr (Or.inl hred), htight⟩

private lemma isConstructibleFromK11With_of_isSplitTight_aux {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} (n : ℕ) :
    ∀ M : Graph.GainGraph α β Γ, M.IsSplitTight χ → V(M.graph).ncard ≤ n →
      IsConstructibleFromK11With χ M := by
  induction n with
  | zero =>
    intro M hM hle
    have := hM.one_le_ncard_vertexSet
    omega
  | succ k ih =>
    intro M hM hle
    have hV1 := hM.one_le_ncard_vertexSet
    by_cases h1 : V(M.graph).ncard = 1
    · rw [isConstructibleFromK11With_def]
      exact ⟨M, isK11GainGraph_of_isSplitTight_of_ncard_eq_one hM h1, hM,
        Relation.ReflTransGen.refl⟩
    · have hV2 : 2 ≤ V(M.graph).ncard := by omega
      obtain ⟨M_red, v₀, hred, hM_red⟩ := exists_gainedRed_isSplitTight hM hV2
      have hcnt := ncard_vertexSet_red_add_one hM.1.isKLSparse.finite_vertexSet hred
      have hcons_red : IsConstructibleFromK11With χ M_red := ih M_red hM_red (by omega)
      rw [isConstructibleFromK11With_def] at hcons_red ⊢
      obtain ⟨M₀, hK11, hM₀, hsteps⟩ := hcons_red
      have hstep : IsGainedExtStep χ M_red M := by
        rw [isGainedExtStep_iff]
        rcases hred with h0 | h1' | hl1
        · exact Or.inl ((isGainedZeroExt_iff).mpr ⟨v₀, isGainedZeroRedAt_iff.mp h0⟩)
        · exact Or.inr (Or.inl ((isGainedOneExt_iff).mpr ⟨v₀, isGainedOneRedAt_iff.mp h1'⟩))
        · exact Or.inr (Or.inr
            ((isGainedLoopOneExtWith_iff).mpr ⟨v₀, isGainedLoopOneRedAtWith_iff.mp hl1⟩))
      exact ⟨M₀, hK11, hM₀, hsteps.tail hstep⟩

/-- **Inductive constructibility characterization (`Theorem \ref{Induction}`)**: a gain multigraph
`M` over `[Group Γ]` relative to `χ : Γ →* ℤˣ` is `χ`-split-tight if and only if it is
constructible from a `χ`-split-tight gain graph on $K_1^1$ via gained $0$-, $1$-, and
`χ`-loop-$1$-extensions. -/
theorem isSplitTight_iff_isConstructibleFromK11With {α β Γ : Type*} [Group Γ]
    (χ : Γ →* ℤˣ) (M : Graph.GainGraph α β Γ) :
    M.IsSplitTight χ ↔ IsConstructibleFromK11With χ M :=
  ⟨fun hM ↦ isConstructibleFromK11With_of_isSplitTight_aux V(M.graph).ncard M hM le_rfl,
    fun hcons ↦ hcons.isSplitTight⟩

/-- For any subgroup `H ≤ pmGroup`, an `H`-gain multigraph `M` is `H`-wallpaper-tight if and only
if it is constructible from an `H`-tight $K_1^1$ gain graph via gained $0$-, $1$-, and
loop-$1$-extensions. -/
theorem isWallpaperTight_iff_isConstructibleFromK11 {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) :
    IsWallpaperTight H M ↔ IsConstructibleFromK11 hH M := by
  rw [isWallpaperTight_iff_isSplitTight hH, isConstructibleFromK11_iff_with hH]
  exact isSplitTight_iff_isConstructibleFromK11With (subgroupReflectionSignHom hH) M

/-- A `pmGroup`-gain multigraph `M` is `pm`-tight if and only if it is constructible from a
`pm`-tight $K_1^1$ gain graph via gained $0$-, $1$-, and loop-$1$-extensions. -/
theorem isPmTight_iff_isConstructibleFromK11 {α β : Type*}
    (M : Graph.GainGraph α β pmGroup) :
    IsPmTight M ↔ IsConstructibleFromK11 le_rfl M := by
  rw [isPmTight_iff_isWallpaperTight]
  exact isWallpaperTight_iff_isConstructibleFromK11 le_rfl M

end InductionTheorem

/-! ### Main minimal orbit rigidity characterizations (`pm`, `cm`, `pg`) -/

section MainCharacterizations

/-- **Unified minimal orbit rigidity theorem**: for any planar wallpaper subgroup `H ≤ pmGroup`
containing two linearly independent translations `pmElem t₁₀ t₁₁ 1`, `pmElem t₂₀ t₂₁ 1` and a
reflection or glide reflection `pmElem r₀ r₁ (-1)`, a gain multigraph `M` with finite non-empty
vertex set is minimally `(H, H.subtype)`-orbit rigid if and only if `IsWallpaperTight H M`. -/
theorem isOrbitMinimallyRigid_iff_isWallpaperTight_of_wallpaper {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty) :
    IsOrbitMinimallyRigid M H.subtype ↔ IsWallpaperTight H M :=
  ⟨fun hM ↦ isWallpaperTight_of_isOrbitMinimallyRigid H hH hdet hT₁ hT₂ hR hVfin hVne hM,
    fun htight ↦
      ((isWallpaperTight_iff_isConstructibleFromK11 hH M).mp htight).isOrbitMinimallyRigid
        H hH hdet hT₁ hT₂ hR⟩

/-- **Theorem `\ref{Reflective}` ($\mathbb{Z}^2 \rtimes \mathcal{C}_s = pm$)**: on a finite
non-empty vertex set, a `pmGroup`-gain multigraph `M` is minimally orbit rigid if and only if it is
`pm`-tight (`IsPmTight M`). -/
theorem isOrbitMinimallyRigid_pmGroup_iff_isPmTight {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty) :
    IsOrbitMinimallyRigid M pmGroup.subtype ↔ IsPmTight M := by
  rw [isPmTight_iff_isWallpaperTight]
  exact isOrbitMinimallyRigid_iff_isWallpaperTight_of_wallpaper pmGroup le_rfl (by decide)
    ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ ⟨0, 0, -1, rfl⟩ hVfin hVne

/-- On a finite non-empty vertex set, a `cmGroup`-gain multigraph `M` is minimally orbit rigid if
and only if it is `cm`-tight (`IsCmTight M`). -/
theorem isOrbitMinimallyRigid_cmGroup_iff_isCmTight {α β : Type*}
    {M : Graph.GainGraph α β cmGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty) :
    IsOrbitMinimallyRigid M cmGroup.subtype ↔ IsCmTight M := by
  rw [isCmTight_iff_isWallpaperTight]
  exact isOrbitMinimallyRigid_iff_isWallpaperTight_of_wallpaper cmGroup cmGroup_le_pmGroup
    (by decide) ⟨1, 1, 1, ⟨1, rfl⟩, rfl⟩ ⟨1, -1, 1, ⟨0, rfl⟩, rfl⟩ ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩
    hVfin hVne

/-- On a finite non-empty vertex set, a `pgGroup`-gain multigraph `M` is minimally orbit rigid if
and only if it is `pg`-tight (`IsPgTight M`). -/
theorem isOrbitMinimallyRigid_pgGroup_iff_isPgTight {α β : Type*}
    {M : Graph.GainGraph α β pgGroup} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty) :
    IsOrbitMinimallyRigid M pgGroup.subtype ↔ IsPgTight M := by
  rw [isPgTight_iff_isWallpaperTight]
  exact isOrbitMinimallyRigid_iff_isWallpaperTight_of_wallpaper pgGroup pgGroup_le_pmGroup
    (by decide)
    ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨0, 1, 1, fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩
    ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩
    hVfin hVne

/-- **Section 5 unified theorem for $\Gamma \in \{pm, cm, pg\}$**: for any wallpaper group
`H ∈ ({pmGroup, cmGroup, pgGroup} : Set _)`, an `H`-gain multigraph `M` with finite non-empty
vertex set is minimally `(H, H.subtype)`-orbit rigid if and only if it is `H`-wallpaper-tight. -/
theorem isOrbitMinimallyRigid_iff_isWallpaperTight_of_mem_pm_cm_pg {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ∈ ({pmGroup, cmGroup, pgGroup} : Set _))
    {M : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty) :
    IsOrbitMinimallyRigid M H.subtype ↔ IsWallpaperTight H M := by
  rcases mem_insert_iff.mp hH with rfl | hH'
  · simpa only [isPmTight_iff_isWallpaperTight] using
      isOrbitMinimallyRigid_pmGroup_iff_isPmTight hVfin hVne
  · rcases mem_insert_iff.mp hH' with rfl | hH''
    · simpa only [isCmTight_iff_isWallpaperTight] using
        isOrbitMinimallyRigid_cmGroup_iff_isCmTight hVfin hVne
    · rw [mem_singleton_iff] at hH''
      subst hH''
      simpa only [isPgTight_iff_isWallpaperTight] using
        isOrbitMinimallyRigid_pgGroup_iff_isPgTight hVfin hVne

/-- Unconditional sufficiency for `pmGroup`: every `pm`-tight gain multigraph is minimally rigid. -/
theorem isOrbitMinimallyRigid_of_isPmTight {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hM : IsPmTight M) :
    IsOrbitMinimallyRigid M pmGroup.subtype :=
  ((isPmTight_iff_isConstructibleFromK11 M).mp hM).isOrbitMinimallyRigid_pmGroup

/-- Unconditional sufficiency for `cmGroup`: every `cm`-tight gain multigraph is minimally rigid. -/
theorem isOrbitMinimallyRigid_of_isCmTight {α β : Type*}
    {M : Graph.GainGraph α β cmGroup} (hM : IsCmTight M) :
    IsOrbitMinimallyRigid M cmGroup.subtype :=
  ((isWallpaperTight_iff_isConstructibleFromK11 cmGroup_le_pmGroup M).mp
    ((isCmTight_iff_isWallpaperTight M).mp hM)).isOrbitMinimallyRigid_cmGroup

/-- Unconditional sufficiency for `pgGroup`: every `pg`-tight gain multigraph is minimally rigid. -/
theorem isOrbitMinimallyRigid_of_isPgTight {α β : Type*}
    {M : Graph.GainGraph α β pgGroup} (hM : IsPgTight M) :
    IsOrbitMinimallyRigid M pgGroup.subtype :=
  ((isWallpaperTight_iff_isConstructibleFromK11 pgGroup_le_pmGroup M).mp
    ((isPgTight_iff_isWallpaperTight M).mp hM)).isOrbitMinimallyRigid_pgGroup

end MainCharacterizations

/-! ### Concrete Multi-Vertex Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

private def singleLoopGainGraph
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (g : H) (hg : g ≠ 1) : Graph.GainGraph (Fin 2) (Fin 3) H where
  graph := Graph.bouquet (0 : Fin 2) ({0} : Set (Fin 3))
  orient :=
    { tail := fun _ ↦ ⟨0, by simp⟩
      head := fun _ ↦ ⟨0, by simp⟩
      isLink := fun e ↦ by
        have he : e.1 = 0 := mem_singleton_iff.mp e.2
        simp [he] }
  gain := fun _ ↦ g
  gain_ne_one_of_isLoop := fun _ _ ↦ hg
  eq_of_same_orient_gain_eq := fun e₁ e₂ _ _ _ ↦
    Subtype.ext ((mem_singleton_iff.mp e₁.2).trans (mem_singleton_iff.mp e₂.2).symm)
  eq_of_rev_orient_gain_eq_inv := fun e₁ e₂ _ _ _ ↦
    Subtype.ext ((mem_singleton_iff.mp e₁.2).trans (mem_singleton_iff.mp e₂.2).symm)

private lemma segmentWithLoop_eq_or_eq (e : Fin 3) (u v x y : Fin 2)
    (h₁ : (e = 0 ∧ u = 0 ∧ v = 0) ∨ (e = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e = 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))))
    (h₂ : (e = 0 ∧ x = 0 ∧ y = 0) ∨ (e = 1 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
      (e = 2 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))) :
    u = x ∨ u = y := by
  rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases h₂ with ⟨h2, rfl, rfl⟩ | ⟨h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h2 (by decide)

private def segmentWithLoopGraph : Graph (Fin 2) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (e = 0 ∧ u = 0 ∧ v = 0) ∨
    (e = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (e = 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))
  isLink_symm := fun e _ ↦ ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := fun e u v x y h₁ h₂ ↦ segmentWithLoop_eq_or_eq e u v x y h₁ h₂
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    fin_cases e
    · exact ⟨0, 0, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨0, 1, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · exact ⟨0, 1, Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
  left_mem_of_isLink _ _ _ _ := trivial

private lemma segmentWithLoopGraph_isLink (e : Fin 3) (u v : Fin 2) :
    segmentWithLoopGraph.IsLink e u v ↔
      (e = 0 ∧ u = 0 ∧ v = 0) ∨
      (e = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e = 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) := Iff.rfl

private def segTail (e : Fin 3) : Fin 2 := if e = 0 then 0 else 1

private def segmentWithLoopGainGraph
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (g₀ g₁ g₂ : H) (hg₀ : g₀ ≠ 1) (hg₁₂ : g₁ ≠ g₂) : Graph.GainGraph (Fin 2) (Fin 3) H where
  graph := segmentWithLoopGraph
  orient :=
    { tail := fun e ↦ ⟨segTail e.1, trivial⟩
      head := fun _ ↦ ⟨0, trivial⟩
      isLink := fun e ↦ by
        rcases e with ⟨e, _⟩
        fin_cases e
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) }
  gain := fun e ↦ if e.1 = 0 then g₀ else if e.1 = 1 then g₁ else g₂
  gain_ne_one_of_isLoop := fun e hl ↦ by
    rcases e with ⟨e, _⟩
    have h0 : segTail e = 0 := congrArg Subtype.val hl
    fin_cases e
    · exact hg₀
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  eq_of_same_orient_gain_eq := fun e₁ e₂ ht _ hg ↦ by
    rcases e₁ with ⟨e₁, _⟩; rcases e₂ with ⟨e₂, _⟩
    have hte : segTail e₁ = segTail e₂ := congrArg Subtype.val ht
    fin_cases e₁ <;> fin_cases e₂ <;> first
      | rfl | exact absurd hte (by decide) | exact absurd hg hg₁₂ | exact absurd hg hg₁₂.symm
  eq_of_rev_orient_gain_eq_inv := fun e₁ e₂ ht hh _ ↦ by
    rcases e₁ with ⟨e₁, _⟩; rcases e₂ with ⟨e₂, _⟩
    have hte : segTail e₁ = (0 : Fin 2) := congrArg Subtype.val ht
    have hhe : (0 : Fin 2) = segTail e₂ := congrArg Subtype.val hh
    fin_cases e₁ <;> fin_cases e₂ <;> first
      | rfl | exact absurd hte (by decide) | exact absurd hhe (by decide)

private lemma gainGraph_ext_orient_heq {α β Γ : Type*} [Group Γ]
    {M₁ M₂ : Graph.GainGraph α β Γ} (hG : M₁.graph = M₂.graph)
    (ht : ∀ (e : β) (h₁ : e ∈ E(M₁.graph)) (h₂ : e ∈ E(M₂.graph)),
      (M₁.orient.tail ⟨e, h₁⟩ : α) = (M₂.orient.tail ⟨e, h₂⟩ : α)) :
    HEq M₁.orient M₂.orient := by
  cases M₁ with
  | mk G₁ o₁ g₁ _ _ _ =>
    cases M₂ with
    | mk G₂ o₂ g₂ _ _ _ =>
      dsimp only at hG ht
      subst hG
      rw [heq_iff_eq]
      exact Graph.Orientation.ext fun e ↦ Subtype.ext (ht e.1 e.2 e.2)

private lemma isGainedZeroExt_singleLoop_segmentWithLoop
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (g₀ g₁ g₂ : H) (hg₀ : g₀ ≠ 1) (hg₁₂ : g₁ ≠ g₂)
    (hsign : subgroupReflectionSignHom hH g₀ ≠ 1) :
    IsConstructibleFromK11 hH (segmentWithLoopGainGraph g₀ g₁ g₂ hg₀ hg₁₂) := by
  let M₀ := singleLoopGainGraph g₀ hg₀
  let M₁ := segmentWithLoopGainGraph g₀ g₁ g₂ hg₀ hg₁₂
  have hK11 : IsK11GainGraph M₀ := (isK11GainGraph_iff).mpr
    ⟨0, ⟨0, by simp [M₀, singleLoopGainGraph]⟩, by simp [M₀, singleLoopGainGraph],
      by simp [M₀, singleLoopGainGraph], by simp [M₀, singleLoopGainGraph]⟩
  have htight₀ : IsWallpaperTight H M₀ :=
    (isWallpaperTight_iff_of_isK11GainGraph hH
      (v := (0 : Fin 2)) (l := ⟨0, by simp [M₀, singleLoopGainGraph]⟩)
      (by simp [M₀, singleLoopGainGraph]) (by simp [M₀, singleLoopGainGraph])
      (by simp [M₀, singleLoopGainGraph])).mpr hsign
  have h1notV0 : (1 : Fin 2) ∉ V(M₀.graph) := by simp [M₀, singleLoopGainGraph]
  have h1V1 : (1 : Fin 2) ∈ V(M₁.graph) := trivial
  have hdel : M₁.deleteVertex (1 : Fin 2) = M₀ := by
    have hGeq : (M₁.deleteVertex (1 : Fin 2)).graph = M₀.graph := by
      refine Graph.ext (by ext x; fin_cases x <;> simp [M₀, M₁, singleLoopGainGraph,
        segmentWithLoopGainGraph, segmentWithLoopGraph]) fun e x y ↦ ?_
      rw [Graph.GainGraph.deleteVertex_graph, Graph.deleteVerts_isLink, mem_singleton_iff]
      simp only [M₀, M₁, singleLoopGainGraph, segmentWithLoopGainGraph,
        Graph.bouquet_isLink, mem_singleton_iff, segmentWithLoopGraph_isLink]
      fin_cases e <;> fin_cases x <;> fin_cases y <;> decide
    have hOeq := gainGraph_ext_orient_heq hGeq fun e h₁ h₂ ↦ by
      have he0 : e = 0 := by simpa [M₀, singleLoopGainGraph] using h₂
      subst he0
      change ((M₁.orient.restrict Graph.deleteVerts_le).tail ⟨0, h₁⟩ : Fin 2) =
        (M₀.orient.tail ⟨0, h₂⟩ : Fin 2)
      rw [Graph.Orientation.coe_restrict_tail]
      rfl
    refine Graph.GainGraph.ext_of_same_graph_orient hGeq hOeq fun e h₁ h₂ ↦ ?_
    have he0 : e = 0 := by simpa [M₀, singleLoopGainGraph] using h₂
    subst he0
    rfl
  have hinc : M₁.graph.incidenceSet (1 : Fin 2) = {(1 : Fin 3), (2 : Fin 3)} := by
    ext e
    rw [Graph.mem_incidenceSet]
    fin_cases e <;> simp [M₁, segmentWithLoopGainGraph, Graph.Inc, segmentWithLoopGraph_isLink]
  have hene12 : (⟨1, trivial⟩ : E(M₁.graph)) ≠ ⟨2, trivial⟩ := fun h ↦ by
    have h12 : (1 : Fin 3) = 2 := congrArg Subtype.val h
    exact absurd h12 (by decide)
  have hext : IsGainedZeroExt M₀ M₁ :=
    isGainedZeroExt_iff.mpr
      ⟨1, isGainedZeroExtAt_iff.mpr
        ⟨h1V1, h1notV0, hdel, ⟨1, trivial⟩, ⟨2, trivial⟩, ⟨0, by simp [M₀, singleLoopGainGraph]⟩,
          ⟨0, by simp [M₀, singleLoopGainGraph]⟩, hene12, hinc,
          by simp [M₁, segmentWithLoopGainGraph, segmentWithLoopGraph_isLink],
          by simp [M₁, segmentWithLoopGainGraph, segmentWithLoopGraph_isLink]⟩⟩
  rw [isConstructibleFromK11_def]
  exact ⟨M₀, hK11, htight₀,
    Relation.ReflTransGen.single ((isGainedExtStep_iff).mpr (Or.inl hext))⟩

private def reflPm : pmGroup := ⟨pmElem 0 0 (-1), pmElem_mem_pmGroup 0 0 (-1)⟩
private def reflCm : cmGroup := ⟨pmElem 0 0 (-1), ⟨0, 0, -1, ⟨0, rfl⟩, rfl⟩⟩
private def glidePg : pgGroup :=
  ⟨pmElem 1 0 (-1), ⟨1, 0, -1, fun h ↦ absurd h (by decide), fun _ ↦ ⟨0, rfl⟩, rfl⟩⟩

private def translXPm : pmGroup := ⟨pmElem 1 0 1, pmElem_mem_pmGroup 1 0 1⟩
private def translXCm : cmGroup := ⟨pmElem 2 0 1, ⟨2, 0, 1, ⟨1, rfl⟩, rfl⟩⟩
private def translXPg : pgGroup :=
  ⟨pmElem 2 0 1, ⟨2, 0, 1, fun _ ↦ ⟨1, rfl⟩, fun h ↦ absurd h (by decide), rfl⟩⟩

private lemma reflPm_ne_one : reflPm ≠ 1 := fun h ↦ by
  have h' : pmElem 0 0 (-1) = pmElem 0 0 1 :=
    (congrArg Subtype.val h : reflPm.1 = (1 : pmGroup).1).trans pmElem_zero_zero_one.symm
  exact absurd (pmElem_injective h').2.2 (by decide)

private lemma translXPm_ne_one : translXPm ≠ 1 := fun h ↦ by
  have h' : pmElem 1 0 1 = pmElem 0 0 1 :=
    (congrArg Subtype.val h : translXPm.1 = (1 : pmGroup).1).trans pmElem_zero_zero_one.symm
  exact absurd (pmElem_injective h').1 (by decide)

private lemma reflCm_ne_one : reflCm ≠ 1 := fun h ↦ by
  have h' : pmElem 0 0 (-1) = pmElem 0 0 1 :=
    (congrArg Subtype.val h : reflCm.1 = (1 : cmGroup).1).trans pmElem_zero_zero_one.symm
  exact absurd (pmElem_injective h').2.2 (by decide)

private lemma translXCm_ne_one : translXCm ≠ 1 := fun h ↦ by
  have h' : pmElem 2 0 1 = pmElem 0 0 1 :=
    (congrArg Subtype.val h : translXCm.1 = (1 : cmGroup).1).trans pmElem_zero_zero_one.symm
  exact absurd (pmElem_injective h').1 (by decide)

private lemma glidePg_ne_one : glidePg ≠ 1 := fun h ↦ by
  have h' : pmElem 1 0 (-1) = pmElem 0 0 1 :=
    (congrArg Subtype.val h : glidePg.1 = (1 : pgGroup).1).trans pmElem_zero_zero_one.symm
  exact absurd (pmElem_injective h').2.2 (by decide)

private lemma translXPg_ne_one : translXPg ≠ 1 := fun h ↦ by
  have h' : pmElem 2 0 1 = pmElem 0 0 1 :=
    (congrArg Subtype.val h : translXPg.1 = (1 : pgGroup).1).trans pmElem_zero_zero_one.symm
  exact absurd (pmElem_injective h').1 (by decide)

/-- Non-degenerate $2$-vertex `pmGroup`-gain witness: a `K₁¹` reflection loop extended by a gained
$0$-extension with two parallel edges of distinct gains `1` and `translXPm`. -/
noncomputable def segmentWithLoopPm : Graph.GainGraph (Fin 2) (Fin 3) pmGroup :=
  segmentWithLoopGainGraph reflPm 1 translXPm reflPm_ne_one translXPm_ne_one.symm

/-- Non-degenerate $2$-vertex `cmGroup`-gain witness. -/
noncomputable def segmentWithLoopCm : Graph.GainGraph (Fin 2) (Fin 3) cmGroup :=
  segmentWithLoopGainGraph reflCm 1 translXCm reflCm_ne_one translXCm_ne_one.symm

/-- Non-degenerate $2$-vertex `pgGroup`-gain witness. -/
noncomputable def segmentWithLoopPg : Graph.GainGraph (Fin 2) (Fin 3) pgGroup :=
  segmentWithLoopGainGraph glidePg 1 translXPg glidePg_ne_one translXPg_ne_one.symm

/-- Positive $2$-vertex witness: `segmentWithLoopPm` is `pm`-tight. -/
theorem isPmTight_segmentWithLoopPm : IsPmTight segmentWithLoopPm :=
  (isPmTight_iff_isConstructibleFromK11 segmentWithLoopPm).mpr <|
    isGainedZeroExt_singleLoop_segmentWithLoop le_rfl reflPm 1 translXPm
      reflPm_ne_one translXPm_ne_one.symm (by
        change pmSign reflPm ≠ 1
        rw [show reflPm = ⟨pmElem 0 0 (-1), pmElem_mem_pmGroup 0 0 (-1)⟩ from rfl, pmSign_pmElem]
        decide)

/-- Positive $2$-vertex witness: `segmentWithLoopPm` is minimally orbit rigid for `pmGroup`. -/
theorem isOrbitMinimallyRigid_segmentWithLoopPm :
    IsOrbitMinimallyRigid segmentWithLoopPm pmGroup.subtype :=
  isOrbitMinimallyRigid_of_isPmTight isPmTight_segmentWithLoopPm

/-- Positive $2$-vertex witness: `segmentWithLoopCm` is `cm`-tight. -/
theorem isCmTight_segmentWithLoopCm : IsCmTight segmentWithLoopCm :=
  (isCmTight_iff_isWallpaperTight segmentWithLoopCm).mpr <|
    (isWallpaperTight_iff_isConstructibleFromK11 cmGroup_le_pmGroup segmentWithLoopCm).mpr <|
      isGainedZeroExt_singleLoop_segmentWithLoop cmGroup_le_pmGroup reflCm 1 translXCm
        reflCm_ne_one translXCm_ne_one.symm (by
          change pmSign ⟨pmElem 0 0 (-1), cmGroup_le_pmGroup reflCm.2⟩ ≠ 1
          rw [pmSign_pmElem]
          decide)

/-- Positive $2$-vertex witness: `segmentWithLoopCm` is minimally orbit rigid for `cmGroup`. -/
theorem isOrbitMinimallyRigid_segmentWithLoopCm :
    IsOrbitMinimallyRigid segmentWithLoopCm cmGroup.subtype :=
  isOrbitMinimallyRigid_of_isCmTight isCmTight_segmentWithLoopCm

/-- Positive $2$-vertex witness: `segmentWithLoopPg` is `pg`-tight. -/
theorem isPgTight_segmentWithLoopPg : IsPgTight segmentWithLoopPg :=
  (isPgTight_iff_isWallpaperTight segmentWithLoopPg).mpr <|
    (isWallpaperTight_iff_isConstructibleFromK11 pgGroup_le_pmGroup segmentWithLoopPg).mpr <|
      isGainedZeroExt_singleLoop_segmentWithLoop pgGroup_le_pmGroup glidePg 1 translXPg
        glidePg_ne_one translXPg_ne_one.symm (by
          change pmSign ⟨pmElem 1 0 (-1), pgGroup_le_pmGroup glidePg.2⟩ ≠ 1
          rw [pmSign_pmElem]
          decide)

/-- Positive $2$-vertex witness: `segmentWithLoopPg` is minimally orbit rigid for `pgGroup`. -/
theorem isOrbitMinimallyRigid_segmentWithLoopPg :
    IsOrbitMinimallyRigid segmentWithLoopPg pgGroup.subtype :=
  isOrbitMinimallyRigid_of_isPgTight isPgTight_segmentWithLoopPg

/-- Negative witness failing only the $(2, 1)$-tight count (`|E| = 4 > 2|V| - 1 = 3`):
a $2$-vertex banana with $4$ distinct translation-gain edges. -/
noncomputable def overcountedBananaPm : Graph.GainGraph (Fin 2) (Fin 4) pmGroup where
  graph := Graph.banana (0 : Fin 2) 1 Set.univ
  orient :=
    { tail := fun _ ↦ ⟨0, by simp⟩
      head := fun _ ↦ ⟨1, by simp⟩
      isLink := fun _ ↦ by simp }
  gain := fun e ↦ ⟨pmElem e.1 0 1, pmElem_mem_pmGroup e.1 0 1⟩
  gain_ne_one_of_isLoop := fun e hl ↦ by
    exfalso
    have h01 : (0 : Fin 2) = 1 := congrArg Subtype.val hl
    exact absurd h01 (by decide)
  eq_of_same_orient_gain_eq := fun e₁ e₂ _ _ hg ↦ by
    have h1 := (pmElem_injective (congrArg Subtype.val hg)).1
    exact Subtype.ext (Fin.ext (by omega))
  eq_of_rev_orient_gain_eq_inv := fun e₁ e₂ ht _ _ ↦ by
    exfalso
    have h01 : (0 : Fin 2) = 1 := congrArg Subtype.val ht
    exact absurd h01 (by decide)

/-- Sharpness witness violating Condition (1) of `IsPmTight`: `overcountedBananaPm` fails
`(2, 1)`-tightness (and hence fails minimal rigidity). -/
theorem not_isPmTight_overcountedBanana : ¬ IsPmTight overcountedBananaPm := by
  intro hM
  rw [isPmTight_iff_isWallpaperTight, isWallpaperTight_iff] at hM
  exact Graph.not_isKLSparse_two_one_banana_four hM.1.isKLSparse

/-- Negative witness satisfying $(2, 1)$-tightness and balanced $(2, 3)$-sparsity, yet failing
pure periodicity `(2, 2)`-sparsity: single-vertex loop with pure translation gain `translXPm`. -/
noncomputable def purelyPeriodicLoopPm : Graph.GainGraph Unit Unit pmGroup where
  graph := Graph.bouquet () Set.univ
  orient := { tail _ := ⟨(), by simp⟩, head _ := ⟨(), by simp⟩, isLink _ := by simp }
  gain _ := translXPm
  gain_ne_one_of_isLoop _ _ := translXPm_ne_one
  eq_of_same_orient_gain_eq _ _ _ _ _ := Subtype.ext (Subsingleton.elim _ _)
  eq_of_rev_orient_gain_eq_inv _ _ _ _ _ := Subtype.ext (Subsingleton.elim _ _)

/-- Sharpness witness violating Condition (2) of `IsPmTight` (purely periodic condition) while
satisfying `(2, 1)`-tightness and balanced `(2, 3)`-sparsity. -/
theorem not_isPmTight_purelyPeriodicLoop : ¬ IsPmTight purelyPeriodicLoopPm := by
  rw [isPmTight_iff_isWallpaperTight]
  have hG : purelyPeriodicLoopPm.graph = Graph.bouquet () Set.univ := rfl
  have hV : V(purelyPeriodicLoopPm.graph).ncard = 1 := by rw [hG]; simp
  rw [isWallpaperTight_iff_isSplitTight le_rfl,
    Graph.GainGraph.isSplitTight_iff_of_ncard_vertexSet_eq_one _ _ hV]
  rintro ⟨_, l, -, -, -, hχ⟩
  apply hχ
  change pmSign translXPm = 1
  rw [show translXPm = ⟨pmElem 1 0 1, pmElem_mem_pmGroup 1 0 1⟩ from rfl, pmSign_pmElem]

private def k4Tail (e : Fin 7) : Fin 4 :=
  if e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 6 then 0 else if e = 3 ∨ e = 4 then 1 else 2

private def k4Head (e : Fin 7) : Fin 4 :=
  if e = 0 ∨ e = 6 then 1 else if e = 1 ∨ e = 3 then 2 else 3

private lemma k4Tail_lt_k4Head (e : Fin 7) : k4Tail e < k4Head e := by
  fin_cases e <;> decide

/-- Underlying `K_4` multigraph augmented with one parallel edge `(0, 1)` on `Fin 4` and `Fin 7`. -/
private def k4PlusEdgeGraph : Graph (Fin 4) (Fin 7) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (u = k4Tail e ∧ v = k4Head e) ∨ (u = k4Head e ∧ v = k4Tail e)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)
    (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩
  eq_or_eq_of_isLink_of_isLink := fun e u v x y h₁ h₂ ↦ by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨k4Tail e, k4Head e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Negative witness on `Fin 4` (`|V| = 4`, `|E| = 7`, `(2, 1)`-tight!) containing a `K_4` subgraph
(`6` edges on `4` vertices, `6 > 2 * 4 - 3 = 5`) all of whose edges carry gain `1`, violating the
balanced `(2, 3)`-sparsity condition while satisfying `(2, 1)`-tightness and pure periodicity
on every `(2, 3)`-free subgraph. -/
noncomputable def k4WithExtraEdgePm : Graph.GainGraph (Fin 4) (Fin 7) pmGroup where
  graph := k4PlusEdgeGraph
  orient :=
    { tail := fun e ↦ ⟨k4Tail e.1, trivial⟩
      head := fun e ↦ ⟨k4Head e.1, trivial⟩
      isLink := fun e ↦ Or.inl ⟨rfl, rfl⟩ }
  gain := fun e ↦ if e.1 = 6 then reflPm else 1
  gain_ne_one_of_isLoop := fun e hl ↦
    False.elim ((ne_of_lt (k4Tail_lt_k4Head e.1)) (congrArg Subtype.val hl))
  eq_of_same_orient_gain_eq := fun e₁ e₂ ht hh hg ↦ by
    rcases e₁ with ⟨e₁, _⟩
    rcases e₂ with ⟨e₂, _⟩
    have hte : k4Tail e₁ = k4Tail e₂ := congrArg Subtype.val ht
    have hhe : k4Head e₁ = k4Head e₂ := congrArg Subtype.val hh
    by_cases h61 : e₁ = 6 <;> by_cases h62 : e₂ = 6
    · subst h61; subst h62; rfl
    · exfalso
      have hg' : reflPm = 1 := by simpa [h61, h62] using hg
      exact reflPm_ne_one hg'
    · exfalso
      have hg' : (1 : pmGroup) = reflPm := by simpa [h61, h62] using hg
      exact reflPm_ne_one hg'.symm
    · have he : e₁ = e₂ := by
        fin_cases e₁ <;> fin_cases e₂ <;> first
          | rfl | exact absurd hte (by decide) | exact absurd hhe (by decide) |
            exact absurd h61 (by decide) | exact absurd h62 (by decide)
      subst he; rfl
  eq_of_rev_orient_gain_eq_inv := fun e₁ e₂ ht hh _ ↦ by
    have hte : k4Tail e₁.1 = k4Head e₂.1 := congrArg Subtype.val ht
    have hhe : k4Head e₁.1 = k4Tail e₂.1 := congrArg Subtype.val hh
    have h1 := k4Tail_lt_k4Head e₁.1
    have h2 := k4Tail_lt_k4Head e₂.1
    omega

/-- Sharpness witness violating Condition (3) of `IsPmTight` (balanced `(2, 3)`-sparsity) via an
embedded balanced $K_4$ subgraph (`|E| = 6 > 2 * 4 - 3 = 5`). -/
theorem not_isPmTight_k4WithExtraEdge : ¬ IsPmTight k4WithExtraEdgePm := by
  intro hM
  rw [isPmTight_iff_isWallpaperTight, isWallpaperTight_iff] at hM
  let F : Set (Fin 7) := {0, 1, 2, 3, 4, 5}
  let H : Graph (Fin 4) (Fin 7) := k4PlusEdgeGraph.restrict F
  have hHM : H ≤ k4WithExtraEdgePm.graph := Graph.restrict_le
  have hbal : (k4WithExtraEdgePm.restrictSubgraph hHM).IsBalanced := by
    rw [Graph.GainGraph.isBalanced_iff_exists_potential]
    refine ⟨fun _ ↦ 1, fun e ↦ ?_⟩
    have he_mem : e.1 ∈ F := by
      have hm := e.2
      change e.1 ∈ E(k4PlusEdgeGraph) ∩ F at hm
      exact hm.2
    have hne6 : e.1 ≠ 6 := fun h6 ↦ by
      rw [h6] at he_mem
      simp [F] at he_mem
    change k4WithExtraEdgePm.gain ⟨e.1, hHM.edgeSet_mono e.2⟩ = 1 * 1⁻¹
    simp [k4WithExtraEdgePm, hne6]
  have hE_eq : E(H) = F := by
    change E(k4PlusEdgeGraph) ∩ F = F
    ext e
    simp [k4PlusEdgeGraph]
  have hle := (hM.2.2 hHM hbal).ncard_edgeSet_add_le_of_nonempty ⟨0, by rw [hE_eq]; simp [F]⟩
  have hV_le : V(H).ncard ≤ 4 := by
    calc V(H).ncard
        ≤ (Set.univ : Set (Fin 4)).ncard := ncard_le_ncard (subset_univ _) Set.finite_univ
      _ = 4 := by simp
  have hE_card : E(H).ncard = 6 := by
    rw [hE_eq]
    have hF_eq : F = ({6}ᶜ : Set (Fin 7)) := by
      ext x
      fin_cases x <;> simp [F]
    rw [hF_eq]
    have h1 := ncard_add_ncard_compl ({6} : Set (Fin 7))
    have h2 : ({6} : Set (Fin 7)).ncard = 1 := ncard_singleton 6
    have h3 : Nat.card (Fin 7) = 7 := Nat.card_fin 7
    omega
  omega

end ConcreteWitnesses

end Papers.arxiv_2502_14392


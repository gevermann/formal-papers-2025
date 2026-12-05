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
# Auxiliary Lemmas for Gained Extension Rigidity Preservation

This module collects the algebraic, counting, kernel-extension, and configuration-testing lemmas
used in `Papers.arxiv-2502.14392.Extensions` to prove that gained $0$-extensions, $1$-extensions,
and loop-$1$-extensions preserve minimal orbit rigidity for planar wallpaper subgroups
`H ≤ pmGroup`, together with the loop reflection-sign lemma
`pmSign_gain_loop_eq_neg_one_of_isOrbitIndep`.

## Main declarations

* `finite_edgeSet_of_isOrbitIndep`, `ncard_edgeSet_add_one_eq_of_isOrbitMinimallyRigid`,
  `isOrbitMinimallyRigid_of_exists_config`: rank-nullity and tightness criteria for minimal orbit
  rigidity.
* `deleteVertex_counts`, `exists_extConfig_spec`, `mem_ker_of_deleteVertex_eq`,
  `mem_ker_of_deleteEdge_and_single`, `ker_le_span_horiz_of_ext`, `outward_strain_eq_zero`,
  `outwardGain_ne_of_parallel`: graph-extension and rigidity-kernel transfer helpers.
* `pmSign_gain_loop_eq_neg_one_of_isOrbitIndep`: every loop in an orbit-independent `H`-gain
  multigraph (`H ≤ pmGroup`) has reflection sign `-1`.
* `exists_ptest_collinDet_ne_zero`, `oneExt_same_horiz_aux`: non-collinearity test configuration
  and parallel-triple loop-$1$-extension subcase for gained $1$-extensions.
* `finite_and_nonempty_of_isGainedExtStep`: finiteness and nonemptiness preservation along a single
  gained extension step.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: auxiliary algebraic and geometric lemmas supporting
  Section `\ref{ReflectiveSufficiency}` (`ZeroExt`, `OneExt`, `LoopOneExt`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open EuclideanGeometry Set
open scoped EuclideanGeometry Graph InnerProductSpace

/-! ### Algebraic, counting, and kernel-extension helpers -/

section ExtensionHelpers

/-- Every orbit-independent gain multigraph with a finite vertex set has a finite edge set. -/
lemma finite_edgeSet_of_isOrbitIndep {α β Γ : Type*} [Group Γ]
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

/-- Under the unified wallpaper hypotheses on `H ≤ pmGroup`, a minimally orbit-rigid gain
multigraph on a finite nonempty vertex set satisfies `|E(M)| + 1 = 2 |V(M)|`. -/
lemma ncard_edgeSet_add_one_eq_of_isOrbitMinimallyRigid {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hVne : V(M.graph).Nonempty)
    (hM : IsOrbitMinimallyRigid M H.subtype) :
    E(M.graph).ncard + 1 = 2 * V(M.graph).ncard := by
  have hEfin := finite_edgeSet_of_isOrbitIndep hVfin hM.2
  have _ : Fintype V(M.graph) := hVfin.fintype
  have _ : Fintype E(M.graph) := hEfin.fintype
  obtain ⟨p, hp⟩ := exists_isOrbitGeneric_of_finite_edge M H.subtype hEfin
  have hli := (isOrbitIndep_iff_forall_isOrbitGeneric M H.subtype hEfin).mp hM.2 p hp
  have hsurj := (linearIndependent_affineOrbitRigidityRow_iff_surjective M H.subtype p hEfin).mp hli
  have hrk : orbitRank M H.subtype p = E(M.graph).ncard := by
    rw [orbitRank_def, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one,
      Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have hker : Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap M H.subtype p)) = 1 := by
    rw [isOrbitSymRigid_iff.mp (hM.1 p hp)]
    exact finrank_trivialAffineSymFlexSubmodule_eq_one H hH hdet hT₁ hT₂ hR M hVne p
  have hrn := (affineOrbitRigidityMap M H.subtype p).finrank_range_add_finrank_ker
  rw [← orbitRank_def, hrk, hker, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, finrank_euclideanSpace_fin, Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
    mul_comm] at hrn
  exact hrn

/-- Sufficiency criterion for minimal orbit rigidity: if `M'` satisfies `|E(M')| + 1 = 2 |V(M')|`
and admits a configuration `p'` whose rigidity kernel is contained in the horizontal translation
line, then `M'` is minimally `(H, H.subtype)`-orbit rigid. -/
lemma isOrbitMinimallyRigid_of_exists_config {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M' : Graph.GainGraph α β H}
    (hV'fin : V(M'.graph).Finite) (hE'fin : E(M'.graph).Finite) (hV'ne : V(M'.graph).Nonempty)
    (hcnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard)
    (p' : V(M'.graph) → EuclideanSpace ℝ (Fin 2))
    (hker : ∀ u' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p'),
      u' ∈ Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]}) :
    IsOrbitMinimallyRigid M' H.subtype := by
  have _ : Fintype V(M'.graph) := hV'fin.fintype
  have _ : Fintype E(M'.graph) := hE'fin.fintype
  have _ : Module.Finite ℝ (E(M'.graph) → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ _)
  have htriv_eq := trivialAffineSymFlexSubmodule_eq_span_horiz H hH hdet hT₁ hT₂ hR M' hV'ne p'
  have hsym : IsOrbitSymRigid M' H.subtype p' :=
    le_antisymm (fun u' hu' ↦ htriv_eq ▸ hker u' hu')
      (trivialAffineSymFlexSubmodule_le_ker_affineOrbitRigidityMap M' H.subtype p')
  have hker_dim :
      Module.finrank ℝ (LinearMap.ker (affineOrbitRigidityMap M' H.subtype p')) = 1 := by
    rw [isOrbitSymRigid_iff.mp hsym]
    exact finrank_trivialAffineSymFlexSubmodule_eq_one H hH hdet hT₁ hT₂ hR M' hV'ne p'
  have hrn := (affineOrbitRigidityMap M' H.subtype p').finrank_range_add_finrank_ker
  rw [← orbitRank_def, hker_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, finrank_euclideanSpace_fin, Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
    mul_comm, ← hcnt] at hrn
  have hrk : orbitRank M' H.subtype p' = E(M'.graph).ncard := by omega
  have hE_dim : Module.finrank ℝ (E(M'.graph) → ℝ) = E(M'.graph).ncard := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have hgen : IsOrbitGeneric M' H.subtype p' := fun q ↦
    ((Submodule.finrank_le _).trans_eq hE_dim).trans_eq hrk.symm
  exact ⟨(isOrbitRigid_iff_exists_isOrbitGeneric_of_wallpaper H hH hdet hT₁ hT₂ hR M' hV'fin
      hV'ne).mpr ⟨p', hgen, hsym⟩,
    (isOrbitIndep_iff_orbitRank_eq M' H.subtype hE'fin).mpr ⟨p', hrk⟩⟩

/-- Vertex and edge finiteness and cardinality relations under `M'.deleteVertex v₀ = N`. -/
lemma deleteVertex_counts {α β Γ : Type*} [Group Γ]
    {M' N : Graph.GainGraph α β Γ} {v₀ : α} (hv₀ : v₀ ∈ V(M'.graph))
    (hdel : M'.deleteVertex v₀ = N)
    (hVNfin : V(N.graph).Finite) (hENfin : E(N.graph).Finite)
    (hinc_fin : (M'.graph.incidenceSet v₀).Finite) :
    V(M'.graph).Finite ∧ E(M'.graph).Finite ∧
      V(M'.graph) = insert v₀ V(N.graph) ∧ v₀ ∉ V(N.graph) ∧
      V(M'.graph).ncard = V(N.graph).ncard + 1 ∧
      E(M'.graph).ncard = E(N.graph).ncard + (M'.graph.incidenceSet v₀).ncard := by
  subst hdel
  have hVN_eq : V((M'.deleteVertex v₀).graph) = V(M'.graph) \ {v₀} := by
    rw [M'.deleteVertex_graph, Graph.vertexSet_deleteVerts]
  have hv₀_not : v₀ ∉ V((M'.deleteVertex v₀).graph) := by
    rw [hVN_eq, mem_sdiff, mem_singleton_iff]; exact fun h ↦ h.2 rfl
  have hV_ins : V(M'.graph) = insert v₀ V((M'.deleteVertex v₀).graph) := by
    rw [hVN_eq, insert_sdiff_singleton, insert_eq_of_mem hv₀]
  have hV'fin : V(M'.graph).Finite := hV_ins ▸ hVNfin.insert v₀
  have hE_union : E(M'.graph) = E((M'.deleteVertex v₀).graph) ∪ M'.graph.incidenceSet v₀ := by
    refine Subset.antisymm (fun e he ↦ ?_)
      (union_subset Graph.deleteVerts_le.edgeSet_mono (M'.graph.incidenceSet_subset_edgeSet v₀))
    by_cases hinc : e ∈ M'.graph.incidenceSet v₀
    · exact Or.inr hinc
    · left
      obtain ⟨x, y, hxy⟩ := M'.graph.exists_isLink_of_mem_edgeSet he
      rw [M'.deleteVertex_graph, Graph.edgeSet_deleteVerts, mem_ofPred_eq]
      exact ⟨x, y, hxy,
        fun hx ↦ hinc ((M'.graph.mem_incidenceSet v₀ e).mpr
          ((mem_singleton_iff.mp hx) ▸ hxy.inc_left)),
        fun hy ↦ hinc ((M'.graph.mem_incidenceSet v₀ e).mpr
          ((mem_singleton_iff.mp hy) ▸ hxy.inc_right))⟩
  have hE'fin : E(M'.graph).Finite := hE_union ▸ hENfin.union hinc_fin
  have hVcnt : V(M'.graph).ncard = V((M'.deleteVertex v₀).graph).ncard + 1 :=
    (M'.graph.ncard_vertexSet_deleteVerts_singleton hv₀ hV'fin).symm
  have hEcnt : E(M'.graph).ncard =
      E((M'.deleteVertex v₀).graph).ncard + (M'.graph.incidenceSet v₀).ncard := by
    rw [← M'.graph.incidenceCount_def]
    exact (M'.graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v₀ hE'fin).symm
  exact ⟨hV'fin, hE'fin, hV_ins, hv₀_not, hVcnt, hEcnt⟩

/-- Extend a configuration `p` on `M` to `p'` on `M'` placing the new vertex `v₀` at `x₀`. -/
lemma exists_extConfig_spec {α β Γ : Type*} [Group Γ]
    {M M' : Graph.GainGraph α β Γ} {v₀ : α}
    (hv₀ : v₀ ∈ V(M'.graph)) (hv₀_not : v₀ ∉ V(M.graph))
    (hV_ins : V(M'.graph) = insert v₀ V(M.graph))
    (p : V(M.graph) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (p' : V(M'.graph) → EuclideanSpace ℝ (Fin 2))
      (hsub : ∀ v : V(M.graph), v.1 ∈ V(M'.graph)),
      p' ⟨v₀, hv₀⟩ = x₀ ∧ ∀ v : V(M.graph), p' ⟨v.1, hsub v⟩ = p v := by
  classical
  refine ⟨fun w ↦ if hw : w.1 ∈ V(M.graph) then p ⟨w.1, hw⟩ else x₀,
    fun v ↦ hV_ins ▸ mem_insert_of_mem v₀ v.2, ?_, ?_⟩
  · simp only [hv₀_not, ↓reduceDIte]
  · intro v; simp only [v.2, ↓reduceDIte]

/-- Restrict an element of the rigidity kernel along `M'.deleteVertex v₀ = N`. -/
lemma mem_ker_of_deleteVertex_eq {α β Γ : Type*} [Group Γ]
    {M' N : Graph.GainGraph α β Γ}
    {ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    {v₀ : α} (hdel : M'.deleteVertex v₀ = N)
    {p' u' : V(M'.graph) → EuclideanSpace ℝ (Fin 2)}
    {pN uN : V(N.graph) → EuclideanSpace ℝ (Fin 2)}
    (hsub : ∀ v : V(N.graph), v.1 ∈ V(M'.graph))
    (hp : ∀ v : V(N.graph), p' ⟨v.1, hsub v⟩ = pN v)
    (hu : ∀ v : V(N.graph), u' ⟨v.1, hsub v⟩ = uN v)
    (hu' : u' ∈ LinearMap.ker (affineOrbitRigidityMap M' ι p')) :
    uN ∈ LinearMap.ker (affineOrbitRigidityMap N ι pN) := by
  subst hdel
  rw [LinearMap.mem_ker]
  ext e
  let e' : E(M'.graph) := ⟨e.1, Graph.deleteVerts_le.edgeSet_mono e.2⟩
  have ht : (⟨((M'.deleteVertex v₀).orient.tail e).1,
      hsub ((M'.deleteVertex v₀).orient.tail e)⟩ : V(M'.graph)) = M'.orient.tail e' :=
    Subtype.ext (M'.coe_restrictSubgraph_tail Graph.deleteVerts_le e)
  have hh : (⟨((M'.deleteVertex v₀).orient.head e).1,
      hsub ((M'.deleteVertex v₀).orient.head e)⟩ : V(M'.graph)) = M'.orient.head e' :=
    Subtype.ext (M'.coe_restrictSubgraph_head Graph.deleteVerts_le e)
  have hg' : (M'.deleteVertex v₀).gain e = M'.gain e' :=
    M'.restrictSubgraph_gain Graph.deleteVerts_le e
  rw [Pi.zero_apply, affineOrbitRigidityMap_apply, ← hp, ← hp, ← hu, ← hu, ht, hh, hg',
    ← affineOrbitRigidityMap_apply, LinearMap.mem_ker.mp hu', Pi.zero_apply]

/-- Lift a kernel element of `M.deleteEdge e` together with vanishing strain on `e` to `M`. -/
lemma mem_ker_of_deleteEdge_and_single {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ}
    {ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    {e : E(M.graph)} {p u : V(M.graph) → EuclideanSpace ℝ (Fin 2)}
    (hdel_ker : (fun v : V((M.deleteEdge e.1).graph) ↦
        u ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩) ∈
      LinearMap.ker (affineOrbitRigidityMap (M.deleteEdge e.1) ι
        (fun v ↦ p ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩)))
    (he0 : affineOrbitRigidityMap M ι p u e = 0) :
    u ∈ LinearMap.ker (affineOrbitRigidityMap M ι p) := by
  rw [LinearMap.mem_ker]
  ext f
  by_cases hfe : f = e
  · subst hfe; exact he0
  · have hfN_mem : f.1 ∈ E((M.deleteEdge e.1).graph) := by
      rw [M.deleteEdge_graph, Graph.edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff]
      exact ⟨f.2, Subtype.coe_ne_coe.mpr hfe⟩
    let fN : E((M.deleteEdge e.1).graph) := ⟨f.1, hfN_mem⟩
    have hf0 := congrArg (fun g : E((M.deleteEdge e.1).graph) → ℝ ↦ g fN)
      (LinearMap.mem_ker.mp hdel_ker)
    have ht : (⟨((M.deleteEdge e.1).orient.tail fN).1, Graph.deleteEdges_le.vertexSet_mono
        ((M.deleteEdge e.1).orient.tail fN).2⟩ : V(M.graph)) = M.orient.tail f :=
      Subtype.ext (M.coe_restrictSubgraph_tail Graph.deleteEdges_le fN)
    have hh : (⟨((M.deleteEdge e.1).orient.head fN).1, Graph.deleteEdges_le.vertexSet_mono
        ((M.deleteEdge e.1).orient.head fN).2⟩ : V(M.graph)) = M.orient.head f :=
      Subtype.ext (M.coe_restrictSubgraph_head Graph.deleteEdges_le fN)
    have hg : (M.deleteEdge e.1).gain fN = M.gain f :=
      M.restrictSubgraph_gain Graph.deleteEdges_le fN
    rw [Pi.zero_apply, affineOrbitRigidityMap_apply] at hf0 ⊢
    rwa [ht, hh, hg] at hf0

/-- Kernel reduction for single-vertex extensions: if restricting to `V(M)` maps the kernel into
that of a symmetrically rigid configuration on `M`, and kernel elements vanishing on `V(M)` also
vanish at `v₀`, then every kernel element on `M'` lies in the horizontal translation line. -/
lemma ker_le_span_horiz_of_ext {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M M' : Graph.GainGraph α β H} (hVne : V(M.graph).Nonempty)
    {v₀ : α} (hv₀ : v₀ ∈ V(M'.graph))
    (hV_ins : V(M'.graph) = insert v₀ V(M.graph))
    {p : V(M.graph) → EuclideanSpace ℝ (Fin 2)} (hsymM : IsOrbitSymRigid M H.subtype p)
    {p' : V(M'.graph) → EuclideanSpace ℝ (Fin 2)}
    (hsub : ∀ v : V(M.graph), v.1 ∈ V(M'.graph))
    (hres_ker : ∀ u' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p'),
      (fun v : V(M.graph) ↦ u' ⟨v.1, hsub v⟩) ∈
        LinearMap.ker (affineOrbitRigidityMap M H.subtype p))
    (hzero_v₀ : ∀ u'' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p'),
      (∀ v : V(M.graph), u'' ⟨v.1, hsub v⟩ = 0) → u'' ⟨v₀, hv₀⟩ = 0)
    {u' : V(M'.graph) → EuclideanSpace ℝ (Fin 2)}
    (hu' : u' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p')) :
    u' ∈ Submodule.span ℝ {fun _ ↦ !₂[(1 : ℝ), 0]} := by
  have hres := hres_ker u' hu'
  rw [isOrbitSymRigid_iff.mp hsymM,
    trivialAffineSymFlexSubmodule_eq_span_horiz H hH hdet hT₁ hT₂ hR M hVne p,
    Submodule.mem_span_singleton] at hres
  obtain ⟨c, hc⟩ := hres
  let horiz' : V(M'.graph) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
  have hhoriz_ker : horiz' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p') := by
    apply trivialAffineSymFlexSubmodule_le_ker_affineOrbitRigidityMap M' H.subtype p'
    rw [trivialAffineSymFlexSubmodule_eq_span_horiz H hH hdet hT₁ hT₂ hR M' ⟨v₀, hv₀⟩ p']
    exact Submodule.subset_span (mem_singleton horiz')
  let u'' := u' - c • horiz'
  have hu''_ker : u'' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p') :=
    Submodule.sub_mem _ hu' (Submodule.smul_mem _ c hhoriz_ker)
  have hu''_M : ∀ v : V(M.graph), u'' ⟨v.1, hsub v⟩ = 0 := fun v ↦ by
    have hcv := congrArg (fun f : V(M.graph) → EuclideanSpace ℝ (Fin 2) ↦ f v) hc.symm
    dsimp only [u'', horiz', Pi.sub_apply, Pi.smul_apply] at hcv ⊢
    rw [hcv, sub_self]
  have hu''_v₀ : u'' ⟨v₀, hv₀⟩ = 0 := hzero_v₀ u'' hu''_ker hu''_M
  have hu''_all : u'' = 0 := by
    ext w
    have hw_mem : w.1 ∈ insert v₀ V(M.graph) := hV_ins ▸ w.2
    rcases mem_insert_iff.mp hw_mem with hw₀ | hwM
    · have hw_eq : w = ⟨v₀, hv₀⟩ := Subtype.ext hw₀
      rw [hw_eq, hu''_v₀, Pi.zero_apply]
    · have hw_eq : w = ⟨w.1, hsub ⟨w.1, hwM⟩⟩ := Subtype.ext rfl
      rw [hw_eq, hu''_M ⟨w.1, hwM⟩, Pi.zero_apply]
  rw [sub_eq_zero.mp hu''_all]
  exact Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton horiz'))

/-- Outward strain equation for any non-loop edge `e` incident to `v₀`. -/
lemma outward_strain_eq_zero {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    {M' : Graph.GainGraph α β H} {p' u' : V(M'.graph) → EuclideanSpace ℝ (Fin 2)}
    (hu' : u' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p'))
    {v₀ w : α} (hv₀ : v₀ ∈ V(M'.graph)) (hw : w ∈ V(M'.graph)) (hne : v₀ ≠ w)
    {e : E(M'.graph)} (hlink : M'.graph.IsLink e.1 v₀ w) :
    ⟪p' ⟨v₀, hv₀⟩ - (M'.outwardGain v₀ e).1 (p' ⟨w, hw⟩),
      u' ⟨v₀, hv₀⟩ - isometryLinearPart (M'.outwardGain v₀ e).1 (u' ⟨w, hw⟩)⟫_ℝ = 0 := by
  have he0 := congrArg (fun f : E(M'.graph) → ℝ ↦ f e) (LinearMap.mem_ker.mp hu')
  simp only [Pi.zero_apply, affineOrbitRigidityMap_apply, Subgroup.coe_subtype] at he0
  rcases hlink.isLink_iff.mp (M'.orient.isLink e) with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · have ht' : M'.orient.tail e = ⟨v₀, hv₀⟩ := Subtype.ext ht.symm
    have hh' : M'.orient.head e = ⟨w, hw⟩ := Subtype.ext hh.symm
    rw [M'.outwardGain_of_tail_eq ht.symm, ← ht', ← hh']
    exact he0
  · have ht_ne : (M'.orient.tail e).1 ≠ v₀ := ht ▸ hne.symm
    have ht' : M'.orient.tail e = ⟨w, hw⟩ := Subtype.ext ht.symm
    have hh' : M'.orient.head e = ⟨v₀, hv₀⟩ := Subtype.ext hh.symm
    rw [M'.outwardGain_of_tail_ne ht_ne, Subgroup.coe_inv]
    rw [ht', hh'] at he0
    let L := isometryLinearPart (M'.gain e).1
    have hp_inv : p' ⟨v₀, hv₀⟩ - (M'.gain e).1⁻¹ (p' ⟨w, hw⟩) =
        -L.symm (p' ⟨w, hw⟩ - (M'.gain e).1 (p' ⟨v₀, hv₀⟩)) := by
      rw [← isometryLinearPart_inv_sub, neg_sub]
    have hu_inv : u' ⟨v₀, hv₀⟩ - isometryLinearPart (M'.gain e).1⁻¹ (u' ⟨w, hw⟩) =
        -L.symm (u' ⟨w, hw⟩ - L (u' ⟨v₀, hv₀⟩)) := by
      have hLinv : isometryLinearPart (M'.gain e).1⁻¹ = L.symm := map_inv isometryLinearPart _
      rw [hLinv, map_sub, L.symm_apply_apply, neg_sub]
    rw [hp_inv, hu_inv, inner_neg_left, inner_neg_right, neg_neg, L.symm.inner_map_map]
    exact he0

/-- Distinct parallel edges between `v₀ ≠ w` in a gain multigraph have distinct outward gains. -/
lemma outwardGain_ne_of_parallel {α β Γ : Type*} [Group Γ]
    {M' : Graph.GainGraph α β Γ} {v₀ w : α} (hne_vw : v₀ ≠ w)
    {e₁ e₂ : E(M'.graph)} (hne_e : e₁ ≠ e₂)
    (hlink₁ : M'.graph.IsLink e₁.1 v₀ w) (hlink₂ : M'.graph.IsLink e₂.1 v₀ w) :
    M'.outwardGain v₀ e₁ ≠ M'.outwardGain v₀ e₂ := by
  intro hg
  apply hne_e
  rcases hlink₁.isLink_iff.mp (M'.orient.isLink e₁) with ⟨ht₁, hh₁⟩ | ⟨hh₁, ht₁⟩ <;>
    rcases hlink₂.isLink_iff.mp (M'.orient.isLink e₂) with ⟨ht₂, hh₂⟩ | ⟨hh₂, ht₂⟩
  · rw [M'.outwardGain_of_tail_eq ht₁.symm, M'.outwardGain_of_tail_eq ht₂.symm] at hg
    exact M'.eq_of_same_orient_gain_eq e₁ e₂ (Subtype.ext (ht₁.symm.trans ht₂))
      (Subtype.ext (hh₁.symm.trans hh₂)) hg
  · rw [M'.outwardGain_of_tail_eq ht₁.symm, M'.outwardGain_of_tail_ne (ht₂ ▸ hne_vw.symm)] at hg
    exact M'.eq_of_rev_orient_gain_eq_inv e₁ e₂ (Subtype.ext (ht₁.symm.trans hh₂))
      (Subtype.ext (hh₁.symm.trans ht₂)) hg
  · rw [M'.outwardGain_of_tail_ne (ht₁ ▸ hne_vw.symm), M'.outwardGain_of_tail_eq ht₂.symm] at hg
    exact M'.eq_of_rev_orient_gain_eq_inv e₁ e₂ (Subtype.ext (ht₁.symm.trans hh₂))
      (Subtype.ext (hh₁.symm.trans ht₂)) (inv_eq_iff_eq_inv.mp hg)
  · rw [M'.outwardGain_of_tail_ne (ht₁ ▸ hne_vw.symm),
      M'.outwardGain_of_tail_ne (ht₂ ▸ hne_vw.symm)] at hg
    exact M'.eq_of_same_orient_gain_eq e₁ e₂ (Subtype.ext (ht₁.symm.trans ht₂))
      (Subtype.ext (hh₁.symm.trans hh₂)) (inv_injective hg)

/-- Two planar vectors with non-vanishing determinant annihilating `u` force `u = 0`. -/
lemma eq_zero_of_inner_eq_zero_of_det_ne_zero
    {d₁ d₂ u : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ⟪d₁, u⟫_ℝ = 0) (h₂ : ⟪d₂, u⟫_ℝ = 0)
    (hdet : d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 ≠ 0) : u = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h₁ h₂
  have hu0 : (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) * u 0 = 0 := by
    calc (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) * u 0
        = d₂ 1 * (u 0 * d₁ 0 + u 1 * d₁ 1) - d₁ 1 * (u 0 * d₂ 0 + u 1 * d₂ 1) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  have hu1 : (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) * u 1 = 0 := by
    calc (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) * u 1
        = d₁ 0 * (u 0 * d₂ 0 + u 1 * d₂ 1) - d₂ 0 * (u 0 * d₁ 0 + u 1 * d₁ 1) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  ext i; fin_cases i
  · exact (mul_eq_zero.mp hu0).resolve_left hdet
  · exact (mul_eq_zero.mp hu1).resolve_left hdet

/-- Distinct planar isometries differ at some point of `ℝ²`. -/
lemma exists_pt_distinct_of_ne
    {γ₁ γ₂ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)} (hne : γ₁ ≠ γ₂) :
    ∃ x : EuclideanSpace ℝ (Fin 2), γ₁ x ≠ γ₂ x := by
  by_contra hall
  push Not at hall
  exact hne (IsometryEquiv.ext hall)

private lemma exists_pt_collinDet_ne_zero_of_ne
    {q₁ q₂ : EuclideanSpace ℝ (Fin 2)} (hne : q₁ ≠ q₂)
    (γ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      (q₂ 0 - q₁ 0) * (γ x 1 - q₁ 1) - (q₂ 1 - q₁ 1) * (γ x 0 - q₁ 0) ≠ 0 := by
  let z : EuclideanSpace ℝ (Fin 2) := q₁ + !₂[-(q₂ 1 - q₁ 1), q₂ 0 - q₁ 0]
  refine ⟨γ⁻¹ z, ?_⟩
  have hγz : γ (γ⁻¹ z) = z := by
    change (γ * γ⁻¹) z = z; rw [mul_inv_cancel]; rfl
  rw [hγz]
  have hsq_pos : 0 < (q₂ 0 - q₁ 0) ^ 2 + (q₂ 1 - q₁ 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : q₂ 0 - q₁ 0 = 0 := by nlinarith [sq_nonneg (q₂ 0 - q₁ 0), sq_nonneg (q₂ 1 - q₁ 1)]
    have h1 : q₂ 1 - q₁ 1 = 0 := by nlinarith [sq_nonneg (q₂ 0 - q₁ 0), sq_nonneg (q₂ 1 - q₁ 1)]
    apply hne
    ext i; fin_cases i
    · change q₁ 0 = q₂ 0; linarith
    · change q₁ 1 = q₂ 1; linarith
  have hid : (q₂ 0 - q₁ 0) * (z 1 - q₁ 1) - (q₂ 1 - q₁ 1) * (z 0 - q₁ 0) =
      (q₂ 0 - q₁ 0) ^ 2 + (q₂ 1 - q₁ 1) ^ 2 := by
    simp only [z, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hid]
  exact ne_of_gt hsq_pos

end ExtensionHelpers

/-! ### Loop sign forcing and $1$-extension configuration helpers -/

section OneExtHelpers

/-- Every loop edge in an orbit-independent gain multigraph over `H ≤ pmGroup` must have
reflection sign `-1` (non-trivial reflection/glide component). -/
theorem pmSign_gain_loop_eq_neg_one_of_isOrbitIndep {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) {M : Graph.GainGraph α β H}
    (hind : IsOrbitIndep M H.subtype) {e : E(M.graph)}
    (hloop : M.orient.tail e = M.orient.head e) :
    subgroupReflectionSignHom hH (M.gain e) = -1 := by
  rcases Int.units_eq_one_or (subgroupReflectionSignHom hH (M.gain e)) with h1 | hneg1
  · exfalso
    have hlin : isometryLinearPart (M.gain e).1 = 1 :=
      (mem_ker_subgroupReflectionSignHom_iff hH (M.gain e)).mp (MonoidHom.mem_ker.mpr h1)
    obtain ⟨p, hli⟩ := hind
    refine hli.ne_zero e (LinearMap.ext fun u ↦ ?_)
    simp [affineOrbitRigidityRow_apply, affineOrbitRigidityMap_apply, ← hloop, hlin]
  · exact hneg1

private lemma exists_t_collinDet_ne_zero_of_same_sign_pair
    {as₁ bs₁ as₂ bs₂ ad bd : ℤ} {εs : ℤˣ}
    (hne_pair : pmElem as₁ bs₁ εs ≠ pmElem as₂ bs₂ εs)
    (hnot_all_a : ¬ (as₁ = as₂ ∧ as₂ = ad)) :
    ∃ t : ℝ,
      let qs₁ := pmElem as₁ bs₁ εs !₂[(0 : ℝ), t]
      let qs₂ := pmElem as₂ bs₂ εs !₂[(0 : ℝ), t]
      let qd := pmElem ad bd (-εs) !₂[(0 : ℝ), t]
      (qs₂ 0 - qs₁ 0) * (qd 1 - qs₁ 1) - (qs₂ 1 - qs₁ 1) * (qd 0 - qs₁ 0) ≠ 0 := by
  let D (t : ℝ) : ℝ :=
    let qs₁ := pmElem as₁ bs₁ εs !₂[(0 : ℝ), t]
    let qs₂ := pmElem as₂ bs₂ εs !₂[(0 : ℝ), t]
    let qd := pmElem ad bd (-εs) !₂[(0 : ℝ), t]
    (qs₂ 0 - qs₁ 0) * (qd 1 - qs₁ 1) - (qs₂ 1 - qs₁ 1) * (qd 0 - qs₁ 0)
  have hε_ne : (εs : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or εs with rfl | rfl <;> norm_num
  by_cases ha : as₁ = as₂
  · subst ha
    have hb : bs₁ ≠ bs₂ := fun hb ↦ hne_pair (hb ▸ rfl)
    have had : as₁ ≠ ad := fun had ↦ hnot_all_a ⟨rfl, had⟩
    refine ⟨0, ?_⟩
    change D 0 ≠ 0
    have hD0 : D 0 = -(((bs₂ : ℝ) - bs₁) * ((ad : ℝ) - as₁)) := by
      simp only [D, pmElem_apply_zero, pmElem_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Units.val_neg, Int.cast_neg]
      ring
    rw [hD0, neg_ne_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hb.symm))
      (sub_ne_zero.mpr (by exact_mod_cast had.symm))
  · by_cases hD0 : D 0 ≠ 0
    · exact ⟨0, hD0⟩
    · push Not at hD0
      refine ⟨1, fun hD1 ↦ ?_⟩
      change D 1 = 0 at hD1
      have hdiff : D 1 - D 0 = -2 * (εs : ℝ) * ((as₂ : ℝ) - as₁) := by
        simp only [D, pmElem_apply_zero, pmElem_apply_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_neg, Int.cast_neg]
        ring
      rw [hD1, hD0, sub_self] at hdiff
      have ha_ne : (as₂ : ℝ) - as₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm ha)
      exact mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) ha_ne hdiff.symm

private lemma collinDet_perm_132 {a b c : EuclideanSpace ℝ (Fin 2)} :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
      -((c 0 - a 0) * (b 1 - a 1) - (c 1 - a 1) * (b 0 - a 0)) := by ring

private lemma collinDet_perm_231 {a b c : EuclideanSpace ℝ (Fin 2)} :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
      (c 0 - b 0) * (a 1 - b 1) - (c 1 - b 1) * (a 0 - b 0) := by ring

private lemma collinDet_perm_312 {a b c : EuclideanSpace ℝ (Fin 2)} :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
      (a 0 - c 0) * (b 1 - c 1) - (a 1 - c 1) * (b 0 - c 0) := by ring

/-- Test configuration making the three image points of a gained $1$-extension non-collinear
outside the parallel-triple equal-horizontal regime. -/
lemma exists_ptest_collinDet_ne_zero {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))} (hH : H ≤ pmGroup)
    {M M' : Graph.GainGraph α β H} (hind : IsOrbitIndep M H.subtype)
    {v₀ : α} (hv₀_not : v₀ ∉ V(M.graph))
    {e : E(M.graph)} {e₁ e₂ e₃ : E(M'.graph)} {v₃ : V(M.graph)}
    (he₁₂ : e₁ ≠ e₂) (he₂₃ : e₂ ≠ e₃) (he₁₃ : e₁ ≠ e₃)
    (hlink₁ : M'.graph.IsLink e₁.1 v₀ (M.orient.tail e).1)
    (hlink₂ : M'.graph.IsLink e₂.1 v₀ (M.orient.head e).1)
    (hlink₃ : M'.graph.IsLink e₃.1 v₀ v₃.1)
    (hgain_rel : (M'.outwardGain v₀ e₁)⁻¹ * M'.outwardGain v₀ e₂ = M.gain e)
    (hnot_spec : ¬ (M.orient.tail e = M.orient.head e ∧ M.orient.head e = v₃ ∧
      pmHoriz ⟨(M'.outwardGain v₀ e₁).1, hH (M'.outwardGain v₀ e₁).2⟩ =
        pmHoriz ⟨(M'.outwardGain v₀ e₂).1, hH (M'.outwardGain v₀ e₂).2⟩ ∧
      pmHoriz ⟨(M'.outwardGain v₀ e₂).1, hH (M'.outwardGain v₀ e₂).2⟩ =
        pmHoriz ⟨(M'.outwardGain v₀ e₃).1, hH (M'.outwardGain v₀ e₃).2⟩)) :
    ∃ p_t : V(M.graph) → EuclideanSpace ℝ (Fin 2),
      let q₁ := (M'.outwardGain v₀ e₁).1 (p_t (M.orient.tail e))
      let q₂ := (M'.outwardGain v₀ e₂).1 (p_t (M.orient.head e))
      let q₃ := (M'.outwardGain v₀ e₃).1 (p_t v₃)
      (q₂ 0 - q₁ 0) * (q₃ 1 - q₁ 1) - (q₂ 1 - q₁ 1) * (q₃ 0 - q₁ 0) ≠ 0 := by
  classical
  set v₁ := M.orient.tail e
  set v₂ := M.orient.head e
  set g₁ := M'.outwardGain v₀ e₁
  set g₂ := M'.outwardGain v₀ e₂
  set g₃ := M'.outwardGain v₀ e₃
  by_cases hv₁₂ : v₁ = v₂
  · by_cases hv₂₃ : v₂ = v₃
    · have hnot_a : ¬ (pmHoriz ⟨g₁.1, hH g₁.2⟩ = pmHoriz ⟨g₂.1, hH g₂.2⟩ ∧
          pmHoriz ⟨g₂.1, hH g₂.2⟩ = pmHoriz ⟨g₃.1, hH g₃.2⟩) := fun ha ↦
        hnot_spec ⟨hv₁₂, hv₂₃, ha.1, ha.2⟩
      have hne_v : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
      have hlink₂' : M'.graph.IsLink e₂.1 v₀ v₁.1 := hv₁₂ ▸ hlink₂
      have hlink₃' : M'.graph.IsLink e₃.1 v₀ v₁.1 := (hv₁₂.trans hv₂₃) ▸ hlink₃
      have hg₁₃_ne : g₁.1 ≠ g₃.1 :=
        Subtype.coe_ne_coe.mpr (outwardGain_ne_of_parallel hne_v he₁₃ hlink₁ hlink₃')
      have hg₂₃_ne : g₂.1 ≠ g₃.1 :=
        Subtype.coe_ne_coe.mpr (outwardGain_ne_of_parallel hne_v he₂₃ hlink₂' hlink₃')
      have hχ_loop := pmSign_gain_loop_eq_neg_one_of_isOrbitIndep hH hind hv₁₂
      rw [← hgain_rel, map_mul, map_inv] at hχ_loop
      let p₁ : pmGroup := ⟨g₁.1, hH g₁.2⟩
      let p₂ : pmGroup := ⟨g₂.1, hH g₂.2⟩
      let p₃ : pmGroup := ⟨g₃.1, hH g₃.2⟩
      have hε₁₂ : pmSign p₁ ≠ pmSign p₂ := fun heq ↦ by
        change (pmSign p₁)⁻¹ * pmSign p₂ = -1 at hχ_loop
        rw [heq, inv_mul_cancel] at hχ_loop
        exact absurd hχ_loop (by decide)
      have hε_cases : (pmSign p₃ = pmSign p₁ ∧ pmSign p₂ = -pmSign p₁) ∨
          (pmSign p₃ = pmSign p₂ ∧ pmSign p₁ = -pmSign p₂) := by
        rcases Int.units_eq_one_or (pmSign p₁) with h1 | h1 <;>
          rcases Int.units_eq_one_or (pmSign p₂) with h2 | h2 <;>
          rcases Int.units_eq_one_or (pmSign p₃) with h3 | h3 <;>
          first | exact absurd (h1.trans h2.symm) hε₁₂ | (simp only [h1, h2, h3]; decide)
      rcases hε_cases with ⟨h31, h21⟩ | ⟨h32, h12⟩
      · have hg₁ : g₁.1 = pmElem (pmHoriz p₁) (pmVert p₁) (pmSign p₁) := pmGroup_eq_pmElem p₁
        have hg₃ : g₃.1 = pmElem (pmHoriz p₃) (pmVert p₃) (pmSign p₁) := by
          simpa only [h31] using pmGroup_eq_pmElem p₃
        have hg₂ : g₂.1 = pmElem (pmHoriz p₂) (pmVert p₂) (-pmSign p₁) := by
          simpa only [h21] using pmGroup_eq_pmElem p₂
        obtain ⟨t, ht⟩ := exists_t_collinDet_ne_zero_of_same_sign_pair
          (hg₁ ▸ hg₃ ▸ hg₁₃_ne)
          (fun ⟨ha13, ha32⟩ ↦ hnot_a ⟨ha13.trans ha32, ha32.symm⟩)
        refine ⟨fun _ ↦ !₂[(0 : ℝ), t], ?_⟩
        dsimp only
        rw [collinDet_perm_132, neg_ne_zero, hg₁, hg₃, hg₂]
        exact ht
      · have hg₂ : g₂.1 = pmElem (pmHoriz p₂) (pmVert p₂) (pmSign p₂) := pmGroup_eq_pmElem p₂
        have hg₃ : g₃.1 = pmElem (pmHoriz p₃) (pmVert p₃) (pmSign p₂) := by
          simpa only [h32] using pmGroup_eq_pmElem p₃
        have hg₁ : g₁.1 = pmElem (pmHoriz p₁) (pmVert p₁) (-pmSign p₂) := by
          simpa only [h12] using pmGroup_eq_pmElem p₁
        obtain ⟨t, ht⟩ := exists_t_collinDet_ne_zero_of_same_sign_pair
          (hg₂ ▸ hg₃ ▸ hg₂₃_ne)
          (fun ⟨ha23, ha31⟩ ↦ hnot_a ⟨(ha23.trans ha31).symm, ha23⟩)
        refine ⟨fun _ ↦ !₂[(0 : ℝ), t], ?_⟩
        dsimp only
        rw [collinDet_perm_231, hg₂, hg₃, hg₁]
        exact ht
    · have hne_v : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
      have hg₁₂_ne : g₁.1 ≠ g₂.1 :=
        Subtype.coe_ne_coe.mpr (outwardGain_ne_of_parallel hne_v he₁₂ hlink₁ (hv₁₂ ▸ hlink₂))
      obtain ⟨x₁, hx₁⟩ := exists_pt_distinct_of_ne hg₁₂_ne
      obtain ⟨x₃, hx₃⟩ := exists_pt_collinDet_ne_zero_of_ne hx₁ g₃.1
      have hv₃₁ : v₃ ≠ v₁ := fun h ↦ hv₂₃ (hv₁₂.symm.trans h.symm)
      refine ⟨fun v ↦ if v = v₁ then x₁ else x₃, ?_⟩
      dsimp only
      simpa only [← hv₁₂, ↓reduceIte, hv₃₁] using hx₃
  · by_cases hv₃₁ : v₃ = v₁
    · have hne_v : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
      have hg₃₁_ne : g₃.1 ≠ g₁.1 :=
        Subtype.coe_ne_coe.mpr (outwardGain_ne_of_parallel hne_v he₁₃.symm (hv₃₁ ▸ hlink₃) hlink₁)
      obtain ⟨x₁, hx₁⟩ := exists_pt_distinct_of_ne hg₃₁_ne
      obtain ⟨x₂, hx₂⟩ := exists_pt_collinDet_ne_zero_of_ne hx₁ g₂.1
      refine ⟨fun v ↦ if v = v₁ then x₁ else x₂, ?_⟩
      dsimp only
      rw [collinDet_perm_312]
      simpa only [hv₃₁, ↓reduceIte, Ne.symm hv₁₂] using hx₂
    · by_cases hv₃₂ : v₃ = v₂
      · have hne_v : v₀ ≠ v₂.1 := fun h ↦ hv₀_not (h ▸ v₂.2)
        have hg₂₃_ne : g₂.1 ≠ g₃.1 :=
          Subtype.coe_ne_coe.mpr (outwardGain_ne_of_parallel hne_v he₂₃ hlink₂ (hv₃₂ ▸ hlink₃))
        obtain ⟨x₂, hx₂⟩ := exists_pt_distinct_of_ne hg₂₃_ne
        obtain ⟨x₁, hx₁⟩ := exists_pt_collinDet_ne_zero_of_ne hx₂ g₁.1
        refine ⟨fun v ↦ if v = v₁ then x₁ else x₂, ?_⟩
        dsimp only
        rw [collinDet_perm_231]
        simpa only [hv₃₂, ↓reduceIte, Ne.symm hv₁₂] using hx₁
      · refine ⟨fun v ↦ if v = v₁ then g₁.1⁻¹ 0
            else if v = v₂ then g₂.1⁻¹ !₂[(1 : ℝ), 0]
            else g₃.1⁻¹ !₂[(0 : ℝ), 1], ?_⟩
        have hinv₁ : g₁.1 (g₁.1⁻¹ 0) = 0 := by
          change (g₁.1 * g₁.1⁻¹) 0 = 0; rw [mul_inv_cancel]; rfl
        have hinv₂ : g₂.1 (g₂.1⁻¹ !₂[(1 : ℝ), 0]) = !₂[(1 : ℝ), 0] := by
          change (g₂.1 * g₂.1⁻¹) _ = _; rw [mul_inv_cancel]; rfl
        have hinv₃ : g₃.1 (g₃.1⁻¹ !₂[(0 : ℝ), 1]) = !₂[(0 : ℝ), 1] := by
          change (g₃.1 * g₃.1⁻¹) _ = _; rw [mul_inv_cancel]; rfl
        dsimp only
        simp only [↓reduceIte, Ne.symm hv₁₂, hv₃₁, hv₃₂, hinv₁, hinv₂, hinv₃,
          PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num

/-- Parallel-triple equal-horizontal subcase of a gained $1$-extension removing a loop `e`. -/
lemma oneExt_same_horiz_aux {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (hH : H ≤ pmGroup) {t₁₀ t₁₁ t₂₀ t₂₁ r₀ r₁ : ℤ}
    (hdet : t₁₀ * t₂₁ - t₂₀ * t₁₁ ≠ 0)
    (hT₁ : pmElem t₁₀ t₁₁ 1 ∈ H) (hT₂ : pmElem t₂₀ t₂₁ 1 ∈ H)
    (hR : pmElem r₀ r₁ (-1) ∈ H)
    {M M' : Graph.GainGraph α β H} (hVfin : V(M.graph).Finite) (hEfin : E(M.graph).Finite)
    (hVne : V(M.graph).Nonempty) (hM : IsOrbitMinimallyRigid M H.subtype)
    {v₀ : α} (hv₀ : v₀ ∈ V(M'.graph)) (hv₀_not : v₀ ∉ V(M.graph))
    (hV'fin : V(M'.graph).Finite) (hE'fin : E(M'.graph).Finite)
    (hV_ins : V(M'.graph) = insert v₀ V(M.graph))
    (hM'cnt : E(M'.graph).ncard + 1 = 2 * V(M'.graph).ncard)
    {e : E(M.graph)} (hloop : M.orient.tail e = M.orient.head e)
    (hdel : M'.deleteVertex v₀ = M.deleteEdge e.1)
    {es₁ es₂ ed : E(M'.graph)} (hes_ne : es₁ ≠ es₂)
    (hlinks₁ : M'.graph.IsLink es₁.1 v₀ (M.orient.tail e).1)
    (hlinks₂ : M'.graph.IsLink es₂.1 v₀ (M.orient.tail e).1)
    (hlinkd : M'.graph.IsLink ed.1 v₀ (M.orient.tail e).1)
    {a bs₁ bs₂ bd : ℤ} {εs : ℤˣ}
    (hgs₁ : (M'.outwardGain v₀ es₁).1 = pmElem a bs₁ εs)
    (hgs₂ : (M'.outwardGain v₀ es₂).1 = pmElem a bs₂ εs)
    (hgd : (M'.outwardGain v₀ ed).1 = pmElem a bd (-εs)) :
    IsOrbitMinimallyRigid M' H.subtype := by
  let v₁ := M.orient.tail e
  have hne_v : v₀ ≠ v₁.1 := fun h ↦ hv₀_not (h ▸ v₁.2)
  have hbs_ne : bs₁ ≠ bs₂ := fun hb ↦
    Subtype.coe_ne_coe.mpr (outwardGain_ne_of_parallel hne_v hes_ne hlinks₁ hlinks₂)
      (hgs₁.trans (hb ▸ hgs₂.symm))
  have hε_ne : (εs : ℝ) ≠ 0 := by rcases Int.units_eq_one_or εs with rfl | rfl <;> norm_num
  let P : MvPolynomial (V(M.graph) × Fin 2) ℝ :=
    MvPolynomial.C (2 * (εs : ℝ)) * MvPolynomial.X (v₁, 1) + MvPolynomial.C ((bs₁ : ℝ) - bd)
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    let p_t : V(M.graph) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ !₂[(0 : ℝ), -((bs₁ : ℝ) - bd) / (2 * (εs : ℝ)) + 1]
    have hev : MvPolynomial.eval (configToCoord p_t) P = 0 := by rw [hP0, map_zero]
    simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, configToCoord_apply,
      p_t, Matrix.cons_val_one, Matrix.cons_val_zero] at hev
    have htwo_ne : 2 * (εs : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hε_ne
    have hsimp : 2 * (εs : ℝ) * (-((bs₁ : ℝ) - bd) / (2 * (εs : ℝ)) + 1) + ((bs₁ : ℝ) - bd) =
        2 * (εs : ℝ) := by field_simp [htwo_ne]; ring
    exact htwo_ne (hsimp ▸ hev)
  obtain ⟨p, hp_gen, hp_poly⟩ :=
    exists_isOrbitGeneric_and_mvPoly_ne_zero M H.subtype hVfin hEfin hP_ne
  simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    configToCoord_apply] at hp_poly
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[p v₁ 0 + (a : ℝ) + 1, (εs : ℝ) * p v₁ 1 + bs₁]
  obtain ⟨p', hsub, hp'_v₀, hp'_M⟩ := exists_extConfig_spec hv₀ hv₀_not hV_ins p x₀
  have hcoords : ∀ u' ∈ LinearMap.ker (affineOrbitRigidityMap M' H.subtype p'),
      u' ⟨v₀, hv₀⟩ 0 = u' ⟨v₁.1, hsub v₁⟩ 0 ∧ u' ⟨v₀, hv₀⟩ 1 = 0 ∧ u' ⟨v₁.1, hsub v₁⟩ 1 = 0 := by
    intro u' hu'
    have hs₁ := outward_strain_eq_zero hu' hv₀ (hsub v₁) hne_v hlinks₁
    have hs₂ := outward_strain_eq_zero hu' hv₀ (hsub v₁) hne_v hlinks₂
    have hsd := outward_strain_eq_zero hu' hv₀ (hsub v₁) hne_v hlinkd
    rw [hp'_v₀, hp'_M v₁, hgs₁, isometryLinearPart_pmElem_apply] at hs₁
    rw [hp'_v₀, hp'_M v₁, hgs₂, isometryLinearPart_pmElem_apply] at hs₂
    rw [hp'_v₀, hp'_M v₁, hgd, isometryLinearPart_pmElem_apply] at hsd
    simp only [x₀, pmElem_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, Units.val_neg,
      Int.cast_neg] at hs₁ hs₂ hsd
    have h0eq : u' ⟨v₀, hv₀⟩ 0 = u' ⟨v₁.1, hsub v₁⟩ 0 := by linarith
    have hbs_sub : (bs₁ : ℝ) - bs₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbs_ne)
    have h1rel_mul : ((bs₁ : ℝ) - bs₂) * (u' ⟨v₀, hv₀⟩ 1 - (εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1) =
        0 := by
      calc ((bs₁ : ℝ) - bs₂) * (u' ⟨v₀, hv₀⟩ 1 - (εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1)
          = (u' ⟨v₁.1, hsub v₁⟩ 0 - u' ⟨v₁.1, hsub v₁⟩ 0) * (p v₁ 0 + a + 1 - (p v₁ 0 + a)) +
              (u' ⟨v₀, hv₀⟩ 1 - (εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1) *
                ((εs : ℝ) * p v₁ 1 + bs₁ - ((εs : ℝ) * p v₁ 1 + bs₂)) := by ring
        _ = 0 := by simpa only [h0eq] using hs₂
    have h1rel : u' ⟨v₀, hv₀⟩ 1 = (εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1rel_mul).resolve_left hbs_sub)
    have hd_mul : (2 * (εs : ℝ) * p v₁ 1 + ((bs₁ : ℝ) - bd)) *
        (2 * (εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1) = 0 := by
      rw [h0eq, h1rel] at hsd
      calc (2 * (εs : ℝ) * p v₁ 1 + ((bs₁ : ℝ) - bd)) * (2 * (εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1)
          = (u' ⟨v₁.1, hsub v₁⟩ 0 - u' ⟨v₁.1, hsub v₁⟩ 0) * (p v₁ 0 + a + 1 - (p v₁ 0 + a)) +
              ((εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1 - -(εs : ℝ) * u' ⟨v₁.1, hsub v₁⟩ 1) *
                ((εs : ℝ) * p v₁ 1 + bs₁ - (-(εs : ℝ) * p v₁ 1 + bd)) := by ring
        _ = 0 := hsd
    have hu₁1_mul := (mul_eq_zero.mp hd_mul).resolve_left hp_poly
    have hu₁1 : u' ⟨v₁.1, hsub v₁⟩ 1 = 0 :=
      (mul_eq_zero.mp hu₁1_mul).resolve_left (mul_ne_zero (by norm_num) hε_ne)
    exact ⟨h0eq, by rw [h1rel, hu₁1, mul_zero], hu₁1⟩
  refine isOrbitMinimallyRigid_of_exists_config H hH hdet hT₁ hT₂ hR hV'fin hE'fin ⟨v₀, hv₀⟩
    hM'cnt p' fun u' hu' ↦ ?_
  refine ker_le_span_horiz_of_ext H hH hdet hT₁ hT₂ hR hVne hv₀ hV_ins (hM.1 p hp_gen) hsub
    (fun w hw ↦ ?_) (fun u'' hu''_ker hu''_M ↦ ?_) hu'
  · obtain ⟨_, _, hw₁1⟩ := hcoords w hw
    have hsubN : ∀ v : V((M.deleteEdge e.1).graph), v.1 ∈ V(M'.graph) := fun v ↦
      hsub ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩
    have hwN := mem_ker_of_deleteVertex_eq hdel hsubN
      (pN := fun v ↦ p ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩)
      (uN := fun v ↦ w ⟨v.1, hsubN v⟩)
      (fun v ↦ hp'_M ⟨v.1, Graph.deleteEdges_le.vertexSet_mono v.2⟩) (fun _ ↦ rfl) hw
    refine mem_ker_of_deleteEdge_and_single hwN ?_
    have hχ_e := pmSign_gain_loop_eq_neg_one_of_isOrbitIndep hH hM.2 hloop
    let ge_pm : pmGroup := ⟨(M.gain e).1, hH (M.gain e).2⟩
    have hsign_e : pmSign ge_pm = -1 := hχ_e
    have hge_eq : (M.gain e).1 = pmElem (pmHoriz ge_pm) (pmVert ge_pm) (-1) := by
      simpa only [hsign_e] using pmGroup_eq_pmElem ge_pm
    rw [affineOrbitRigidityMap_apply, Subgroup.coe_subtype, ← hloop, hge_eq,
      isometryLinearPart_pmElem_apply]
    have hvel0 : w ⟨v₁.1, hsub v₁⟩ -
        !₂[w ⟨v₁.1, hsub v₁⟩ 0, ((-1 : ℤˣ) : ℝ) * w ⟨v₁.1, hsub v₁⟩ 1] = 0 := by
      ext i; fin_cases i <;> simp [hw₁1]
    change ⟪_, w ⟨v₁.1, hsub v₁⟩ -
      !₂[w ⟨v₁.1, hsub v₁⟩ 0, ((-1 : ℤˣ) : ℝ) * w ⟨v₁.1, hsub v₁⟩ 1]⟫_ℝ = 0
    rw [hvel0, inner_zero_right]
  · obtain ⟨hu''0, hu''1, _⟩ := hcoords u'' hu''_ker
    rw [hu''_M v₁, PiLp.zero_apply] at hu''0
    ext i; fin_cases i
    · exact hu''0
    · exact hu''1

/-- Any gained extension step preserves finiteness and nonemptiness of the vertex set. -/
lemma finite_and_nonempty_of_isGainedExtStep {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} (hVfin : V(M.graph).Finite)
    (hstep : IsGainedExtStep χ M M') :
    V(M'.graph).Finite ∧ V(M'.graph).Nonempty := by
  rcases isGainedExtStep_iff.mp hstep with h0 | h1 | hl1
  · obtain ⟨v₀, h0'⟩ := isGainedZeroExt_iff.mp h0
    obtain ⟨hv₀, _, hdel, _⟩ := isGainedZeroExtAt_iff.mp h0'
    have hVeq : V(M.graph) = V(M'.graph) \ {v₀} := by
      rw [← hdel, M'.deleteVertex_graph, Graph.vertexSet_deleteVerts]
    have hV_ins : V(M'.graph) = insert v₀ V(M.graph) := by
      rw [hVeq, insert_sdiff_singleton, insert_eq_of_mem hv₀]
    exact ⟨hV_ins ▸ hVfin.insert v₀, ⟨v₀, hv₀⟩⟩
  · obtain ⟨v₀, h1'⟩ := isGainedOneExt_iff.mp h1
    obtain ⟨hv₀, _, e, _, _, _, _, _, _, _, hdel, _⟩ := isGainedOneExtAt_iff.mp h1'
    have hVeq : V(M.graph) = V(M'.graph) \ {v₀} := by
      have hdelV : V((M.deleteEdge e.1).graph) = V(M.graph) := by
        rw [M.deleteEdge_graph, Graph.vertexSet_deleteEdges]
      rw [← hdelV, ← hdel, M'.deleteVertex_graph, Graph.vertexSet_deleteVerts]
    have hV_ins : V(M'.graph) = insert v₀ V(M.graph) := by
      rw [hVeq, insert_sdiff_singleton, insert_eq_of_mem hv₀]
    exact ⟨hV_ins ▸ hVfin.insert v₀, ⟨v₀, hv₀⟩⟩
  · obtain ⟨v₀, hl1'⟩ := isGainedLoopOneExtWith_iff.mp hl1
    obtain ⟨hv₀, _, hdel, _⟩ := isGainedLoopOneExtAtWith_iff.mp hl1'
    have hVeq : V(M.graph) = V(M'.graph) \ {v₀} := by
      rw [← hdel, M'.deleteVertex_graph, Graph.vertexSet_deleteVerts]
    have hV_ins : V(M'.graph) = insert v₀ V(M.graph) := by
      rw [hVeq, insert_sdiff_singleton, insert_eq_of_mem hv₀]
    exact ⟨hV_ins ▸ hVfin.insert v₀, ⟨v₀, hv₀⟩⟩

end OneExtHelpers

end Papers.arxiv_2502_14392

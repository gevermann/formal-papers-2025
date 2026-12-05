module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20978.Reconstruction

/-!
# Induced Component Subgraphs and Order Comparison

This module formalizes the induced component subgraph embedding (`lem:subgraphs`: `lem_subgraphs`),
the rainbow-star lemma (`lem:rainbow-star`: `exists_rainbow_vertex_of_chromaticNumber_eq`), the
order comparison bound (`lem:subgraphs:order-comparison`:
`card_add_chromaticNumber_le_of_recoloringGraph_iso`), and the equal-order non-isomorphism
corollary (`cor:equal-number-of-vertices`: `not_iso_recoloringGraph_of_card_eq`) from Shamil
Asgarli, Sara Krehbiel, and Howard W. Levinson, "Coloring graphs as complete graph invariants"
(`arXiv:2504.20978`), together with exact free-color and single-vertex recoloring transport along
`G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### Part 4: Subgraph Embedding, Common Free Colors, and Order Comparison -/

section SubgraphsAndOrderComparison

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {k χ' : ℕ}

/-- Canonical isomorphism from `G` to `reconstructedGraphAt (G'.recoloringGraph (Fin χ')) (iso α)`
for a link `k`-coloring `α` of `G` when `G.chromaticNumber < k`. -/
noncomputable def reconstructedCliqueIso (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    G ≃g reconstructedGraphAt (G'.recoloringGraph (Fin χ')) (iso α) :=
  (reconstructedGraphAt_iso_of_isLinkColoring hk hα).symm.trans (reconstructedGraphAtIso iso α)

@[simp]
theorem reconstructedCliqueIso_apply (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (v : V) :
    reconstructedCliqueIso hk iso hα v =
      neighborCliqueEquiv iso α ((reconstructedGraphAt_iso_of_isLinkColoring hk hα).symm v) := by
  dsimp only [reconstructedCliqueIso]
  exact reconstructedGraphAtIso_apply iso α _

/-- Canonical vertex embedding `V ↪ W` induced by matching neighborhood cliques around a link
`k`-coloring `α` with recolorable vertices of `G'` at `iso α`. -/
noncomputable def subgraphEmbed (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) : V ↪ W where
  toFun v := (neighborCliqueEquivFreeColors G' χ' (iso α) (reconstructedCliqueIso hk iso hα v)).1
  inj' u v heq := by
    apply (reconstructedCliqueIso hk iso hα).injective
    exact (neighborCliqueEquivFreeColors G' χ' (iso α)).injective (Subtype.ext heq)

@[simp]
theorem subgraphEmbed_apply (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (v : V) :
    subgraphEmbed hk iso hα v =
      (neighborCliqueEquivFreeColors G' χ' (iso α) (reconstructedCliqueIso hk iso hα v)).1 := by
  rfl

theorem freeColors_nonempty_of_subgraphEmbed (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (v : V) :
    (freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v)).Nonempty := by
  rw [subgraphEmbed_apply]
  exact (neighborCliqueEquivFreeColors G' χ' (iso α) (reconstructedCliqueIso hk iso hα v)).2

theorem subgraphEmbed_mem_range_iff (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (w : W) :
    w ∈ Set.range (subgraphEmbed hk iso hα) ↔ (freeColors G' χ' (iso α) w).Nonempty := by
  constructor
  · rintro ⟨v, rfl⟩
    exact freeColors_nonempty_of_subgraphEmbed hk iso hα v
  · intro hw
    let j := (neighborCliqueEquivFreeColors G' χ' (iso α)).symm ⟨w, hw⟩
    refine ⟨(reconstructedCliqueIso hk iso hα).symm j, ?_⟩
    rw [subgraphEmbed_apply, RelIso.apply_symm_apply]
    exact congrArg Subtype.val ((neighborCliqueEquivFreeColors G' χ' (iso α)).apply_symm_apply _)

private lemma diffVertex_eq_of_ne_local {U : Type*} {H : SimpleGraph U} {m : ℕ}
    {α β : H.Coloring (Fin m)} (hβ : β ∈ (H.recoloringGraph (Fin m)).neighborSet α)
    {v : U} (hv : α v ≠ β v) :
    diffVertex hβ = v := by
  rw [diffVertex_def]
  exact ((recoloringGraph_adj_iff_existsUnique.mp hβ).choose_spec.2 v hv).symm

private lemma diffVertex_ne_local {U : Type*} {H : SimpleGraph U} {m : ℕ}
    {α β : H.Coloring (Fin m)} (hβ : β ∈ (H.recoloringGraph (Fin m)).neighborSet α) :
    α (diffVertex hβ) ≠ β (diffVertex hβ) := by
  rw [diffVertex_def]
  exact (recoloringGraph_adj_iff_existsUnique.mp hβ).choose_spec.1

private lemma diffVertex_unique_local {U : Type*} {H : SimpleGraph U} {m : ℕ}
    {α β : H.Coloring (Fin m)} (hβ : β ∈ (H.recoloringGraph (Fin m)).neighborSet α)
    {w : U} (hw : w ≠ diffVertex hβ) :
    β w = α w := by
  rw [diffVertex_def] at hw
  by_contra hne
  exact hw ((recoloringGraph_adj_iff_existsUnique.mp hβ).choose_spec.2 w (Ne.symm hne))

private lemma diffVertex_recolorVertex_local {U : Type*} {H : SimpleGraph U} {m : ℕ}
    {α : H.Coloring (Fin m)} {v : U} {c : Fin m} (hc : c ∈ freeColors H m α v) :
    diffVertex (recolorVertex_mem_neighborSet hc) = v := by
  refine diffVertex_eq_of_ne_local (recolorVertex_mem_neighborSet hc) ?_
  rw [Coloring.recolorVertex_self]
  exact (mem_freeColors.mp hc).1.symm

private lemma diffVertex_congr {U : Type*} {H : SimpleGraph U} {m : ℕ}
    {α β₁ β₂ : H.Coloring (Fin m)}
    (h₁ : β₁ ∈ (H.recoloringGraph (Fin m)).neighborSet α)
    (h₂ : β₂ ∈ (H.recoloringGraph (Fin m)).neighborSet α) (heq : β₁ = β₂) :
    diffVertex h₁ = diffVertex h₂ := by
  subst heq
  rfl

theorem iso_recolorVertex_mem_neighborSet
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} {v : V} {c : Fin k} (hc : c ∈ freeColors G k α v) :
    iso (α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm)) ∈
      (G'.recoloringGraph (Fin χ')).neighborSet (iso α) :=
  iso.apply_mem_neighborSet_iff.mpr (recolorVertex_mem_neighborSet hc)

theorem diffVertex_iso_recolorVertex (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {v : V} {c : Fin k}
    (hc : c ∈ freeColors G k α v)
    (hmem : iso (α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm)) ∈
      (G'.recoloringGraph (Fin χ')).neighborSet (iso α)) :
    diffVertex hmem = subgraphEmbed hk iso hα v := by
  let i₀ := (reconstructedGraphAt_iso_of_isLinkColoring hk hα).symm v
  let x : (G.recoloringGraph (Fin k)).neighborSet α :=
    ⟨α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm),
     recolorVertex_mem_neighborSet hc⟩
  have hdiff_x : diffVertex x.2 = (neighborCliqueEquivFreeColors G k α i₀).1 := by
    rw [diffVertex_recolorVertex_local hc, reconstructedGraphAt_iso_of_isLinkColoring_symm_apply]
  have hx_mem : x ∈ i₀ := mem_neighborClique_iff_diffVertex.mpr hdiff_x
  have hmk : ((G.recoloringGraph (Fin k)).induce _).connectedComponentMk x = i₀ := hx_mem
  have hy_mem : neighborSetIso iso α x ∈ reconstructedCliqueIso hk iso hα v := by
    change neighborSetIso iso α x ∈ (reconstructedCliqueIso hk iso hα v).supp
    dsimp only [i₀] at hmk
    rw [reconstructedCliqueIso_apply, ← hmk, neighborCliqueEquiv_mk]
    exact ConnectedComponent.connectedComponentMk_mem
  have hdiff_y := mem_neighborClique_iff_diffVertex.mp hy_mem
  rw [subgraphEmbed_apply]
  exact (diffVertex_congr hmem (neighborSetIso iso α x).2
    (neighborSetIso_apply_val iso α x).symm).trans hdiff_y

/-- Bijection between `freeColors G k α v` and
`freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v)` induced by `iso` on the neighborhood
cliques around `α` and `iso α`. -/
noncomputable def freeColorEquivOfIso (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (v : V) :
    freeColors G k α v ≃ freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v) :=
  let i₀ := (reconstructedGraphAt_iso_of_isLinkColoring hk hα).symm v
  let hi₀ : (neighborCliqueEquivFreeColors G k α i₀).1 = v :=
    reconstructedGraphAt_iso_of_isLinkColoring_symm_apply hk hα v
  let j₀ := reconstructedCliqueIso hk iso hα v
  let hj₀ : neighborCliqueEquiv iso α i₀ = j₀ := (reconstructedCliqueIso_apply hk iso hα v).symm
  let hw : (neighborCliqueEquivFreeColors G' χ' (iso α) j₀).1 = subgraphEmbed hk iso hα v :=
    (subgraphEmbed_apply hk iso hα v).symm
  ((Equiv.subtypeEquivRight (fun c ↦ by rw [hi₀])).trans
    (cliqueColorEquiv G k α i₀).symm).trans
    (((neighborCliqueSuppEquiv iso α i₀).trans
      (Equiv.subtypeEquivRight (fun y ↦ by rw [hj₀]))).trans
      ((cliqueColorEquiv G' χ' (iso α) j₀).trans
        (Equiv.subtypeEquivRight (fun c' ↦ by rw [hw]))))

theorem iso_recolorVertex_eq (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {v : V} {c : Fin k}
    (hc : c ∈ freeColors G k α v) :
    iso (α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm)) =
      (iso α).recolorVertex (subgraphEmbed hk iso hα v)
        (freeColorEquivOfIso hk iso hα v ⟨c, hc⟩).1
        (fun u huv ↦ (mem_freeColors.mp
          (freeColorEquivOfIso hk iso hα v ⟨c, hc⟩).2).2 u huv.symm) := by
  classical
  let β := α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm)
  let hmem : iso β ∈ (G'.recoloringGraph (Fin χ')).neighborSet (iso α) :=
    iso_recolorVertex_mem_neighborSet iso hc
  have hdiff : diffVertex hmem = subgraphEmbed hk iso hα v :=
    diffVertex_iso_recolorVertex hk iso hα hc hmem
  let i₀ := (reconstructedGraphAt_iso_of_isLinkColoring hk hα).symm v
  let hi₀ : (neighborCliqueEquivFreeColors G k α i₀).1 = v :=
    reconstructedGraphAt_iso_of_isLinkColoring_symm_apply hk hα v
  let x : ↥i₀ := (cliqueColorEquiv G k α i₀).symm ⟨c, hi₀.symm ▸ hc⟩
  have hx_eq : x.1.1 = β := by
    refine DFunLike.ext x.1.1 β fun u ↦ ?_
    by_cases huv : u = v
    · calc x.1.1 u
        _ = x.1.1 (neighborCliqueEquivFreeColors G k α i₀).1 :=
            congrArg x.1.1 (huv.trans hi₀.symm)
        _ = c := cliqueColorEquiv_symm_apply_self α i₀ ⟨c, hi₀.symm ▸ hc⟩
        _ = β v := (Coloring.recolorVertex_self α v c _).symm
        _ = β u := congrArg β huv.symm
    · have hu : u ≠ (neighborCliqueEquivFreeColors G k α i₀).1 := hi₀ ▸ huv
      rw [cliqueColorEquiv_symm_apply_of_ne α i₀ _ hu]
      exact (Coloring.recolorVertex_of_ne α v c _ huv).symm
  have hself : (freeColorEquivOfIso hk iso hα v ⟨c, hc⟩).1 =
      (iso β) (subgraphEmbed hk iso hα v) := by
    dsimp only [freeColorEquivOfIso, Equiv.trans_apply]
    change (cliqueColorEquiv G' χ' (iso α) (reconstructedCliqueIso hk iso hα v) _).1 = _
    rw [cliqueColorEquiv_apply_val]
    change (neighborCliqueSuppEquiv iso α i₀ x).1.1 _ = _
    rw [neighborCliqueSuppEquiv_apply_val, ← subgraphEmbed_apply, hx_eq]
  refine DFunLike.ext (iso β) _ fun u' ↦ ?_
  by_cases hu' : u' = subgraphEmbed hk iso hα v
  · subst hu'
    rw [Coloring.recolorVertex_self, hself]
  · rw [Coloring.recolorVertex_of_ne _ _ _ _ hu']
    exact diffVertex_unique_local hmem (hdiff ▸ hu')

theorem iso_recolorVertex_apply_self (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {v : V} {c : Fin k}
    (hc : c ∈ freeColors G k α v) :
    (iso (α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm)))
        (subgraphEmbed hk iso hα v) =
      (freeColorEquivOfIso hk iso hα v ⟨c, hc⟩).1 := by
  rw [iso_recolorVertex_eq hk iso hα hc, Coloring.recolorVertex_self]

theorem iso_recolorVertex_apply_of_ne (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {v : V} {c : Fin k}
    (hc : c ∈ freeColors G k α v) {w' : W} (hw' : w' ≠ subgraphEmbed hk iso hα v) :
    (iso (α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm))) w' =
      (iso α) w' := by
  rw [iso_recolorVertex_eq hk iso hα hc, Coloring.recolorVertex_of_ne _ _ _ _ hw']

theorem iso_symm_recolorVertex_eq (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {v : V} {c' : Fin χ'}
    (hc' : c' ∈ freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v)) :
    iso.symm ((iso α).recolorVertex (subgraphEmbed hk iso hα v) c'
        (fun u huv ↦ (mem_freeColors.mp hc').2 u huv.symm)) =
      α.recolorVertex v ((freeColorEquivOfIso hk iso hα v).symm ⟨c', hc'⟩).1
        (fun u huv ↦ (mem_freeColors.mp
          ((freeColorEquivOfIso hk iso hα v).symm ⟨c', hc'⟩).2).2 u huv.symm) := by
  apply iso.injective
  rw [RelIso.apply_symm_apply,
    iso_recolorVertex_eq hk iso hα ((freeColorEquivOfIso hk iso hα v).symm ⟨c', hc'⟩).2]
  simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

theorem recolorVertex_iso_iff_freeColor (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {v : V}
    (β' : G'.Coloring (Fin χ')) :
    (∃ hmem : β' ∈ (G'.recoloringGraph (Fin χ')).neighborSet (iso α),
        diffVertex hmem = subgraphEmbed hk iso hα v) ↔
      ∃ c : Fin k, ∃ hc : c ∈ freeColors G k α v,
        β' = iso (α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm)) := by
  classical
  constructor
  · rintro ⟨hmem, hdiff⟩
    have hc' : β' (subgraphEmbed hk iso hα v) ∈
        freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v) := by
      refine mem_freeColors.mpr ⟨?_, fun u huv ↦ ?_⟩
      · exact (hdiff ▸ diffVertex_ne_local hmem).symm
      · rw [← diffVertex_unique_local hmem (hdiff ▸ G'.ne_of_adj huv)]
        exact β'.valid huv
    have hβ' : β' = (iso α).recolorVertex (subgraphEmbed hk iso hα v)
        (β' (subgraphEmbed hk iso hα v))
        (fun u huv ↦ (mem_freeColors.mp hc').2 u huv.symm) := by
      refine DFunLike.ext β' _ fun u' ↦ ?_
      by_cases hu' : u' = subgraphEmbed hk iso hα v
      · subst hu'
        rw [Coloring.recolorVertex_self]
      · rw [Coloring.recolorVertex_of_ne _ _ _ _ hu']
        exact diffVertex_unique_local hmem (hdiff ▸ hu')
    let c := (freeColorEquivOfIso hk iso hα v).symm ⟨β' (subgraphEmbed hk iso hα v), hc'⟩
    refine ⟨c.1, c.2, ?_⟩
    rw [iso_recolorVertex_eq hk iso hα c.2]
    simpa [c] using hβ'
  · rintro ⟨c, hc, rfl⟩
    exact ⟨iso_recolorVertex_mem_neighborSet iso hc,
      diffVertex_iso_recolorVertex hk iso hα hc (iso_recolorVertex_mem_neighborSet iso hc)⟩

theorem exists_commonFreeColors_of_iso [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent) :
    ∃ A : Finset (Fin χ'),
      A.card = k - c.toSimpleGraph.chromaticNumber.toNat ∧
        ∀ a' ∈ A, ∀ v ∈ c, a' ∈ freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v) := by
  classical
  let comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent :=
    (reconstructedGraphAt_iso_of_isLinkColoring hk hα).connectedComponentEquiv.symm c
  let comp' : (reconstructedGraphAt (G'.recoloringGraph (Fin χ')) (iso α)).ConnectedComponent :=
    (reconstructedGraphAtIso iso α).connectedComponentEquiv comp
  have hcomp_eq : (reconstructedCliqueIso hk iso hα).connectedComponentEquiv c = comp' := by
    dsimp only [reconstructedCliqueIso, comp', comp]
    rw [SimpleGraph.Iso.connectedComponentEquiv_trans,
      SimpleGraph.Iso.connectedComponentEquiv_symm]
    rfl
  have hf_eq : alg1FComp (G'.recoloringGraph (Fin χ')) (iso α) comp' =
      k - c.toSimpleGraph.chromaticNumber.toNat := by
    rw [alg1FComp_iso iso α comp, alg1FComp_eq_of_isLinkColoring hk hα comp,
      Equiv.apply_symm_apply]
  let S : Set ℕ :=
    {r : ℕ | ∃ F : Fin r → ValidColorSelection (G'.recoloringGraph (Fin χ')) (iso α) comp',
      IsDisjointSelectionFamily (G'.recoloringGraph (Fin χ')) (iso α) comp' F}
  have hS_ne : S.Nonempty := by
    refine ⟨0, ⟨Fin.elim0, ?_⟩⟩
    rw [isDisjointSelectionFamily_def]
    exact fun a ↦ a.elim0
  have hS_bdd : BddAbove S := alg1FComp_bddAbove comp'
  have hmem : k - c.toSimpleGraph.chromaticNumber.toNat ∈ S := by
    rw [← hf_eq, alg1FComp_def]
    exact Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨F, hF⟩ := hmem
  rw [isDisjointSelectionFamily_def] at hF
  let col : Fin (k - c.toSimpleGraph.chromaticNumber.toNat) → Fin χ' := fun i ↦
    (validColorSelection_const_color (F i)).choose
  have hcol_spec : ∀ i u, (cliqueColorEquiv G' χ' (iso α) u.1 ((F i).1 u)).1 = col i :=
    fun i u ↦ (validColorSelection_const_color (F i)).choose_spec u
  let v₀ : V := c.out
  have hv₀ : v₀ ∈ c := c.out_eq
  have hu₀_mem : reconstructedCliqueIso hk iso hα v₀ ∈ comp'.supp := by
    rw [← hcomp_eq]
    exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hv₀
  let u₀ : ↥comp' := ⟨reconstructedCliqueIso hk iso hα v₀, hu₀_mem⟩
  have hcol_inj : Function.Injective col := by
    intro i j hij
    by_contra hne
    have heq : (F i).1 u₀ = (F j).1 u₀ := by
      apply (cliqueColorEquiv G' χ' (iso α) u₀.1).injective
      apply Subtype.ext
      exact (hcol_spec i u₀).trans (hij.trans (hcol_spec j u₀).symm)
    exact hF i j hne u₀ heq
  refine ⟨Finset.univ.image col, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, Fintype.card_fin]
  · intro a' ha' v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
    have hu_mem : reconstructedCliqueIso hk iso hα v ∈ comp'.supp := by
      rw [← hcomp_eq]
      exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hv
    let u : ↥comp' := ⟨reconstructedCliqueIso hk iso hα v, hu_mem⟩
    rw [subgraphEmbed_apply, ← hcol_spec i u]
    exact (cliqueColorEquiv G' χ' (iso α) u.1 ((F i).1 u)).2

theorem exists_commonFreeColor_of_same_comp [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent) :
    ∃ a' : Fin χ', ∀ v ∈ c, a' ∈ freeColors G' χ' (iso α) (subgraphEmbed hk iso hα v) := by
  obtain ⟨A, hAcard, hA⟩ := exists_commonFreeColors_of_iso hk iso hα c
  have hlt := (chromaticNumber_mono_of_hom c.toSimpleGraph_hom).trans_lt hk
  have hnat_lt : c.toSimpleGraph.chromaticNumber.toNat < k := by
    rw [← ENat.natCast_toNat hlt.ne_top, Nat.cast_lt] at hlt
    exact hlt
  have hpos : 0 < A.card := by
    rw [hAcard]
    omega
  obtain ⟨a', ha'⟩ := Finset.card_pos.mp hpos
  exact ⟨a', hA a' ha'⟩

theorem subgraphEmbed_adj_of_adj (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) {u v : V} (huv : G.Adj u v) :
    G'.Adj (subgraphEmbed hk iso hα u) (subgraphEmbed hk iso hα v) := by
  have hadj : (reconstructedGraphAt (G'.recoloringGraph (Fin χ')) (iso α)).Adj
      (reconstructedCliqueIso hk iso hα u) (reconstructedCliqueIso hk iso hα v) :=
    (reconstructedCliqueIso hk iso hα).map_adj_iff.mpr huv
  exact ((reconstructedGraphAt_recoloringGraph_adj (iso α) _ _).mp hadj).1

theorem subgraphEmbed_adj_iff_of_same_comp [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) :
    G'.Adj (subgraphEmbed hk iso hα u) (subgraphEmbed hk iso hα v) ↔ G.Adj u v := by
  refine ⟨fun hadj' ↦ ?_, fun huv ↦ subgraphEmbed_adj_of_adj hk iso hα huv⟩
  by_contra hnot
  have hnot' : ¬ (reconstructedGraphAt (G'.recoloringGraph (Fin χ')) (iso α)).Adj
      (reconstructedCliqueIso hk iso hα u) (reconstructedCliqueIso hk iso hα v) := by
    rwa [(reconstructedCliqueIso hk iso hα).map_adj_iff]
  rw [reconstructedGraphAt_recoloringGraph_adj] at hnot'
  obtain ⟨a', ha'⟩ := exists_commonFreeColor_of_same_comp hk iso hα c
  exact hnot' ⟨hadj', ⟨a', Finset.mem_inter.mpr ⟨ha' u hu, ha' v hv⟩⟩⟩

/-- Isomorphism between each connected component `c` of `G` and the induced subgraph of `G'` on
the image of `c` under `subgraphEmbed hk iso hα`. -/
noncomputable def subgraphEmbed_component_iso [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))
    {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g G'.induce (subgraphEmbed hk iso hα '' c.supp) where
  toFun v := ⟨subgraphEmbed hk iso hα v.1, ⟨v.1, v.2, rfl⟩⟩
  invFun w := ⟨w.2.choose, w.2.choose_spec.1⟩
  left_inv v := by
    apply Subtype.ext
    exact (subgraphEmbed hk iso hα).injective (Exists.choose_spec
      (⟨v.1, v.2, rfl⟩ : subgraphEmbed hk iso hα v.1 ∈ subgraphEmbed hk iso hα '' c.supp)).2
  right_inv w := by
    apply Subtype.ext
    exact w.2.choose_spec.2
  map_rel_iff' {u v} :=
    subgraphEmbed_adj_iff_of_same_comp hk iso hα c u.2 v.2

/-- Induced component subgraph embedding (`lem:subgraphs`): If `G.chromaticNumber < k` and
`G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')`, then `G'` contains `G` as a subgraph
via an injection `φ : V ↪ W` that maps every connected component of `G` to an induced subgraph of
`G'`. (Note: this holds for any `G'` and `χ'` without requiring `G'.chromaticNumber = χ'` or
finiteness of `W`.) -/
theorem lem_subgraphs [Finite V] (hk : G.chromaticNumber < (k : ℕ∞))
    (iso : G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')) :
    ∃ φ : V ↪ W,
      (∀ u v : V, G.Adj u v → G'.Adj (φ u) (φ v)) ∧
        ∀ (c : G.ConnectedComponent) {u v : V},
          u ∈ c → v ∈ c → (G'.Adj (φ u) (φ v) ↔ G.Adj u v) := by
  obtain ⟨α, hα⟩ := exists_isLinkColoring hk
  exact ⟨subgraphEmbed hk iso hα,
    fun _ _ huv ↦ subgraphEmbed_adj_of_adj hk iso hα huv,
    fun c _ _ hu hv ↦ subgraphEmbed_adj_iff_of_same_comp hk iso hα c hu hv⟩

/-- Rainbow-star lemma (`lem:rainbow-star`): In any proper `k`-coloring `β` of a graph `H` with
`H.chromaticNumber = k`, every color `i` is attained at a vertex `w` whose neighborhood contains
all remaining `k - 1` colors. -/
theorem exists_rainbow_vertex_of_chromaticNumber_eq {H : SimpleGraph W} {k : ℕ}
    (hk : H.chromaticNumber = (k : ℕ∞)) (β : H.Coloring (Fin k)) (i : Fin k) :
    ∃ w : W, β w = i ∧ ∀ j : Fin k, j ≠ i → ∃ u : W, H.Adj w u ∧ β u = j := by
  classical
  by_contra hnone
  push Not at hnone
  let recolor : W → Fin k := fun w ↦
    if hw : β w = i then (hnone w hw).choose else β w
  have hne_i : ∀ w : W, recolor w ≠ i := by
    intro w
    dsimp only [recolor]
    split_ifs with hw
    · exact (hnone w hw).choose_spec.1
    · exact hw
  let col : H.Coloring (Finset.univ.erase i) :=
    Coloring.mk (fun w ↦ ⟨recolor w, Finset.mem_erase.mpr ⟨hne_i w, Finset.mem_univ _⟩⟩)
      fun {x y} hxy hxy_eq ↦ by
        have heq : recolor x = recolor y := congrArg Subtype.val hxy_eq
        dsimp only [recolor] at heq
        by_cases hx : β x = i <;> by_cases hy : β y = i
        · exact β.valid hxy (hx.trans hy.symm)
        · rw [dite_eq_left_of_eq_true (eq_true hx),
            dite_eq_right_of_eq_false (eq_false hy)] at heq
          exact (hnone x hx).choose_spec.2 y hxy heq.symm
        · rw [dite_eq_right_of_eq_false (eq_false hx),
            dite_eq_left_of_eq_true (eq_true hy)] at heq
          exact (hnone y hy).choose_spec.2 x hxy.symm heq
        · rw [dite_eq_right_of_eq_false (eq_false hx),
            dite_eq_right_of_eq_false (eq_false hy)] at heq
          exact β.valid hxy heq
  have hle : H.chromaticNumber ≤ (Fintype.card (Finset.univ.erase i) : ℕ∞) :=
    col.colorable.chromaticNumber_le
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, hk] at hle
  have hk_pos : 0 < k := Fin.pos i
  have hlt : k ≤ k - 1 := Nat.cast_le.mp hle
  omega

/-- Order comparison (`lem:subgraphs:order-comparison`): If `G.chromaticNumber < k`,
`G'.chromaticNumber = χ'`, and `G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')`, then
`Nat.card V + χ' ≤ Nat.card W`. -/
theorem card_add_chromaticNumber_le_of_recoloringGraph_iso [Finite V] [Finite W]
    (hk : G.chromaticNumber < (k : ℕ∞)) (hχ' : G'.chromaticNumber = (χ' : ℕ∞))
    (hiso : Nonempty (G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ'))) :
    Nat.card V + χ' ≤ Nat.card W := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rcases hiso with ⟨iso⟩
  obtain ⟨α, hα⟩ := exists_isLinkColoring hk
  let φ := subgraphEmbed hk iso hα
  let locked : Fin χ' → W := fun i ↦
    (exists_rainbow_vertex_of_chromaticNumber_eq hχ' (iso α) i).choose
  have hlocked_col : ∀ i : Fin χ', (iso α) (locked i) = i := fun i ↦
    (exists_rainbow_vertex_of_chromaticNumber_eq hχ' (iso α) i).choose_spec.1
  have hlocked_inj : Function.Injective locked := by
    intro i j hij
    rw [← hlocked_col i, hij, hlocked_col j]
  have hlocked_notMem : ∀ i : Fin χ', locked i ∉ Set.range φ := by
    intro i him
    rw [subgraphEmbed_mem_range_iff] at him
    obtain ⟨c, hc⟩ := him
    rw [mem_freeColors, hlocked_col i] at hc
    obtain ⟨u, hadj, hu⟩ :=
      (exists_rainbow_vertex_of_chromaticNumber_eq hχ' (iso α) i).choose_spec.2 c hc.1
    exact hc.2 u hadj.symm hu
  have hinj : Function.Injective (Sum.elim φ locked) := by
    rintro (v₁ | i₁) (v₂ | i₂) heq
    · exact congrArg Sum.inl (φ.injective heq)
    · exact (hlocked_notMem i₂ ⟨v₁, heq⟩).elim
    · exact (hlocked_notMem i₁ ⟨v₂, heq.symm⟩).elim
    · exact congrArg Sum.inr (hlocked_inj heq)
  have hcard := Fintype.card_le_of_injective (Sum.elim φ locked) hinj
  rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hcard
  exact hcard

/-- Equal-order non-isomorphism (`cor:equal-number-of-vertices`): For finite graphs `G` and `G'` of
the same order with `G'` nonempty, `G.chromaticNumber < k`, and `G'.chromaticNumber = χ'`, the
recoloring graphs `G.recoloringGraph (Fin k)` and `G'.recoloringGraph (Fin χ')` are not
isomorphic. -/
theorem not_iso_recoloringGraph_of_card_eq [Finite V] [Finite W] [Nonempty W]
    (hk : G.chromaticNumber < (k : ℕ∞)) (hχ' : G'.chromaticNumber = (χ' : ℕ∞))
    (hcard : Nat.card V = Nat.card W) :
    IsEmpty (G.recoloringGraph (Fin k) ≃g G'.recoloringGraph (Fin χ')) := by
  refine ⟨fun iso ↦ ?_⟩
  have hle := card_add_chromaticNumber_le_of_recoloringGraph_iso hk hχ' ⟨iso⟩
  have hpos : 0 < χ' := by
    by_contra h0
    have h0' : χ' = 0 := by omega
    rw [h0', Nat.cast_zero, chromaticNumber_eq_zero_iff] at hχ'
    exact not_isEmpty_of_nonempty W hχ'
  omega

end SubgraphsAndOrderComparison

end Papers.arxiv_2504_20978

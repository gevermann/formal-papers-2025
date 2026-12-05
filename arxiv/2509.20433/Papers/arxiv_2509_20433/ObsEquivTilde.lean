module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.SmDG
import Papers.arxiv_2509_20433.InvariancesExogMerge
import Papers.arxiv_2509_20433.InvariancesSpecial
import Papers.arxiv_2509_20433.InvariancesRedund
import Papers.arxiv_2509_20433.CompletenessDir
import Mathlib.Tactic.Ring

/-!
# Non-Canonical DAG `\tilde{D}` and District-Grouped Topological Ordering

Formalizes the Proposition 10 (`prop:smDG-split`) preconditions `SmDG.SatisfiesRemoveSelConds`,
the selected-face removal operator `SmDG.removeSelFace` and its liftability
(`SmDG.isLiftable_removeSelFace`), shared ancestral-closure stepping (`mem_anc_step`), the
partially-converted canonical DAG `canDAGConv`, and the first three Appendix F.3 lemmas of
`arXiv:2509.20433v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`lemma_eq_tilde` (`tildeD_obsEquiv_canDAG`), `le:tildeG` (`tildeD_ancestors_sel`,
`tildeD_district_prop`), and `lemma_topological_ordering`
(`tildeD_district_topological_ordering`, `tildeDRank`, `tildeDRank_spec`).

## Main declarations

- `Papers.«arxiv-2509.20433».mem_anc_step`
- `Papers.«arxiv-2509.20433».SmDG.SatisfiesRemoveSelConds`, `SmDG.satisfiesRemoveSelConds_iff`
- `Papers.«arxiv-2509.20433».SmDG.removeSelFace`, `SmDG.isLiftable_removeSelFace`
- `Papers.«arxiv-2509.20433».canDAGConv`, `pTilde`, `tildeD`, `tildeSelFace`
- `Papers.«arxiv-2509.20433».tildeD_obsEquiv_canDAG`, `tildeD_ancestors_sel`,
  `tildeD_district_prop`, `tildeD_district_topological_ordering`, `tildeDRank`, `tildeDRank_spec`

## Source correspondence

- `arXiv:2509.20433v2`, `smdag_arXiv.tex`, `subsec:remove-selected`: `prop:smDG-split`.
- `arXiv:2509.20433v2`, `supp_arXiv.tex`, `app_selected_removal2`: `lemma_eq_tilde`, `le:tildeG`,
  `lemma_topological_ordering`.

## Formalization notes

- For `lemma_eq_tilde`, `tildeD` converts all special edges touching `an_G(V_s)` into ordinary
  directed edges directly via `ToSpecial` (`obsAndDoEquiv_toSpecialAt_core`) in reverse rather than
  applying Steps A–C globally; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

/-! ### Proposition 9 Hypotheses, `SmDG.removeSelFace`, and Liftability -/

/-- The four conditions `(a)–(d)` of Proposition 9 (`prop:smDG-split`, `smdag_arXiv.tex:1472-1489`)
for removing a maximal selected face `V_s ∈ G.selSys.maximalFaces` from an smDG `G`. -/
@[expose] def SmDG.SatisfiesRemoveSelConds {V : Type u} (G : SmDG V) (V_s : Set V) : Prop :=
  let A := G.dirGraph.ancestralClosure V_s
  V_s ∈ G.selSys.maximalFaces ∧ (G.dirGraph.induce A).IsAcyclic ∧
  (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((∃ w ∈ A, G.dirGraph.Adj u w ∧ G.dirGraph.Adj v w) ∨
      (∃ B ∈ G.selSys, u ∈ B ∧ v ∈ B)) →
    G.dirGraph.Adj u v ∨ G.dirGraph.Adj v u ∨ ∃ B ∈ G.margSys, u ∈ B ∧ v ∈ B) ∧
  (∀ M₁ ∈ G.margSys.maximalFaces, ∀ M₂ ∈ G.margSys.maximalFaces,
    (M₁ ∩ A).Nonempty → (M₂ ∩ A).Nonempty → (M₁ ∩ M₂).Nonempty → M₁ = M₂) ∧
  (∀ M_f ∈ G.margSys.maximalFaces, (M_f ∩ A).Nonempty → ∀ u v : V, u ∉ M_f → v ∈ M_f →
    G.dirGraph.Adj u v → ∀ w ∈ M_f, G.dirGraph.Adj u w)

/-- Unfolding characterization of `SmDG.SatisfiesRemoveSelConds`. -/
@[simp] lemma SmDG.satisfiesRemoveSelConds_iff {V : Type u} {G : SmDG V} {V_s : Set V} :
    G.SatisfiesRemoveSelConds V_s ↔
      let A := G.dirGraph.ancestralClosure V_s
      V_s ∈ G.selSys.maximalFaces ∧ (G.dirGraph.induce A).IsAcyclic ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((∃ w ∈ A, G.dirGraph.Adj u w ∧ G.dirGraph.Adj v w) ∨
          (∃ B ∈ G.selSys, u ∈ B ∧ v ∈ B)) →
        G.dirGraph.Adj u v ∨ G.dirGraph.Adj v u ∨ ∃ B ∈ G.margSys, u ∈ B ∧ v ∈ B) ∧
      (∀ M₁ ∈ G.margSys.maximalFaces, ∀ M₂ ∈ G.margSys.maximalFaces,
        (M₁ ∩ A).Nonempty → (M₂ ∩ A).Nonempty → (M₁ ∩ M₂).Nonempty → M₁ = M₂) ∧
      (∀ M_f ∈ G.margSys.maximalFaces, (M_f ∩ A).Nonempty → ∀ u v : V, u ∉ M_f → v ∈ M_f →
        G.dirGraph.Adj u v → ∀ w ∈ M_f, G.dirGraph.Adj u w) := Iff.rfl

/-- Remove a maximal selected face `V_s` from `G` (`prop:smDG-split`), keeping `dirGraph` and
`margSys` unchanged and generating `selSys'` from `G.selSys.maximalFaces \ {V_s}`. -/
@[expose] def SmDG.removeSelFace {V : Type u} (G : SmDG V) (V_s : Set V) : SmDG V where
  dirGraph := G.dirGraph
  margSys := G.margSys
  selSys := IndependenceSystem.ofGenerator (G.selSys.maximalFaces \ {V_s})

lemma mem_anc_step {V : Type u} {D : Digraph V} {S : Set V} {u w : V}
    (h : D.Adj u w) (hw : w ∈ D.ancestralClosure S) : u ∈ D.ancestralClosure S :=
  Digraph.isAncestral_iff.mp (D.isAncestral_ancestralClosure S) h hw

private lemma mem_anc_of_transGen {V : Type u} {D : Digraph V} {S : Set V} {u w : V}
    (h : Relation.TransGen D.Adj u w) (hw : w ∈ D.ancestralClosure S) :
    u ∈ D.ancestralClosure S := by
  induction h with
  | single h1 => exact mem_anc_step h1 hw
  | tail _ h2 ih => exact ih (mem_anc_step h2 hw)

private lemma transGen_induce_of_anc {V : Type u} {D : Digraph V} {S : Set V} {u w : V}
    (h : Relation.TransGen D.Adj u w) (hw : w ∈ D.ancestralClosure S) :
    Relation.TransGen (D.induce (D.ancestralClosure S)).Adj
      ⟨u, mem_anc_of_transGen h hw⟩ ⟨w, hw⟩ := by
  induction h with
  | single h1 => exact .single (Digraph.induce_adj.mpr h1)
  | tail _ h2 ih => exact .tail (ih (mem_anc_step h2 hw)) (Digraph.induce_adj.mpr h2)

private lemma not_mem_anc_of_cycle {V : Type u} {G : SmDG V} {V_s : Set V}
    (hAcyc : (G.dirGraph.induce (G.dirGraph.ancestralClosure V_s)).IsAcyclic) {r : V → V → Prop}
    (hr : ∀ a b, r a b → G.dirGraph.Adj a b) {v : V} (hcyc : Relation.TransGen r v v) :
    v ∉ G.dirGraph.ancestralClosure V_s := fun hv ↦
  hAcyc.not_transGen_self ⟨v, hv⟩ (transGen_induce_of_anc (hcyc.lift id fun _ _ ↦ hr _ _) hv)

lemma mem_removeSelFace_selSys_iff {V : Type u} {G : SmDG V} {V_s B : Set V} :
    B ∈ (G.removeSelFace V_s).selSys ↔ B = ∅ ∨ ∃ F ∈ G.selSys.maximalFaces, F ≠ V_s ∧ B ⊆ F := by
  simp [SmDG.removeSelFace, IndependenceSystem.mem_ofGenerator_iff, and_assoc]

lemma removeSelFace_selSys_subset {V : Type u} {G : SmDG V} {V_s B : Set V}
    (hB : B ∈ (G.removeSelFace V_s).selSys) : B ∈ G.selSys := by
  rcases mem_removeSelFace_selSys_iff.mp hB with rfl | ⟨F, hF, _, hBF⟩
  · exact G.selSys.empty_mem_iff
  · exact G.selSys.subset_mem (IndependenceSystem.mem_maximalFaces_iff.mp hF).1 hBF

lemma singleton_mem_removeSelFace_of_not_mem {V : Type u} [Finite V] {G : SmDG V}
    {V_s : Set V} {a : V} (ha : a ∉ V_s) (hG : {a} ∈ G.selSys) :
    {a} ∈ (G.removeSelFace V_s).selSys := by
  obtain ⟨F, hF, haF⟩ := G.selSys.exists_maximalFaces_superset hG
  exact mem_removeSelFace_selSys_iff.mpr (.inr ⟨F, hF, fun hEq ↦ ha (hEq ▸ haF rfl), haF⟩)

lemma isAcyclic_vis_conv {V : Type u} [Fintype V] {G : SmDG V} {V_s : Set V}
    (hLift : G.IsLiftable)
    (hAcyc : (G.dirGraph.induce (G.dirGraph.ancestralClosure V_s)).IsAcyclic)
    (pE : V → V → Prop) (hpE : ∀ a b, pE a b → b ∈ G.dirGraph.ancestralClosure V_s ∨
      a ∈ G.dirGraph.ancestralClosure V_s) :
    ({ Adj := fun a b ↦ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ pE a b) } :
      Digraph V).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro v hcyc
  have hr : ∀ a b, G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ pE a b) → G.dirGraph.Adj a b :=
    fun _ _ h ↦ h.elim (fun h1 ↦ (G.isOrdinaryEdge_iff.mp h1).1)
      (fun h2 ↦ (G.isSpecialEdge_iff.mp h2.1).1)
  have hOrd : ∀ {x y}, Relation.TransGen (fun a b ↦ G.IsOrdinaryEdge a b ∨
      (G.IsSpecialEdge a b ∧ pE a b)) x y → Relation.TransGen (fun a b ↦ G.IsOrdinaryEdge a b ∨
      (G.IsSpecialEdge a b ∧ pE a b)) y x → Relation.TransGen G.IsOrdinaryEdge x y := by
    intro x y h1 h2; induction h1 with
    | single h =>
      refine .single (h.elim id fun ⟨_, hp⟩ ↦ False.elim ?_)
      rcases hpE _ _ hp with hb | ha
      · exact not_mem_anc_of_cycle hAcyc hr (.tail h2 h) hb
      · exact not_mem_anc_of_cycle hAcyc hr (.head h h2) ha
    | tail hab hbc ih =>
      refine .tail (ih (.head hbc h2)) (hbc.elim id fun ⟨_, hp⟩ ↦ False.elim ?_)
      rcases hpE _ _ hp with hc | hb
      · exact not_mem_anc_of_cycle hAcyc hr (.tail (h2.trans hab) hbc) hc
      · exact not_mem_anc_of_cycle hAcyc hr (.head hbc (h2.trans hab)) hb
  exact (G.isLiftable_iff_ordinaryDigraph_isAcyclic.mp hLift).not_transGen_self v (hOrd hcyc hcyc)

/-- Liftability is preserved when removing a maximal selected face satisfying `(a)–(d)`
(`prop:smDG-split`). -/
theorem SmDG.isLiftable_removeSelFace {V : Type u} [Fintype V] {G : SmDG V} {V_s : Set V}
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) :
    (G.removeSelFace V_s).IsLiftable := by
  rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic]
  refine Digraph.Hom.isAcyclic_of_codomain (D := { Adj := (G.removeSelFace V_s).IsOrdinaryEdge })
    (E := { Adj := fun a b ↦ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧
      (b ∈ G.dirGraph.ancestralClosure V_s ∨ a ∈ G.dirGraph.ancestralClosure V_s)) })
    { toFun := id, map_rel' := fun {a b} h ↦ ?_ }
    (isAcyclic_vis_conv hLift hCond.2.1 _ fun _ _ h ↦ h)
  obtain ⟨hab, hnot⟩ := (G.removeSelFace V_s).isOrdinaryEdge_iff.mp h
  by_cases hsp : G.IsSpecialEdge a b
  · refine .inr ⟨hsp, .inr (Digraph.subset_ancestralClosure G.dirGraph V_s ?_)⟩
    by_contra ha; exact hnot ⟨singleton_mem_removeSelFace_of_not_mem ha
      (G.isSpecialEdge_iff.mp hsp).2.1, (G.isSpecialEdge_iff.mp hsp).2.2⟩
  · exact .inl (G.isOrdinaryEdge_iff.mpr ⟨hab, fun hs ↦ hsp (G.isSpecialEdge_iff.mpr
      ⟨hab, hs.1, hs.2⟩)⟩)

/-! ### Unified Partially-Converted Canonical DAGs (`lemma_eq_tilde`) -/

/-- Partially-converted canonical DAG of `G` with special edges satisfying `pE` replaced by
ordinary directed edges and selected faces restricted by `pS`. -/
@[expose] noncomputable def canDAGConv {V : Type u} [Fintype V] (G : SmDG V)
    (pE : V → V → Prop) (pS : G.SelFaceType → Prop)
    (hA : ({ Adj := fun a b ↦ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ pE a b) } :
      Digraph V).IsAcyclic) : CausalDAG V :=
  let _ : Fintype (Set V) := fintypeSet V; let _ := Classical.propDecidable
  let Sp := {e : G.SpecialEdgeType // ¬ pE e.1.1 e.1.2}; let Sf := {B : G.SelFaceType // pS B}
  let g : Digraph (CausalVertex V (Sp ⊕ G.MargFaceType) (Sp ⊕ Sf)) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ pE a b)
        | .vis a, .sel (.inl e) => a = e.1.1.1 | .marg (.inl e), .sel (.inl e') => e = e'
        | .marg (.inl e), .vis b => b = e.1.1.2 | .marg (.inr A), .vis b => b ∈ A.1
        | .vis a, .sel (.inr B) => a ∈ B.1.1 | _, _ => False }
  { M := Sp ⊕ G.MargFaceType, S := Sp ⊕ Sf, graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ h ↦ by rcases u with _ | (_ | _) | (_ | _) <;> exact h)
      (fun _ w h ↦ by rcases w with _ | (_ | _) | (_ | _) <;> exact h) hA fun _ _ h ↦ h }

private lemma obsAndDoEquiv_canDAGConv_step {V : Type u} [Fintype V] (G : SmDG V)
    {pE : V → V → Prop} {pS : G.SelFaceType → Prop} (e₀ : G.SpecialEdgeType)
    (he₀ : pE e₀.1.1 e₀.1.2) (hs₀ : ∃ B : G.SelFaceType, pS B ∧ e₀.1.1 ∈ B.1) (hA)
    (hA' : ({ Adj := fun a b ↦ G.IsOrdinaryEdge a b ∨
      (G.IsSpecialEdge a b ∧ (pE a b ∧ (a, b) ≠ e₀.1)) } : Digraph V).IsAcyclic)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv (canDAGConv G pE pS hA)
      (canDAGConv G (fun a b ↦ pE a b ∧ (a, b) ≠ e₀.1) pS hA') α := by
  classical
  let D := canDAGConv G pE pS hA
  let D' := canDAGConv G (fun a b ↦ pE a b ∧ (a, b) ≠ e₀.1) pS hA'
  obtain ⟨B₀, hpB₀, haB₀⟩ := hs₀
  obtain ⟨M₀, hM₀, hbM₀⟩ := G.margSys.exists_nonemptyMaxFaces_superset
    (G.isSpecialEdge_iff.mp e₀.2).2.2 (Set.singleton_nonempty _)
  have hET : D.toCausalGraph.IsExogTerm := (CausalGraph.isExogTerm_def _).mpr
    ⟨fun u _ h ↦ by rcases u with _ | (_ | _) | (_ | _) <;> exact h,
     fun _ w h ↦ by rcases w with _ | (_ | _) | (_ | _) <;> exact h⟩
  have h1 := obsAndDoEquiv_toSpecialAt_core (D := D) hET (a₀ := e₀.1.1) (b₀ := e₀.1.2)
    (.inr ⟨e₀.2, he₀⟩) ⟨.inr ⟨B₀, hpB₀⟩, haB₀⟩ ⟨.inr ⟨M₀, hM₀⟩, hbM₀ rfl⟩ α
  let Sp := {e : G.SpecialEdgeType // ¬ pE e.1.1 e.1.2}
  let Sp' := {e : G.SpecialEdgeType // ¬ (pE e.1.1 e.1.2 ∧ e.1 ≠ e₀.1)}
  let eSp : Sp ⊕ PUnit.{u + 1} ≃ Sp' :=
    { toFun := fun
        | .inl e => ⟨e.1, fun h ↦ e.2 h.1⟩
        | .inr ⟨⟩ => ⟨e₀, fun h ↦ h.2 rfl⟩
      invFun := fun e ↦ if h : e.1 = e₀ then .inr ⟨⟩ else
        .inl ⟨e.1, fun hp ↦ e.2 ⟨hp, fun h1 ↦ h (Subtype.ext h1)⟩⟩
      left_inv := fun
        | .inl e => by dsimp only; split_ifs with h; exacts [(e.2 (h ▸ he₀)).elim, rfl]
        | .inr ⟨⟩ => by simp
      right_inv := fun e ↦ by dsimp only; split_ifs with h; exacts [Subtype.ext h.symm, rfl] }
  have hIso : (toSpecialAt D e₀.1.1 e₀.1.2).toCausalGraph.NonVisIso D'.toCausalGraph :=
    { equivM := (Equiv.sumAssoc Sp G.MargFaceType PUnit).trans
        ((Equiv.sumCongr (Equiv.refl Sp) (Equiv.sumComm G.MargFaceType PUnit)).trans
          ((Equiv.sumAssoc Sp PUnit G.MargFaceType).symm.trans
            (Equiv.sumCongr eSp (Equiv.refl G.MargFaceType))))
      equivS := (Equiv.sumAssoc Sp _ PUnit).trans
        ((Equiv.sumCongr (Equiv.refl Sp) (Equiv.sumComm _ PUnit)).trans
          ((Equiv.sumAssoc Sp PUnit _).symm.trans (Equiv.sumCongr eSp (Equiv.refl _))))
      adj_iff := fun u w ↦ by
        rcases u with a | ((e | M) | ⟨⟩) | ((e | B) | ⟨⟩) <;>
          rcases w with b | ((e' | M') | ⟨⟩) | ((e' | B') | ⟨⟩) <;> try exact Iff.rfl
        · change (G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ pE a b ∧ (a, b) ≠ e₀.1)) ↔
            (G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ pE a b)) ∧ ¬ (a = e₀.1.1 ∧ b = e₀.1.2)
          refine ⟨fun h ↦ h.elim (fun ho ↦ ⟨.inl ho, fun ⟨ha, hb⟩ ↦
              (G.isOrdinaryEdge_iff.mp ho).2 ⟨ha ▸ (G.isSpecialEdge_iff.mp e₀.2).2.1,
                hb ▸ (G.isSpecialEdge_iff.mp e₀.2).2.2⟩⟩) (fun ⟨hs, hp, hne⟩ ↦
              ⟨.inr ⟨hs, hp⟩, fun ⟨ha, hb⟩ ↦ hne (Prod.ext ha hb)⟩),
            fun ⟨h1, hne⟩ ↦ h1.elim .inl fun ⟨hs, hp⟩ ↦ .inr ⟨hs, hp, fun heq ↦
              hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩⟩
        · change (⟨e.1, _⟩ : Sp') = ⟨e'.1, _⟩ ↔ e = e'; simp [Subtype.ext_iff]
        · change (⟨e.1, _⟩ : Sp') = ⟨e₀, _⟩ ↔ False
          exact ⟨fun h ↦ e.2 (Subtype.ext_iff.mp h ▸ he₀), False.elim⟩
        · change (⟨e₀, _⟩ : Sp') = ⟨e'.1, _⟩ ↔ False
          exact ⟨fun h ↦ e'.2 ((Subtype.ext_iff.mp h).symm ▸ he₀), False.elim⟩
        · change (⟨e₀, _⟩ : Sp') = ⟨e₀, _⟩ ↔ True; simp }
  exact h1.trans (obsAndDoEquiv_of_nonVisIso hIso α)

private lemma canDAGConv_iso_of_iff {V : Type u} [Fintype V] (G : SmDG V)
    {p₁ p₂ : V → V → Prop} {pS : G.SelFaceType → Prop}
    (hiff : ∀ a b, G.IsSpecialEdge a b → (p₁ a b ↔ p₂ a b)) (hA₁ hA₂) :
    Nonempty ((canDAGConv G p₁ pS hA₁).toCausalGraph.NonVisIso
      (canDAGConv G p₂ pS hA₂).toCausalGraph) :=
  ⟨{ equivM := Equiv.sumCongr (Equiv.subtypeEquivRight fun e ↦ not_congr (hiff e.1.1 e.1.2 e.2))
       (Equiv.refl _),
     equivS := Equiv.sumCongr (Equiv.subtypeEquivRight fun e ↦ not_congr (hiff e.1.1 e.1.2 e.2))
       (Equiv.refl _),
     adj_iff := fun u w ↦ by
       rcases u with a | (e | M) | (e | B) <;> rcases w with b | (e' | M') | (e' | B') <;>
         try exact Iff.rfl
       · change (G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ p₂ a b)) ↔
           (G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ p₁ a b))
         exact or_congr_right (and_congr_right fun hs ↦ (hiff a b hs).symm)
       · change ((⟨e.1, _⟩ : {e // ¬ p₂ e.1.1 e.1.2}) = ⟨e'.1, _⟩) ↔ e = e'
         simp [Subtype.ext_iff] }⟩

lemma obsAndDoEquiv_canDAGConv_subset {V : Type u} [Fintype V] (G : SmDG V)
    {p₁ p₂ : V → V → Prop} {pS : G.SelFaceType → Prop} (hsub : ∀ a b, p₂ a b → p₁ a b)
    (hsel : ∀ e : G.SpecialEdgeType, p₁ e.1.1 e.1.2 → ¬ p₂ e.1.1 e.1.2 →
      ∃ B : G.SelFaceType, pS B ∧ e.1.1 ∈ B.1) (hA₁ hA₂) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv (canDAGConv G p₁ pS hA₁) (canDAGConv G p₂ pS hA₂) α := by
  classical
  let _ : Fintype G.SpecialEdgeType :=
    @Subtype.fintype (V × V) _ (Classical.decPred _) inferInstance
  let S : Finset G.SpecialEdgeType := Finset.univ.filter fun e ↦ p₁ e.1.1 e.1.2 ∧ ¬ p₂ e.1.1 e.1.2
  let dg (F : Finset G.SpecialEdgeType) : Digraph V :=
    ⟨fun a b ↦ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ (p₁ a b ∧ ∀ e ∈ F, (a, b) ≠ e.1))⟩
  have hInd : ∀ (F : Finset G.SpecialEdgeType), F ⊆ S → ∀ (hAF : (dg F).IsAcyclic),
      ObsAndDoEquiv (canDAGConv G p₁ pS hA₁)
        (canDAGConv G (fun a b ↦ p₁ a b ∧ ∀ e ∈ F, (a, b) ≠ e.1) pS hAF) α := by
    intro F; induction F using Finset.induction_on with
    | empty =>
      intro _ hAF
      exact obsAndDoEquiv_of_nonVisIso
        (canDAGConv_iso_of_iff G (fun _ _ _ ↦ by simp) hA₁ hAF).some α
    | @insert e₀ F he₀F ih =>
      intro hFS hAF
      have hA_F : (dg F).IsAcyclic :=
        Digraph.Hom.isAcyclic_of_codomain ⟨id, fun {a b} h ↦ by
          rcases h with ho | ⟨hs, hp, _⟩; exacts [.inl ho, .inr ⟨hs, hp⟩]⟩ hA₁
      have he₀S := (Finset.mem_filter.mp (hFS (Finset.mem_insert_self e₀ F))).2
      have hA_s : ({ Adj := fun a b ↦ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧
          ((p₁ a b ∧ ∀ e ∈ F, (a, b) ≠ e.1) ∧ (a, b) ≠ e₀.1)) } : Digraph V).IsAcyclic :=
        Digraph.Hom.isAcyclic_of_codomain ⟨id, fun {a b} h ↦ by
          rcases h with ho | ⟨hs, ⟨hp, hF⟩, hne⟩
          exacts [.inl ho, .inr ⟨hs, hp, fun e he ↦ (Finset.mem_insert.mp he).elim
            (fun h1 ↦ h1 ▸ hne) (hF e)⟩]⟩ hAF
      have h1 := ih (fun e he ↦ hFS (Finset.mem_insert_of_mem he)) hA_F
      have h2 := obsAndDoEquiv_canDAGConv_step G (pE := fun a b ↦ p₁ a b ∧ ∀ e ∈ F, (a, b) ≠ e.1)
        (pS := pS) e₀ ⟨he₀S.1, fun e he hEq ↦ he₀F (Subtype.ext hEq ▸ he)⟩
        (hsel e₀ he₀S.1 he₀S.2) hA_F hA_s α
      have h3 := obsAndDoEquiv_of_nonVisIso (canDAGConv_iso_of_iff G (pS := pS) (fun a b _ ↦
        ⟨fun ⟨⟨hp, hF⟩, hne⟩ ↦ ⟨hp, fun e he ↦ (Finset.mem_insert.mp he).elim (fun h ↦ h ▸ hne)
          (hF e)⟩, fun ⟨hp, hI⟩ ↦ ⟨⟨hp, fun e he ↦ hI e (Finset.mem_insert_of_mem he)⟩,
            hI e₀ (Finset.mem_insert_self _ _)⟩⟩) hA_s hAF).some α
      exact h1.trans (h2.trans h3)
  have hS_eq : ∀ a b, G.IsSpecialEdge a b → ((p₁ a b ∧ ∀ e ∈ S, (a, b) ≠ e.1) ↔ p₂ a b) :=
    fun a b hs ↦ ⟨fun ⟨hp1, hS⟩ ↦ by_contra fun hnp2 ↦ hS ⟨(a, b), hs⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp1, hnp2⟩) rfl, fun hp2 ↦ ⟨hsub a b hp2, fun e he hEq ↦
      (Finset.mem_filter.mp he).2.2 (hEq ▸ hp2)⟩⟩
  have hAS : (dg S).IsAcyclic :=
    Digraph.Hom.isAcyclic_of_codomain ⟨id, fun {a b} h ↦ by
      rcases h with ho | ⟨hs, h'⟩; exacts [.inl ho, .inr ⟨hs, (hS_eq _ _ hs).mp h'⟩]⟩ hA₂
  exact (hInd S (Finset.Subset.refl _) hAS).trans (obsAndDoEquiv_of_nonVisIso
    (canDAGConv_iso_of_iff G (pS := pS) hS_eq hAS hA₂).some α)

/-! ### Non-Canonical DAG `tildeD` (`lemma_eq_tilde`, `le:tildeG`, `lemma_topological_ordering`) -/

/-- Edge-conversion predicate for `tildeD`: edges with either endpoint in `an_G(V_s)`. -/
@[expose] def pTilde {V : Type u} (G : SmDG V) (V_s : Set V) (a b : V) : Prop :=
  b ∈ G.dirGraph.ancestralClosure V_s ∨ a ∈ G.dirGraph.ancestralClosure V_s

/-- Non-canonical DAG `\tilde{D}` obtained from `G.canDAG` by converting all special edges touching
`A := an_G(V_s)` into ordinary directed edges (`lemma_eq_tilde`, `le:tildeG`). -/
@[expose] noncomputable def tildeD {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) : CausalDAG V :=
  canDAGConv G (pTilde G V_s) (fun _ ↦ True)
    (isAcyclic_vis_conv hLift hCond.2.1 (pTilde G V_s) fun _ _ h ↦ h)

lemma mf_max {V : Type u} {G : SmDG V} (M : G.MargFaceType) :
    M.1 ∈ G.margSys.maximalFaces := (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp M.2).1

/-- Lemma `lemma_eq_tilde` (`supp_arXiv.tex:1232-1255`): `tildeD` is observationally (in fact
Observe&Do) equivalent to `G.canDAG`. -/
theorem tildeD_obsEquiv_canDAG {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsEquiv (tildeD G V_s hLift hCond) (G.canDAG hLift) α := by
  have hA₀ : ({ Adj := fun a b ↦ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ False) } :
      Digraph V).IsAcyclic := Digraph.Hom.isAcyclic_of_codomain
    { toFun := id, map_rel' := fun h ↦ h.elim id fun ⟨_, f⟩ ↦ f.elim }
    (G.isLiftable_iff_ordinaryDigraph_isAcyclic.mp hLift)
  have hConv := obsAndDoEquiv_canDAGConv_subset G (p₁ := pTilde G V_s) (p₂ := fun _ _ ↦ False)
    (pS := fun _ ↦ True) (fun _ _ f ↦ f.elim) (fun e _ _ ↦ by
      obtain ⟨B, hB, haB⟩ := G.selSys.exists_nonemptyMaxFaces_superset
        (G.isSpecialEdge_iff.mp e.2).2.1 (Set.singleton_nonempty _)
      exact ⟨⟨B, hB⟩, trivial, haB rfl⟩)
    (isAcyclic_vis_conv hLift hCond.2.1 (pTilde G V_s) fun _ _ h ↦ h) hA₀ α
  have hIso : (canDAGConv G (fun _ _ ↦ False) (fun _ ↦ True) hA₀).toCausalGraph.NonVisIso
      (G.canDAG hLift).toCausalGraph :=
    { equivM := Equiv.sumCongr (Equiv.subtypeUnivEquiv fun _ ↦ not_false) (Equiv.refl _)
      equivS := Equiv.sumCongr (Equiv.subtypeUnivEquiv fun _ ↦ not_false)
        (Equiv.subtypeUnivEquiv fun _ ↦ trivial)
      adj_iff := fun u w ↦ by
        rcases u with a | (e | M) | (e | B) <;> rcases w with b | (e' | M') | (e' | B') <;>
          try exact Iff.rfl
        · change G.IsOrdinaryEdge a b ↔ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ False); simp
        · change (e.1 = e'.1) ↔ e = e'; simp [Subtype.ext_iff] }
  exact (hConv.trans (obsAndDoEquiv_of_nonVisIso hIso α)).obsEquiv

lemma tildeD_vis_adj_iff {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) (a b : V)
    (h : b ∈ G.dirGraph.ancestralClosure V_s ∨ a ∈ G.dirGraph.ancestralClosure V_s) :
    (tildeD G V_s hLift hCond).graph.Adj (.vis a) (.vis b) ↔ G.dirGraph.Adj a b := by
  change (G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ pTilde G V_s a b)) ↔ G.dirGraph.Adj a b
  refine ⟨fun h1 ↦ h1.elim (fun ho ↦ (G.isOrdinaryEdge_iff.mp ho).1)
      (fun hs ↦ (G.isSpecialEdge_iff.mp hs.1).1), fun hab ↦ ?_⟩
  by_cases hsp : G.IsSpecialEdge a b
  · exact .inr ⟨hsp, h⟩
  · exact .inl (G.isOrdinaryEdge_iff.mpr ⟨hab, fun hs ↦ hsp (G.isSpecialEdge_iff.mpr
      ⟨hab, hs.1, hs.2⟩)⟩)

/-- Selected face vertex corresponding to `V_s` inside `tildeD`. -/
@[expose] def tildeSelFace {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) (hNe : V_s.Nonempty) :
    (tildeD G V_s hLift hCond).S :=
  Sum.inr ⟨⟨V_s, IndependenceSystem.mem_nonemptyMaxFaces_iff.mpr ⟨hCond.1, hNe⟩⟩, trivial⟩

/-- Ancestral characterization of `s₀` in `tildeD` (`le:tildeG`). -/
theorem tildeD_ancestors_sel {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) (hNe : V_s.Nonempty) :
    let s₀ : (tildeD G V_s hLift hCond).S := tildeSelFace G V_s hLift hCond hNe
    let A := G.dirGraph.ancestralClosure V_s
    (∀ a : V, (.vis a : (tildeD G V_s hLift hCond).Vertex) ∈
      (tildeD G V_s hLift hCond).toCausalGraph.ancestors {.sel s₀} ↔ a ∈ A) ∧
    (∀ e, (.marg (Sum.inl e) : (tildeD G V_s hLift hCond).Vertex) ∉
      (tildeD G V_s hLift hCond).toCausalGraph.ancestors {.sel s₀}) ∧
    (∀ M : G.MargFaceType, (.marg (Sum.inr M) : (tildeD G V_s hLift hCond).Vertex) ∈
      (tildeD G V_s hLift hCond).toCausalGraph.ancestors {.sel s₀} ↔ (M.1 ∩ A).Nonempty) ∧
    (∀ s : (tildeD G V_s hLift hCond).S, (.sel s : (tildeD G V_s hLift hCond).Vertex) ∈
      (tildeD G V_s hLift hCond).toCausalGraph.ancestors {.sel s₀} ↔ s = s₀) := by
  let s₀ := tildeSelFace G V_s hLift hCond hNe
  let A := G.dirGraph.ancestralClosure V_s
  have hVis : ∀ a : V, (.vis a : (tildeD G V_s hLift hCond).Vertex) ∈
      (tildeD G V_s hLift hCond).toCausalGraph.ancestors {.sel s₀} ↔ a ∈ A := by
    intro a; rw [CausalGraph.mem_ancestors_iff]; constructor
    · rintro ⟨_, rfl, hp⟩
      have hBack : ∀ {u w : (tildeD G V_s hLift hCond).Vertex},
          Relation.ReflTransGen (tildeD G V_s hLift hCond).graph.Adj u w →
          ((∃ b ∈ A, w = .vis b) ∨ w = .sel s₀) →
          ∀ x : V, u = .vis x → x ∈ A := by
        intro u w h'; induction h' with
        | refl =>
          rintro (⟨b, hbA, hw⟩ | hw) x hx
          · exact (CausalVertex.vis.inj (hx.symm.trans hw)) ▸ hbA
          · exact nomatch (hx.symm.trans hw)
        | @tail z _ h1' h2 ih =>
          intro hw x hx; refine ih ?_ x hx
          rcases hw with ⟨b, hbA, rfl⟩ | rfl
          · rcases z with a' | (e' | M') | s'
            · exact .inl ⟨a', mem_anc_step ((tildeD_vis_adj_iff G V_s hLift hCond a' b
                (.inl hbA)).mp h2) hbA, rfl⟩
            · exact (e'.2 (.inl ((h2 : b = e'.1.1.2) ▸ hbA))).elim
            · exfalso; cases h1' with
              | refl => exact nomatch hx
              | @tail y _ _ h0 => rcases y with _ | (_ | _) | _ <;> exact h0
            · exact h2.elim
          · rcases z with a' | (e' | M') | s' <;> try exact h2.elim
            exact .inl ⟨a', Digraph.subset_ancestralClosure G.dirGraph V_s h2, rfl⟩
      exact hBack hp (.inr rfl) a rfl
    · intro ha; refine ⟨.sel s₀, rfl, ?_⟩
      obtain ⟨v, hv, hpath⟩ := Digraph.mem_ancestralClosure_iff.mp ha
      have hLiftP : ∀ {x y : V}, Relation.ReflTransGen G.dirGraph.Adj x y → y ∈ A →
          Relation.ReflTransGen (tildeD G V_s hLift hCond).graph.Adj (.vis x) (.vis y) := by
        intro x y hp; induction hp with
        | refl => intro _; exact .refl
        | tail _ hpq ih =>
          intro hqA; exact .tail (ih (mem_anc_step hpq hqA))
            ((tildeD_vis_adj_iff G V_s hLift hCond _ _ (.inl hqA)).mpr hpq)
      exact .tail (hLiftP hpath (Digraph.subset_ancestralClosure G.dirGraph V_s hv)) hv
  refine ⟨hVis, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨_, rfl, hp⟩ := CausalGraph.mem_ancestors_iff.mp he
    rcases Relation.ReflTransGen.cases_head hp with h0 | ⟨y, h1, h2⟩
    · exact nomatch h0
    · rcases y with b | _ | (e' | B') <;> try exact h1.elim
      · exact e.2 (.inl ((h1 : b = e.1.1.2) ▸
          (hVis b).mp (CausalGraph.mem_ancestors_iff.mpr ⟨_, rfl, h2⟩)))
      · rcases Relation.ReflTransGen.cases_head h2 with h0 | ⟨z, hz, _⟩
        · exact nomatch h0
        · exact hz.elim
  · intro M; constructor
    · intro hM; obtain ⟨_, rfl, hp⟩ := CausalGraph.mem_ancestors_iff.mp hM
      rcases Relation.ReflTransGen.cases_head hp with h0 | ⟨y, h1, h2⟩
      · exact nomatch h0
      · rcases y with b | _ | _ <;> try exact h1.elim
        exact ⟨b, h1, (hVis b).mp (CausalGraph.mem_ancestors_iff.mpr ⟨_, rfl, h2⟩)⟩
    · rintro ⟨b, hbM, hbA⟩
      obtain ⟨_, rfl, hp⟩ := CausalGraph.mem_ancestors_iff.mp ((hVis b).mpr hbA)
      exact CausalGraph.mem_ancestors_iff.mpr ⟨_, rfl, .head
        (show (tildeD G V_s hLift hCond).graph.Adj (.marg (Sum.inr M)) (.vis b) from hbM) hp⟩
  · intro s; rw [CausalGraph.mem_ancestors_iff]; constructor
    · rintro ⟨_, rfl, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with h0 | ⟨y, h, _⟩
      · exact CausalVertex.sel.inj h0
      · rcases y with _ | _ | _ <;> exact h.elim
    · rintro rfl; exact ⟨_, rfl, .refl⟩

/-- Lemma `le:tildeG` (`supp_arXiv.tex:1256-1276`): unique marginalized parent per `v ∈ A` and
shared outside visible parents per district in `tildeD`. -/
theorem tildeD_district_prop {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) :
    let D := tildeD G V_s hLift hCond; let A := G.dirGraph.ancestralClosure V_s
    (∀ v ∈ A, ∀ m₁ m₂ : D.M, D.graph.Adj (.marg m₁) (.vis v) →
      D.graph.Adj (.marg m₂) (.vis v) → m₁ = m₂) ∧
    (∀ M : G.MargFaceType, (M.1 ∩ A).Nonempty → ∀ u v : V, u ∉ M.1 → v ∈ M.1 →
      D.graph.Adj (.vis u) (.vis v) → ∀ w ∈ M.1, D.graph.Adj (.vis u) (.vis w)) := by
  let A := G.dirGraph.ancestralClosure V_s
  refine ⟨fun v hv m₁ m₂ h₁ h₂ ↦ ?_, fun M hMA u v huM hvM huv w hwM ↦ ?_⟩
  · rcases m₁ with e₁ | M₁; · exact (e₁.2 (.inl ((h₁ : v = e₁.1.1.2) ▸ hv))).elim
    rcases m₂ with e₂ | M₂; · exact (e₂.2 (.inl ((h₂ : v = e₂.1.1.2) ▸ hv))).elim
    exact congrArg Sum.inr (Subtype.ext (hCond.2.2.2.1 M₁.1 (mf_max M₁) M₂.1 (mf_max M₂)
      ⟨v, h₁, hv⟩ ⟨v, h₂, hv⟩ ⟨v, h₁, h₂⟩))
  · have hGuv : G.dirGraph.Adj u v := huv.elim (fun ho ↦ (G.isOrdinaryEdge_iff.mp ho).1)
      (fun hs ↦ (G.isSpecialEdge_iff.mp hs.1).1)
    obtain ⟨z, hzM, hzA⟩ := hMA
    have huA : u ∈ A := mem_anc_step (hCond.2.2.2.2 M.1 (mf_max M) ⟨z, hzM, hzA⟩ u v huM hvM hGuv z
      hzM) hzA
    exact (tildeD_vis_adj_iff G V_s hLift hCond u w (.inr huA)).mpr
      (hCond.2.2.2.2 M.1 (mf_max M) ⟨z, hzM, hzA⟩ u v huM hvM hGuv w hwM)

/-! ### District-Grouped Topological Ordering (`lemma_topological_ordering`) -/

private noncomputable def tdBlk {V : Type u} (G : SmDG V) (V_s : Set V) (v : V) :
    G.MargFaceType ⊕ V :=
  let _ := Classical.propDecidable
  let A := G.dirGraph.ancestralClosure V_s
  if h : ∃ M : G.MargFaceType, v ∈ M.1 ∧ (M.1 ∩ A).Nonempty then .inl h.choose else .inr v

private noncomputable def tdBlockDigraph {V : Type u} (G : SmDG V) (V_s : Set V) :
    Digraph (G.MargFaceType ⊕ V) where
  Adj x y :=
    let A := G.dirGraph.ancestralClosure V_s
    x ≠ y ∧ ∃ u ∈ A, ∃ v ∈ A, tdBlk G V_s u = x ∧ tdBlk G V_s v = y ∧ G.dirGraph.Adj u v

private lemma tdBlk_eq {V : Type u} {G : SmDG V} {V_s : Set V}
    (hCond : G.SatisfiesRemoveSelConds V_s) {v : V} {M : G.MargFaceType} (hvM : v ∈ M.1)
    (hMA : (M.1 ∩ G.dirGraph.ancestralClosure V_s).Nonempty) : tdBlk G V_s v = .inl M := by
  let _ := Classical.propDecidable
  let A := G.dirGraph.ancestralClosure V_s
  dsimp only [tdBlk]; rw [dite_eq_left ⟨M, hvM, hMA⟩]
  have hch : ∃ M : G.MargFaceType, v ∈ M.1 ∧ (M.1 ∩ A).Nonempty := ⟨M, hvM, hMA⟩
  exact congrArg Sum.inl (Subtype.ext (hCond.2.2.2.1 _ (mf_max hch.choose) M.1 (mf_max M)
    hch.choose_spec.2 hMA ⟨v, hch.choose_spec.1, hvM⟩))

private lemma blockDigraph_isAcyclic {V : Type u} [Finite V] (G : SmDG V) (V_s : Set V)
    (hCond : G.SatisfiesRemoveSelConds V_s) : (tdBlockDigraph G V_s).IsAcyclic := by
  classical
  let A := G.dirGraph.ancestralClosure V_s
  have hLift : ∀ {x y : G.MargFaceType ⊕ V}, (tdBlockDigraph G V_s).Adj x y → ∀ v ∈ A,
      tdBlk G V_s v = y → ∃ u ∈ A, tdBlk G V_s u = x ∧ G.dirGraph.Adj u v := by
    intro x y ⟨hxy, u, huA, v', _, hbu, hbv', huv'⟩ v hvA hbv; refine ⟨u, huA, hbu, ?_⟩
    rcases y with M | w
    · have hvM : v ∈ M.1 := by
        dsimp only [tdBlk] at hbv; split_ifs at hbv with h
        exact (Sum.inl.inj hbv) ▸ h.choose_spec.1
      have hv'M : v' ∈ M.1 := by
        dsimp only [tdBlk] at hbv'; split_ifs at hbv' with h
        exact (Sum.inl.inj hbv') ▸ h.choose_spec.1
      exact hCond.2.2.2.2 M.1 (mf_max M) ⟨v, hvM, hvA⟩ u v' (fun huM ↦ hxy (hbu.symm.trans
        (tdBlk_eq hCond huM ⟨v, hvM, hvA⟩))) hv'M huv' v hvM
    · have hvw : v = w := by dsimp only [tdBlk] at hbv; split_ifs at hbv; exact Sum.inr.inj hbv
      have hv'w : v' = w := by dsimp only [tdBlk] at hbv'; split_ifs at hbv'; exact Sum.inr.inj hbv'
      exact (hv'w.trans hvw.symm) ▸ huv'
  have hStep : ∀ {x y}, Relation.TransGen (tdBlockDigraph G V_s).Adj x y → ∀ (v : V)
      (hvA : v ∈ A), tdBlk G V_s v = y → ∃ (u : V) (huA : u ∈ A), tdBlk G V_s u = x ∧
        Relation.TransGen (G.dirGraph.induce A).Adj ⟨u, huA⟩ ⟨v, hvA⟩ := by
    intro x y htr; induction htr with
    | single h => intro v hvA hbv; obtain ⟨u, huA, hbu, huv⟩ := hLift h v hvA hbv
                  exact ⟨u, huA, hbu, .single (Digraph.induce_adj.mpr huv)⟩
    | tail _ h2 ih =>
      intro v hvA hbv; obtain ⟨w, hwA, hbw, hwv⟩ := hLift h2 v hvA hbv
      obtain ⟨u, huA, hbu, huw⟩ := ih w hwA hbw
      exact ⟨u, huA, hbu, .tail huw (Digraph.induce_adj.mpr hwv)⟩
  rw [Digraph.isAcyclic_iff]; intro x hx
  have ⟨v₀, hv₀A, hbv₀⟩ : ∃ v ∈ A, tdBlk G V_s v = x := by
    cases hx with | single h | tail _ h =>
      obtain ⟨_, _, _, v, hvA, _, hbv, _⟩ := h; exact ⟨v, hvA, hbv⟩
  let next (v : {a : V // a ∈ A ∧ tdBlk G V_s a = x}) :
      {a : V // a ∈ A ∧ tdBlk G V_s a = x} :=
    ⟨(hStep hx v.1 v.2.1 v.2.2).choose, (hStep hx v.1 v.2.1 v.2.2).choose_spec.1,
      (hStep hx v.1 v.2.1 v.2.2).choose_spec.2.1⟩
  have hNextStep v : Relation.TransGen (G.dirGraph.induce A).Adj
      ⟨(next v).1, (next v).2.1⟩ ⟨v.1, v.2.1⟩ := (hStep hx v.1 v.2.1 v.2.2).choose_spec.2.2
  have hPowTr : ∀ k (v : {a : V // a ∈ A ∧ tdBlk G V_s a = x}),
      Relation.TransGen (G.dirGraph.induce A).Adj
        ⟨(next^[k + 1] v).1, (next^[k + 1] v).2.1⟩ ⟨v.1, v.2.1⟩ := by
    intro k; induction k with
    | zero => exact hNextStep
    | succ k ih =>
      intro v; rw [Function.iterate_succ_apply']
      exact (hNextStep (next^[k + 1] v)).trans (ih v)
  let f : ℕ → {a : V // a ∈ A ∧ tdBlk G V_s a = x} := fun n ↦ next^[n] ⟨v₀, hv₀A, hbv₀⟩
  obtain ⟨i, j, hlt, heq⟩ : ∃ i j, i < j ∧ f i = f j := by
    by_contra h; push Not at h
    let _ := Finite.of_injective f fun a b hab ↦ by
      rcases lt_trichotomy a b with h1 | rfl | h2
      · exact (h a b h1 hab).elim
      · rfl
      · exact (h b a h2 hab.symm).elim
    exact not_finite ℕ
  have hEqJ : next^[j - i - 1 + 1] (f i) = f j := by
    dsimp only [f]; rw [← Function.iterate_add_apply, show j - i - 1 + 1 + i = j by omega]
  have hEnd : (⟨(next^[j - i - 1 + 1] (f i)).1, (next^[j - i - 1 + 1] (f i)).2.1⟩ :
      {a : V // a ∈ A}) = ⟨(f i).1, (f i).2.1⟩ :=
    congrArg (fun z ↦ (⟨z.1, z.2.1⟩ : {a : V // a ∈ A})) (hEqJ.trans heq.symm)
  exact hCond.2.1.not_transGen_self ⟨(f i).1, (f i).2.1⟩ (hEnd ▸ hPowTr (j - i - 1) (f i))

/-- Lemma `lemma_topological_ordering` (`supp_arXiv.tex:1280-1315`): district-grouped ranking on
`(tildeD).Vertex`. -/
theorem tildeD_district_topological_ordering {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) :
    let D := tildeD G V_s hLift hCond; let A := G.dirGraph.ancestralClosure V_s
    ∃ rank : D.Vertex → ℕ,
      (∀ u ∈ A, ∀ v ∈ A, D.graph.Adj (.vis u) (.vis v) → rank (.vis u) < rank (.vis v)) ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → rank (.vis u) ≠ rank (.vis v)) ∧
      (∀ M : G.MargFaceType, ∀ v ∈ A, v ∈ M.1 → rank (.marg (Sum.inr M)) < rank (.vis v)) ∧
      (∀ M : G.MargFaceType, (M.1 ∩ A).Nonempty → ∀ u ∈ A, u ∉ M.1 →
        (∃ v ∈ M.1, G.dirGraph.Adj u v) → rank (.vis u) < rank (.marg (Sum.inr M))) := by
  classical
  let A := G.dirGraph.ancestralClosure V_s
  let _ : Fintype (Set V) := fintypeSet V
  let _ : Fintype G.MargFaceType := @Subtype.fintype (Set V) _ (Classical.decPred _) inferInstance
  have hBgA : (tdBlockDigraph G V_s).IsAcyclic := blockDigraph_isAcyclic G V_s hCond
  obtain ⟨τ, hτ⟩ := hBgA.exists_isTopologicalOrdering
  have hτLt := hBgA.isTopologicalOrdering_iff_adj_imp_lt.mp hτ
  obtain ⟨σ, hσ⟩ := hCond.2.1.exists_isTopologicalOrdering
  have hσLt := hCond.2.1.isTopologicalOrdering_iff_adj_imp_lt.mp hσ
  let N := Fintype.card {a : V // a ∈ A}
  have hltN : ∀ x : {a : V // a ∈ A}, (σ.symm x).val < N := fun x ↦ by
    convert (σ.symm x).2
  let rank : (tildeD G V_s hLift hCond).Vertex → ℕ
    | .vis v => if hv : v ∈ A then
        (τ.symm (tdBlk G V_s v)).val * (N + 1) + (σ.symm ⟨v, hv⟩).val + 1
      else 0
    | .marg (Sum.inr M) => (τ.symm (.inl M)).val * (N + 1)
    | _ => 0
  refine ⟨rank, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have hGuv := (tildeD_vis_adj_iff G V_s hLift hCond u v (.inl hv)).mp huv
    dsimp only [rank]; rw [dite_eq_left hu, dite_eq_left hv]
    by_cases hbe : tdBlk G V_s u = tdBlk G V_s v
    · rw [hbe]; have hlt := hσLt (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (Digraph.induce_adj.mpr hGuv); omega
    · have hblt := hτLt (u := tdBlk G V_s u) (v := tdBlk G V_s v)
        ⟨hbe, u, hu, v, hv, rfl, rfl, hGuv⟩
      have h1 := hltN ⟨u, hu⟩
      calc (τ.symm (tdBlk G V_s u)).val * (N + 1) + (σ.symm ⟨u, hu⟩).val + 1
          < (τ.symm (tdBlk G V_s u)).val * (N + 1) + (N + 1) := by omega
        _ = ((τ.symm (tdBlk G V_s u)).val + 1) * (N + 1) := by ring
        _ ≤ (τ.symm (tdBlk G V_s v)).val * (N + 1) := Nat.mul_le_mul_right _ hblt
        _ ≤ (τ.symm (tdBlk G V_s v)).val * (N + 1) + (σ.symm ⟨v, hv⟩).val + 1 := by omega
  · intro u hu v hv hne hEq
    dsimp only [rank] at hEq; rw [dite_eq_left hu, dite_eq_left hv] at hEq
    have h1 := hltN ⟨u, hu⟩; have h2 := hltN ⟨v, hv⟩
    have hq : (τ.symm (tdBlk G V_s u)).val = (τ.symm (tdBlk G V_s v)).val := by
      by_contra hneq; rcases lt_or_gt_of_ne hneq with hlt | hgt
      · have hmul : ((τ.symm (tdBlk G V_s u)).val + 1) * (N + 1) ≤
            (τ.symm (tdBlk G V_s v)).val * (N + 1) := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, one_mul] at hmul; omega
      · have hmul : ((τ.symm (tdBlk G V_s v)).val + 1) * (N + 1) ≤
            (τ.symm (tdBlk G V_s u)).val * (N + 1) := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, one_mul] at hmul; omega
    have hs : (σ.symm ⟨u, hu⟩).val = (σ.symm ⟨v, hv⟩).val := by rw [hq] at hEq; omega
    exact hne (congrArg Subtype.val (σ.symm.injective (Fin.ext hs)))
  · intro M v hv hvM; dsimp only [rank]
    rw [dite_eq_left hv, tdBlk_eq hCond hvM ⟨v, hvM, hv⟩]; omega
  · intro M hMA u huA huM ⟨v, hvM, huv⟩; obtain ⟨w, hwM, hwA⟩ := hMA
    have huw := hCond.2.2.2.2 M.1 (mf_max M) ⟨w, hwM, hwA⟩ u v huM hvM huv w hwM
    have hne : tdBlk G V_s u ≠ .inl M := fun heq ↦ by
      dsimp only [tdBlk] at heq; split_ifs at heq with h
      exact huM ((Sum.inl.inj heq) ▸ h.choose_spec.1)
    have hblt := hτLt (u := tdBlk G V_s u) (v := .inl M)
      ⟨hne, u, huA, w, hwA, rfl, tdBlk_eq hCond hwM ⟨w, hwM, hwA⟩, huw⟩
    dsimp only [rank]; rw [dite_eq_left huA]
    have h1 := hltN ⟨u, huA⟩
    calc (τ.symm (tdBlk G V_s u)).val * (N + 1) + (σ.symm ⟨u, huA⟩).val + 1
        < (τ.symm (tdBlk G V_s u)).val * (N + 1) + (N + 1) := by omega
      _ = ((τ.symm (tdBlk G V_s u)).val + 1) * (N + 1) := by ring
      _ ≤ (τ.symm (.inl M)).val * (N + 1) := Nat.mul_le_mul_right _ hblt

/-- Chosen district-grouped rank function on `(tildeD).Vertex`. -/
@[expose] noncomputable def tildeDRank {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) :
    (tildeD G V_s hLift hCond).Vertex → ℕ :=
  (tildeD_district_topological_ordering G V_s hLift hCond).choose

lemma tildeDRank_spec {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) :
    let D := tildeD G V_s hLift hCond; let A := G.dirGraph.ancestralClosure V_s
    let rank := tildeDRank G V_s hLift hCond
    (∀ u ∈ A, ∀ v ∈ A, D.graph.Adj (.vis u) (.vis v) → rank (.vis u) < rank (.vis v)) ∧
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → rank (.vis u) ≠ rank (.vis v)) ∧
    (∀ M : G.MargFaceType, ∀ v ∈ A, v ∈ M.1 → rank (.marg (Sum.inr M)) < rank (.vis v)) ∧
    (∀ M : G.MargFaceType, (M.1 ∩ A).Nonempty → ∀ u ∈ A, u ∉ M.1 →
      (∃ v ∈ M.1, G.dirGraph.Adj u v) → rank (.vis u) < rank (.marg (Sum.inr M))) :=
  (tildeD_district_topological_ordering G V_s hLift hCond).choose_spec

end Papers.arxiv_2509_20433

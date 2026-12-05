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

public import Papers.arxiv_2509_20433.ObsEquivTilde
public import Papers.arxiv_2509_20433.ObsEquivNoColliders
import Papers.arxiv_2509_20433.InvariancesExogMerge
import Papers.arxiv_2509_20433.InvariancesSpecial
import Papers.arxiv_2509_20433.InvariancesRedund
import Papers.arxiv_2509_20433.CompletenessDir
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Selected-Face Removal for smDGs (Shielded DAG and Proposition 9)

Formalizes the shielded auxiliary DAG `\tilde{D}^{shd}`, Appendix F.3 lemmas `lemma_eq_shielded`
and `le:remove-s-noncanon`, and Proposition 9 (`prop:smDG-split`) of `arXiv:2509.20433` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».tildeDSub`, `tildeDOp1`, `tildeDShdSub`, `tildeDShd`
- `Papers.«arxiv-2509.20433».tildeDShd_obsEquiv_tildeD`
- `Papers.«arxiv-2509.20433».tildeDShd_no_unshielded_colliders`
- `Papers.«arxiv-2509.20433».tildeD_obsEquiv_eraseSel`
- `Papers.«arxiv-2509.20433».obsEquiv_removeSelFace_of_smDGSplit`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, `subsec:remove-selected`: `prop:smDG-split`.
- `arXiv:2509.20433`, `supp_arXiv.tex`, `app_selected_removal2`: `lemma_eq_shielded`,
  `le:remove-s-noncanon`.

## Formalization notes

- None. Special edges touching `an_G(V_s)` are converted directly via
  `obsAndDoEquiv_toSpecialAt_core` in reverse, bypassing Proposition 8.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

private lemma ofKernels_visFun' {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {αM : G.M → Type (max u v)} [∀ m, Fintype (αM m)] [∀ m, Nonempty (αM m)]
    {αS : G.S → Type (max u v)} [∀ s, Fintype (αS s)] {zeroS visF margK selK hMarg hSel}
    (c : V) (pa) : (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg
      hSel).visFun c pa = visF c pa := by
  have h0 := (CausalParam.ofKernelsK_vis visF margK selK c pa (ULift.up (visF c pa))).symm.trans
    ((CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg hSel).K_vis_apply
      c pa (ULift.up (visF c pa)))
  rw [indEq_self] at h0; by_contra hne; exact one_ne_zero (h0.trans (indEq_of_ne (Ne.symm hne)))

/-- Sub-DAG of `tildeD` obtained by keeping only selected vertices satisfying `pS`. -/
@[expose] noncomputable def tildeDSub {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (pS : (tildeD G V_s hLift hCond).S → Prop) : CausalDAG V :=
  let D := tildeD G V_s hLift hCond; let _ := Classical.propDecidable
  let Sf := {s : D.S // pS s}
  let mv : CausalVertex V D.M Sf → D.Vertex := CausalVertex.mapNonVis id Subtype.val
  let g : Digraph (CausalVertex V D.M Sf) := ⟨fun u w ↦ D.graph.Adj (mv u) (mv w)⟩
  { M := D.M, S := Sf, graph := g, acyclic := Digraph.Hom.isAcyclic_of_codomain
      ({ toFun := mv, map_rel' := id } : Digraph.Hom g D.graph) D.acyclic }

/-- Result of Operation (i) on `tildeD` with selected vertices restricted by `pS`. -/
@[expose] noncomputable def tildeDOp1 {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (pS : (tildeD G V_s hLift hCond).S → Prop) : CausalDAG V :=
  let D := tildeD G V_s hLift hCond; let A := G.dirGraph.ancestralClosure V_s
  let r := tildeDRank G V_s hLift hCond; let _ := Classical.propDecidable
  let Sf := {s : D.S // pS s}
  let g : Digraph (CausalVertex V D.M Sf) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b) ∨
            (a ∈ A ∧ b ∈ A ∧ r (.vis a) < r (.vis b) ∧ ∃ M : G.MargFaceType, a ∈ M.1 ∧ b ∈ M.1)
        | .vis a, .sel s => D.graph.Adj (.vis a) (.sel s.1)
        | .marg m, .vis b => D.graph.Adj (.marg m) (.vis b)
        | .marg m, .sel s => D.graph.Adj (.marg m) (.sel s.1) | _, _ => False }
  { M := D.M, S := Sf, graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (D := { Adj := fun a b ↦ g.Adj (.vis a) (.vis b) })
      (fun u _ h ↦ by cases u <;> exact h) (fun _ w h ↦ by cases w <;> exact h) (by
        rw [Digraph.isAcyclic_iff]; intro v hcyc
        have hStep : ∀ {a b}, g.Adj (.vis a) (.vis b) → b ∈ A → a ∈ A ∧ r (.vis a) < r (.vis b) :=
          fun h hbA ↦ h.elim (fun hD ↦ by
              have haA := mem_anc_step
                ((tildeD_vis_adj_iff G V_s hLift hCond _ _ (.inl hbA)).mp hD) hbA
              exact ⟨haA, (tildeDRank_spec G V_s hLift hCond).1 _ haA _ hbA hD⟩)
            fun ⟨haA, _, hlt, _⟩ ↦ ⟨haA, hlt⟩
        have hTr : ∀ {x y : V}, Relation.TransGen (fun a b ↦ g.Adj (.vis a) (.vis b)) x y →
            y ∈ A → x ∈ A ∧ r (.vis x) < r (.vis y) := by
          intro x y hp; induction hp with
          | single h1 => exact hStep h1
          | tail _ h2 ih => intro hyA; obtain ⟨hzA, h2lt⟩ := hStep h2 hyA
                            obtain ⟨hxA, h1lt⟩ := ih hzA; exact ⟨hxA, h1lt.trans h2lt⟩
        by_cases hvA : v ∈ A
        · exact lt_irrefl _ (hTr hcyc hvA).2
        · have hOut : ∀ {x y : V}, Relation.TransGen (fun a b ↦ g.Adj (.vis a) (.vis b)) x y →
              Relation.TransGen (fun a b ↦ g.Adj (.vis a) (.vis b)) y x → x ∉ A →
              Relation.TransGen (fun a b ↦ D.graph.Adj (.vis a) (.vis b)) x y := by
            intro x y h1 h2 hx; induction h1 with
            | single h => exact .single (h.elim id fun ⟨hxA, _⟩ ↦ (hx hxA).elim)
            | tail h1' h2' ih =>
              exact .tail (ih (.head h2' h2)) (h2'.elim id fun ⟨hzA, _⟩ ↦
                (hx (hTr h1' hzA).1).elim)
          exact D.visDigraph_isAcyclic.not_transGen_self v
            ((hOut hcyc hcyc hvA).lift id fun _ _ h ↦ h)) fun _ _ h ↦ h }

/-- Result of Operations (i) and (ii) on `tildeD` with selected vertices restricted by `pS`. -/
@[expose] noncomputable def tildeDShdSub {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (pS : (tildeD G V_s hLift hCond).S → Prop) : CausalDAG V :=
  let D := tildeD G V_s hLift hCond; let D1 := tildeDOp1 G V_s hLift hCond pS
  let A := G.dirGraph.ancestralClosure V_s; let _ := Classical.propDecidable
  let g : Digraph (CausalVertex V D.M {s : D.S // pS s}) :=
    { Adj := fun u w ↦ D1.graph.Adj u w ∨ match u, w with
        | .vis a, .marg m => a ∈ A ∧ ∃ M : G.MargFaceType, m = Sum.inr M ∧ a ∉ M.1 ∧
            (M.1 ∩ A).Nonempty ∧ ∃ v ∈ M.1, G.dirGraph.Adj a v
        | _, _ => False }
  { M := D.M, S := {s : D.S // pS s}, graph := g
    acyclic := by
      let r := tildeDRank G V_s hLift hCond; let hr := tildeDRank_spec G V_s hLift hCond
      let P (x : CausalVertex V D.M {s : D.S // pS s}) : Prop := (∃ a ∈ A, x = .vis a) ∨
        (∃ M : G.MargFaceType, (M.1 ∩ A).Nonempty ∧ x = .marg (Sum.inr M))
      have hRank : ∀ {x y : CausalVertex V D.M {s : D.S // pS s}}, g.Adj x y → P y → P x ∧
          r (CausalVertex.mapNonVis id Subtype.val x) <
            r (CausalVertex.mapNonVis id Subtype.val y) := by
        intro x y hxy hy; rcases hy with ⟨b, hbA, rfl⟩ | ⟨M, hMA, rfl⟩
        · rcases x with a | (e | M') | s
          · rcases hxy with (hD | ⟨haA, _, hlt, _⟩) | hF
            · have haA := mem_anc_step
                ((tildeD_vis_adj_iff G V_s hLift hCond a b (.inl hbA)).mp hD) hbA
              exact ⟨.inl ⟨a, haA, rfl⟩, hr.1 a haA b hbA hD⟩
            · exact ⟨.inl ⟨a, haA, rfl⟩, hlt⟩
            · exact hF.elim
          · exact hxy.elim (fun h ↦ (e.2 (.inl ((h : b = e.1.1.2) ▸ hbA))).elim) False.elim
          · exact hxy.elim (fun hM' ↦ ⟨.inr ⟨M', ⟨b, hM', hbA⟩, rfl⟩, hr.2.2.1 M' b hbA hM'⟩)
              False.elim
          · exact hxy.elim False.elim False.elim
        · rcases hxy with h1 | h2
          · rcases x with _ | _ | _ <;> exact h1.elim
          · rcases x with a | _ | _ <;> try exact h2.elim
            obtain ⟨haA, M', hmEq, haNM, _, v, hvM', hav⟩ := h2
            have hM' : M' = M := Sum.inr.inj hmEq.symm
            rw [hM'] at haNM hvM'
            exact ⟨.inl ⟨a, haA, rfl⟩, hr.2.2.2 M hMA a haA haNM ⟨v, hvM', hav⟩⟩
      have hTr : ∀ {x y : CausalVertex V D.M {s : D.S // pS s}},
          Relation.TransGen g.Adj x y → P y → P x ∧
          r (CausalVertex.mapNonVis id Subtype.val x) <
            r (CausalVertex.mapNonVis id Subtype.val y) := by
        intro x y hp; induction hp with
        | single h1 => exact hRank h1
        | tail _ h2 ih => intro hy; obtain ⟨hz, hlt2⟩ := hRank h2 hy
                          obtain ⟨hx, hlt1⟩ := ih hz; exact ⟨hx, hlt1.trans hlt2⟩
      rw [Digraph.isAcyclic_iff]; intro v hcyc
      by_cases hv : P v; · exact lt_irrefl _ (hTr hcyc hv).2
      · have hNo : ∀ {x y : CausalVertex V D.M {s : D.S // pS s}},
            Relation.TransGen g.Adj x y → Relation.TransGen g.Adj y x →
            ¬ P x → Relation.TransGen D1.graph.Adj x y := by
          intro x y h1 h2 hx; induction h1 with
          | @single z h =>
            refine .single (h.elim id fun h' ↦ False.elim ?_)
            rcases x with a | _ | _ <;> rcases z with _ | m | _ <;> try exact h'
            exact hx (.inl ⟨a, h'.1, rfl⟩)
          | @tail b c h1' h2' ih =>
            refine .tail (ih (.head h2' h2)) (h2'.elim id fun h' ↦ False.elim ?_)
            rcases b with a | _ | _ <;> rcases c with _ | m | _ <;> try exact h'
            exact hx (hTr h1' (.inl ⟨a, h'.1, rfl⟩)).1
        exact D1.acyclic.not_transGen_self v (hNo hcyc hcyc hv) }

/-- Shielded DAG `\tilde{D}^{shd}` (`lemma_eq_shielded`, `supp_arXiv.tex:1318-1370`). -/
@[expose] noncomputable def tildeDShd {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) : CausalDAG V :=
  tildeDShdSub G V_s hLift hCond (fun _ ↦ True)

private lemma tildeD_sub_obsEquiv_op1 {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (pS : (tildeD G V_s hLift hCond).S → Prop) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsEquiv (tildeDSub G V_s hLift hCond pS) (tildeDOp1 G V_s hLift hCond pS) α := by
  classical
  let D := tildeD G V_s hLift hCond; let A := G.dirGraph.ancestralClosure V_s
  let r := tildeDRank G V_s hLift hCond
  let D0 := tildeDSub G V_s hLift hCond pS; let D1 := tildeDOp1 G V_s hLift hCond pS
  let ι : D0.toCausalGraph.SubgraphEmbedding D1.toCausalGraph :=
    ⟨⟨(id : D.M → D.M), fun _ _ h ↦ h⟩,
      ⟨(id : {s : D.S // pS s} → {s : D.S // pS s}), fun _ _ h ↦ h⟩, fun {u w} h ↦ by
        rcases u with a | (e | M) | s <;> rcases w with b | m' | s' <;>
          first | exact .inl h | exact h⟩
  refine obsEquiv_iff.mpr (Set.Subset.antisymm
    (obsDominates_iff.mp (obsDominates_of_isSubgraph ι α)) (fun p hp ↦ ?_))
  obtain ⟨P, hsel, rfl⟩ := mem_smoModel_iff.mp hp
  have hDP := tildeD_district_prop G V_s hLift hCond
  have hStepIn (M : G.MargFaceType) (z : V) (hzA : z ∈ A) (hzM : z ∈ M.1) (a : V)
      (h : D1.graph.Adj (.vis a) (.vis z)) :
      (a ∈ M.1 → r (.vis a) < r (.vis z) ∧ a ∈ A) ∧
      (a ∉ M.1 → D.graph.Adj (.vis a) (.vis z)) := by
    refine ⟨fun _ ↦ h.elim (fun hD ↦ by
        have haA := mem_anc_step ((tildeD_vis_adj_iff G V_s hLift hCond a z (.inl hzA)).mp hD) hzA
        exact ⟨(tildeDRank_spec G V_s hLift hCond).1 a haA z hzA hD, haA⟩)
      fun ⟨haA, _, hlt, _⟩ ↦ ⟨hlt, haA⟩, fun haNM ↦ h.elim id fun ⟨_, _, _, M', haM', hzM'⟩ ↦ ?_⟩
    have hEq := hCond.2.2.2.1 M'.1 (mf_max M') M.1 (mf_max M) ⟨z, hzM', hzA⟩ ⟨z, hzM, hzA⟩
      ⟨z, hzM', hzM⟩
    exact (haNM (hEq ▸ haM')).elim
  let evalF (M : G.MargFaceType) (w : V) (hwA : w ∈ A) (hwM : w ∈ M.1)
      (pa0 : ∀ u : D0.graph.inNeighborSet (.vis w), P.vertexSpace u.1) :
      ∀ z : V, z ∈ A → z ∈ M.1 → α z :=
    WellFounded.fix (InvImage.wf (fun z : V ↦ r (.vis z)) wellFounded_lt) fun z rec hzA hzM ↦
      P.visFun z fun ⟨u, hu⟩ ↦ match hU : u with
        | .vis a => if hIn : a ∈ M.1 then
            have hlt := (hStepIn M z hzA hzM a (Digraph.mem_inNeighborSet_iff.mp (hU ▸ hu))).1 hIn
            ULift.up (rec a hlt.1 hlt.2 hIn)
          else
            have haz := (hStepIn M z hzA hzM a (Digraph.mem_inNeighborSet_iff.mp (hU ▸ hu))).2 hIn
            pa0 ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr
              (hDP.2 M ⟨z, hzM, hzA⟩ a z hIn hzM haz w hwM)⟩
        | .marg m =>
            have hm : m = .inr M := hDP.1 z hzA m (.inr M)
              (Digraph.mem_inNeighborSet_iff.mp hu) hzM
            hm ▸ pa0 ⟨.marg (.inr M), Digraph.mem_inNeighborSet_iff.mpr hwM⟩
        | .sel _ => False.elim (Digraph.mem_inNeighborSet_iff.mp hu)
  have hEvalFix (M : G.MargFaceType) (w : V) (hwA : w ∈ A) (hwM : w ∈ M.1)
      (xV : ∀ a, α a) (xM : ∀ m, P.αM m) (z : V) (hzA : z ∈ A) (hzM : z ∈ M.1)
      (hprev : ∀ y, r (.vis y) < r (.vis z) → y ∈ A → y ∈ M.1 →
        xV y = P.visFun y (fun u ↦ P.mkAssign xV xM P.zeroS u.1)) :
      evalF M w hwA hwM (fun u ↦ P.mkAssign xV xM P.zeroS u.1) z hzA hzM =
        P.visFun z (fun u ↦ P.mkAssign xV xM P.zeroS u.1) := by
    revert hzA hzM hprev
    refine WellFounded.induction (C := fun z ↦ ∀ (hzA : z ∈ A) (hzM : z ∈ M.1),
      (∀ y, r (.vis y) < r (.vis z) → y ∈ A → y ∈ M.1 →
        xV y = P.visFun y (fun u ↦ P.mkAssign xV xM P.zeroS u.1)) →
      evalF M w hwA hwM (fun u ↦ P.mkAssign xV xM P.zeroS u.1) z hzA hzM =
        P.visFun z (fun u ↦ P.mkAssign xV xM P.zeroS u.1))
      (InvImage.wf (fun q : V ↦ r (.vis q)) wellFounded_lt) z ?_
    intro z ih hzA hzM hprev; dsimp only [evalF]; rw [WellFounded.fix_eq]
    congr 1; funext ⟨u, hu⟩; cases u with
    | vis a =>
      dsimp only; split_ifs with hIn
      · rw [P.mkAssign_vis]; congr 1
        have hlt := (hStepIn M z hzA hzM a (Digraph.mem_inNeighborSet_iff.mp hu)).1 hIn
        exact (ih a hlt.1 hlt.2 hIn fun y hylt ↦ hprev y (hylt.trans hlt.1)).trans
          (hprev a hlt.1 hlt.2 hIn).symm
      · rfl
    | marg m =>
      dsimp only
      have hm : m = .inr M := hDP.1 z hzA m (.inr M) (Digraph.mem_inNeighborSet_iff.mp hu) hzM
      subst hm; rfl
    | sel _ => exact False.elim (Digraph.mem_inNeighborSet_iff.mp hu)
  let visF0 (w : V) (pa0 : ∀ u : D0.graph.inNeighborSet (.vis w), P.vertexSpace u.1) : α w :=
    if h : w ∈ A ∧ ∃ M : G.MargFaceType, w ∈ M.1 then
      evalF h.2.choose w h.1 h.2.choose_spec pa0 w h.1 h.2.choose_spec
    else P.visFun w fun ⟨u, hu⟩ ↦ pa0 ⟨u, Digraph.mem_inNeighborSet_iff.mpr (by
      rcases u with a | m | s
      · exact (Digraph.mem_inNeighborSet_iff.mp hu).elim id fun ⟨_, hwA, _, M, _, hwM⟩ ↦
          (h ⟨hwA, M, hwM⟩).elim
      · exact Digraph.mem_inNeighborSet_iff.mp hu
      · exact (Digraph.mem_inNeighborSet_iff.mp hu).elim)⟩
  have hD1_marg {m : D0.M} (u : D0.Vertex)
      (hu : u ∈ D1.graph.inNeighborSet (.marg m)) : u ∈ D0.graph.inNeighborSet (.marg m) := by
    exfalso; cases u <;> exact Digraph.mem_inNeighborSet_iff.mp hu
  have hD1_sel {s : D0.S} (u : D0.Vertex)
      (hu : u ∈ D1.graph.inNeighborSet (.sel s)) : u ∈ D0.graph.inNeighborSet (.sel s) := by
    cases u <;> exact Digraph.mem_inNeighborSet_iff.mp hu
  let _ : ∀ m : D0.M, Fintype (P.αM m) := P.instFintypeαM
  let _ : ∀ m : D0.M, Nonempty (P.αM m) := P.instNonemptyαM
  let _ : ∀ s : D0.S, Fintype (P.αS s) := P.instFintypeαS
  let P0 : CausalParam D0.toCausalGraph α := CausalParam.ofKernels P.αM P.αS P.zeroS visF0
    (fun m pa ↦ P.K (.marg m) fun u ↦ pa ⟨u.1, hD1_marg u.1 u.2⟩)
    (fun s pa ↦ P.K (.sel s) fun u ↦ pa ⟨u.1, hD1_sel u.1 u.2⟩)
    (fun m _ ↦ P.isCPT (.marg m) _) (fun s _ ↦ P.isCPT (.sel s) _)
  have hP0_v a pa : P0.visFun a pa = visF0 a pa := ofKernels_visFun' a pa
  have hP0_m (m : D0.M) xV xM (x : P.αM m) :
      P0.K (.marg m) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) x =
        P.K (.marg m) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) x :=
    CausalParam.ofKernelsK_marg ..
  have hP0_s (s : D0.S) xV xM (x : P.αS s) :
      P0.K (.sel s) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) x =
        P.K (.sel s) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) x :=
    CausalParam.ofKernelsK_sel ..
  have hVisEquiv (xV : ∀ a, α a) (xM : ∀ m, P.αM m) :
      (∀ z : V, xV z = P.visFun z (fun u ↦ P.mkAssign xV xM P.zeroS u.1)) ↔
      (∀ z : V, xV z = visF0 z (fun u ↦ P.mkAssign xV xM P.zeroS u.1)) := by
    refine ⟨fun hP z ↦ ?_, fun h0 ↦ ?_⟩
    · dsimp only [visF0]; split_ifs with hz
      · exact (hP z).trans (hEvalFix hz.2.choose z hz.1 hz.2.choose_spec xV xM z hz.1
          hz.2.choose_spec fun y _ _ _ ↦ hP y).symm
      · exact hP z
    · have hA : ∀ z : V, z ∈ A → xV z = P.visFun z (fun u ↦ P.mkAssign xV xM P.zeroS u.1) := by
        intro z
        refine WellFounded.induction (C := fun z ↦ z ∈ A →
          xV z = P.visFun z (fun u ↦ P.mkAssign xV xM P.zeroS u.1))
          (InvImage.wf (fun q : V ↦ r (.vis q)) wellFounded_lt) z ?_
        intro z ih hzA; have hz0 := h0 z; dsimp only [visF0] at hz0; split_ifs at hz0 with hz
        · exact hz0.trans (hEvalFix hz.2.choose z hz.1 hz.2.choose_spec xV xM z hz.1
            hz.2.choose_spec fun y hlt hyA _ ↦ ih y hlt hyA)
        · exact hz0
      intro z; by_cases hzA : z ∈ A; · exact hA z hzA
      · have hz0 := h0 z; dsimp only [visF0] at hz0; rw [dite_eq_right fun h ↦ hzA h.1] at hz0
        exact hz0
  have hDist := smoDist_eq_of_smoJointWeight_smul P P0 one_pos fun xV ↦ by
    rw [one_mul, smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun xM _ ↦ ?_
    let xM₀ : ∀ m : D0.M, P0.αM m := xM
    have hasg (w : D0.Vertex) : P0.mkAssign xV xM₀ P0.zeroS w =
        P.mkAssign xV xM P.zeroS (w : D1.Vertex) := by
      rcases w with a | m | s
      · exact (P0.mkAssign_vis ..).trans (P.mkAssign_vis ..).symm
      · exact (P0.mkAssign_marg ..).trans (P.mkAssign_marg ..).symm
      · exact (P0.mkAssign_sel ..).trans (P.mkAssign_sel ..).symm
    have hPaEq (w : D0.Vertex) :
        (fun u : D0.graph.inNeighborSet w ↦ P0.mkAssign xV xM₀ P0.zeroS u.1) =
        fun u : D0.graph.inNeighborSet w ↦ P.mkAssign xV xM P.zeroS u.1 :=
      funext fun u ↦ hasg u.1
    rw [bayesianJointDist_apply, bayesianJointDist_apply, prod_causalVertex, prod_causalVertex]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_
      (Finset.prod_congr rfl fun m _ ↦ by
        let m₀ : D0.M := m
        rw [P.mkAssign_marg, show P0.mkAssign xV xM P0.zeroS (.marg m) = xM₀ m₀ from
          P0.mkAssign_marg xV xM₀ P0.zeroS m₀, hPaEq (.marg m₀)]
        exact (hP0_m m₀ xV xM (xM m)).symm))
      (Finset.prod_congr rfl fun s _ ↦ by
        let s₀ : D0.S := s
        rw [P.mkAssign_sel, show P0.mkAssign xV xM P0.zeroS (.sel s) = P0.zeroS s₀ from
          P0.mkAssign_sel xV xM₀ P0.zeroS s₀, hPaEq (.sel s₀)]
        exact (hP0_s s₀ xV xM (P.zeroS s)).symm)
    by_cases hall : ∀ a : V, xV a = P.visFun a (fun u ↦ P.mkAssign xV xM P.zeroS u.1)
    · have hall0 := (hVisEquiv xV xM).mp hall
      refine (Finset.prod_eq_one fun a _ ↦ by
        rw [P.mkAssign_vis, P.K_vis_apply, hall a, indEq_self]).trans
        (Finset.prod_eq_one fun a _ ↦ by
          rw [show P0.mkAssign xV xM P0.zeroS (.vis a) = ULift.up (xV a) from
            P0.mkAssign_vis xV xM₀ P0.zeroS a, P0.K_vis_apply, hP0_v, hPaEq (.vis a),
            hall0 a, indEq_self]).symm
    · have hall0 : ¬ ∀ a : V, xV a = visF0 a (fun u ↦ P.mkAssign xV xM P.zeroS u.1) :=
        fun h ↦ hall ((hVisEquiv xV xM).mpr h)
      push Not at hall hall0; obtain ⟨a₁, ha₁⟩ := hall; obtain ⟨a₂, ha₂⟩ := hall0
      rw [Finset.prod_eq_zero (Finset.mem_univ a₁) (by
          rw [P.mkAssign_vis, P.K_vis_apply, indEq_of_ne ha₁]),
        Finset.prod_eq_zero (Finset.mem_univ a₂) (by
          rw [show P0.mkAssign xV xM P0.zeroS (.vis a₂) = ULift.up (xV a₂) from
            P0.mkAssign_vis xV xM₀ P0.zeroS a₂, P0.K_vis_apply, hP0_v, hPaEq (.vis a₂),
            indEq_of_ne ha₂])]
  exact mem_smoModel_iff.mpr ⟨P0, hDist.1.mp hsel, hDist.2⟩

private lemma exog_tildeDShdSub_eq {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (pS : (tildeD G V_s hLift hCond).S → Prop) :
    Nonempty ((exog (tildeDShdSub G V_s hLift hCond pS)).toCausalGraph.NonVisIso
      (tildeDOp1 G V_s hLift hCond pS).toCausalGraph) := by
  let DShd := tildeDShdSub G V_s hLift hCond pS; let D1 := tildeDOp1 G V_s hLift hCond pS
  let A := G.dirGraph.ancestralClosure V_s
  have hAux (u w : DShd.Vertex) : D1.graph.Adj u w ↔ (exog DShd).graph.Adj u w := by
    rw [exog_adj]
    have hStep : ∀ {x y : DShd.Vertex}, DShd.graph.Adj x y → (∃ m, y = .marg m) →
        ∃ a ∈ A, x = .vis a ∧ ∃ M : G.MargFaceType, y = .marg (Sum.inr M) ∧
          a ∉ M.1 ∧ (M.1 ∩ A).Nonempty ∧ ∃ v ∈ M.1, G.dirGraph.Adj a v := by
      rintro x y hxy ⟨m, rfl⟩
      rcases hxy with h1 | h2
      · rcases x with _ | _ | _ <;> exact h1.elim
      · rcases x with a | _ | _ <;> try exact h2.elim
        rcases h2 with ⟨haA, M', hmEq, rest⟩; cases hmEq
        exact ⟨a, haA, rfl, M', rfl, rest⟩
    constructor
    · intro h1; refine ⟨?_, .inl (.inl h1)⟩
      intro m hm; subst hm; rcases u with _ | _ | _ <;> exact h1.elim
    · rintro ⟨hNM, hD | ⟨m₁, m₂, hum, hrt, hmw⟩⟩
      · rcases hD with h1 | h2; · exact h1
        · rcases u with a | _ | _ <;> rcases w with _ | m | _ <;> try exact h2.elim
          exact (hNM m rfl).elim
      · have hEq : m₁ = m₂ := by
          induction hrt with | refl => rfl | tail _ h _ => exact h.elim False.elim False.elim
        subst hEq
        obtain ⟨a, haA, rfl, M, hmEq, haNM, hMA, v, hvM, hav⟩ := hStep hum ⟨m₁, rfl⟩
        obtain rfl : m₁ = Sum.inr M := CausalVertex.marg.inj hmEq
        have hOutM : D1.graph.Adj (.marg (Sum.inr M)) w :=
          hmw.elim id fun h2 ↦ by cases w <;> exact h2.elim
        rcases w with b | m' | s
        · exact .inl ((tildeD_vis_adj_iff G V_s hLift hCond a b (.inr haA)).mpr
            (hCond.2.2.2.2 M.1 (mf_max M) hMA a v haNM hvM hav b hOutM))
        · exact (hNM m' rfl).elim
        · exact False.elim hOutM
  exact ⟨{ equivM := Equiv.refl _
           equivS := Equiv.refl _
           adj_iff := fun u w ↦ by cases u <;> cases w <;> exact hAux _ _ }⟩

/-- Lemma `lemma_eq_shielded` (equivalence part, `supp_arXiv.tex:1318-1370`): `tildeDShd` is
observationally equivalent to `tildeD`. -/
theorem tildeDShd_obsEquiv_tildeD {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsEquiv (tildeDShd G V_s hLift hCond) (tildeD G V_s hLift hCond) α := by
  have h1 := ((obsAndDoEquiv_exog (tildeDShd G V_s hLift hCond) α).trans
    (obsAndDoEquiv_of_nonVisIso (exog_tildeDShdSub_eq G V_s hLift hCond (fun _ ↦ True)).some
      α)).obsEquiv
  have h2 := tildeD_sub_obsEquiv_op1 G V_s hLift hCond (fun _ ↦ True) α
  have hIso : Nonempty ((tildeD G V_s hLift hCond).toCausalGraph.NonVisIso
      (tildeDSub G V_s hLift hCond (fun _ ↦ True)).toCausalGraph) :=
    ⟨{ equivM := Equiv.refl _, equivS := (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm,
       adj_iff := fun u w ↦ by rcases u with _ | _ | _ <;> rcases w with _ | _ | _ <;> rfl }⟩
  rw [obsEquiv_iff] at h1 h2 ⊢; rw [h1, ← h2]
  exact (obsEquiv_iff.mp (obsEquiv_of_nonVisIso hIso.some α)).symm

/-- Lemma `lemma_eq_shielded` (no-unshielded-colliders part, `supp_arXiv.tex:1318-1370`):
`tildeDShd` has no unshielded colliders on `an_{tildeDShd}(s₀)`. -/
theorem tildeDShd_no_unshielded_colliders {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) (hNe : V_s.Nonempty) :
    let s₀ : (tildeDShd G V_s hLift hCond).S := ⟨tildeSelFace G V_s hLift hCond hNe, trivial⟩
    (tildeDShd G V_s hLift hCond).toCausalGraph.HasNoUnshieldedCollidersOn
      ((tildeDShd G V_s hLift hCond).toCausalGraph.ancestors {.sel s₀}) := by
  dsimp only
  let s₀ : (tildeDShd G V_s hLift hCond).S := ⟨tildeSelFace G V_s hLift hCond hNe, trivial⟩
  let A := G.dirGraph.ancestralClosure V_s
  have hAncChar : ∀ x ∈ (tildeDShd G V_s hLift hCond).toCausalGraph.ancestors {.sel s₀},
      (∃ a ∈ A, x = .vis a) ∨
      (∃ M : G.MargFaceType, (M.1 ∩ A).Nonempty ∧ x = .marg (Sum.inr M)) ∨ x = .sel s₀ := by
    intro x hx; obtain ⟨_, rfl, hp⟩ := CausalGraph.mem_ancestors_iff.mp hx
    have hBack : ∀ {u w : (tildeDShd G V_s hLift hCond).Vertex},
        Relation.ReflTransGen (tildeDShd G V_s hLift hCond).graph.Adj u w →
        ((∃ a ∈ A, w = .vis a) ∨
          (∃ M : G.MargFaceType, (M.1 ∩ A).Nonempty ∧ w = .marg (Sum.inr M)) ∨ w = .sel s₀) →
        (∃ a ∈ A, u = .vis a) ∨
          (∃ M : G.MargFaceType, (M.1 ∩ A).Nonempty ∧ u = .marg (Sum.inr M)) ∨ u = .sel s₀ := by
      intro u w h'; induction h' with
      | refl => exact id
      | @tail y _ _ h2 ih =>
        intro hw; refine ih ?_; rcases hw with ⟨b, hbA, rfl⟩ | ⟨M, hMA, rfl⟩ | rfl
        · rcases y with a | (e | M') | s
          · rcases h2 with (hD | ⟨haA, _⟩) | hF
            · exact .inl ⟨a, mem_anc_step ((tildeD_vis_adj_iff G V_s hLift hCond a b
                (.inl hbA)).mp hD) hbA, rfl⟩
            · exact .inl ⟨a, haA, rfl⟩
            · exact hF.elim
          · exact h2.elim (fun h ↦ (e.2 (.inl ((h : b = e.1.1.2) ▸ hbA))).elim) False.elim
          · exact h2.elim (fun h ↦ .inr (.inl ⟨M', ⟨b, h, hbA⟩, rfl⟩)) False.elim
          · exact h2.elim False.elim False.elim
        · rcases y with a | _ | _ <;> try exact h2.elim False.elim False.elim
          exact h2.elim False.elim fun h2' ↦ .inl ⟨a, h2'.1, rfl⟩
        · rcases y with a | (e | M') | s <;> try exact h2.elim False.elim False.elim
          exact h2.elim (fun h ↦ .inl ⟨a, Digraph.subset_ancestralClosure G.dirGraph V_s h, rfl⟩)
            False.elim
    exact hBack hp (.inr (.inr rfl))
  have hPair : ∀ a b : V, a ∈ A → b ∈ A → a ≠ b →
      ((∃ c ∈ A, G.dirGraph.Adj a c ∧ G.dirGraph.Adj b c) ∨ (∃ B ∈ G.selSys, a ∈ B ∧ b ∈ B)) →
      (tildeDShd G V_s hLift hCond).graph.Adj (.vis a) (.vis b) ∨
        (tildeDShd G V_s hLift hCond).graph.Adj (.vis b) (.vis a) := by
    intro a b haA hbA hne hcond
    rcases hCond.2.2.1 a haA b hbA hne hcond with hab | hba | ⟨B, hB, haB, hbB⟩
    · exact .inl (Or.inl (Or.inl ((tildeD_vis_adj_iff G V_s hLift hCond a b (.inl hbA)).mpr hab)))
    · exact .inr (Or.inl (Or.inl ((tildeD_vis_adj_iff G V_s hLift hCond b a (.inl haA)).mpr hba)))
    · obtain ⟨M, hM, hBM⟩ := G.margSys.exists_nonemptyMaxFaces_superset hB ⟨a, haB⟩
      rcases lt_or_gt_of_ne ((tildeDRank_spec G V_s hLift hCond).2.1 a haA b hbA hne) with hlt | hgt
      · exact .inl (Or.inl (Or.inr ⟨haA, hbA, hlt, ⟨M, hM⟩, hBM haB, hBM hbB⟩))
      · exact .inr (Or.inl (Or.inr ⟨hbA, haA, hgt, ⟨M, hM⟩, hBM hbB, hBM haB⟩))
  intro z hz u₁ u₂ h1 h2 hne
  rcases hAncChar z hz with ⟨c, hcA, rfl⟩ | ⟨M, hMA, rfl⟩ | rfl
  · have hV : ∀ u, (tildeDShd G V_s hLift hCond).graph.Adj u (.vis c) → (∃ a ∈ A, u = .vis a) ∨
        (∃ M : G.MargFaceType, (M.1 ∩ A).Nonempty ∧ c ∈ M.1 ∧ u = .marg (Sum.inr M)) := by
      intro u hu; rcases u with a | (e | M') | s
      · rcases hu with (hD | ⟨haA, _⟩) | hF
        · exact .inl ⟨a, mem_anc_step ((tildeD_vis_adj_iff G V_s hLift hCond a c
            (.inl hcA)).mp hD) hcA, rfl⟩
        · exact .inl ⟨a, haA, rfl⟩
        · exact hF.elim
      · exact hu.elim (fun h ↦ (e.2 (.inl ((h : c = e.1.1.2) ▸ hcA))).elim) False.elim
      · exact hu.elim (fun h ↦ .inr ⟨M', ⟨c, h, hcA⟩, h, rfl⟩) False.elim
      · exact hu.elim False.elim False.elim
    rcases hV u₁ h1 with ⟨a₁, ha₁A, rfl⟩ | ⟨M₁, hM₁A, hcM₁, rfl⟩ <;>
      rcases hV u₂ h2 with ⟨a₂, ha₂A, rfl⟩ | ⟨M₂, hM₂A, hcM₂, rfl⟩
    · have hne' : a₁ ≠ a₂ := fun h ↦ hne (congrArg _ h)
      have hEdge : ∀ a, (tildeDShd G V_s hLift hCond).graph.Adj (.vis a) (.vis c) →
          G.dirGraph.Adj a c ∨ ∃ M : G.MargFaceType, a ∈ M.1 ∧ c ∈ M.1 := fun a ha ↦
        ha.elim (fun h' ↦ h'.elim (fun hD ↦ .inl ((tildeD_vis_adj_iff G V_s hLift hCond a c
          (.inl hcA)).mp hD)) fun ⟨_, _, _, M, h⟩ ↦ .inr ⟨M, h⟩) False.elim
      rcases hEdge a₁ h1 with hG1 | ⟨M₁, ha₁M₁, hcM₁⟩ <;>
        rcases hEdge a₂ h2 with hG2 | ⟨M₂, ha₂M₂, hcM₂⟩
      · exact hPair a₁ a₂ ha₁A ha₂A hne' (.inl ⟨c, hcA, hG1, hG2⟩)
      · by_cases ha₁M₂ : a₁ ∈ M₂.1
        · rcases lt_or_gt_of_ne ((tildeDRank_spec G V_s hLift hCond).2.1 a₁ ha₁A a₂ ha₂A hne')
            with hlt | hgt
          · exact .inl (Or.inl (Or.inr ⟨ha₁A, ha₂A, hlt, M₂, ha₁M₂, ha₂M₂⟩))
          · exact .inr (Or.inl (Or.inr ⟨ha₂A, ha₁A, hgt, M₂, ha₂M₂, ha₁M₂⟩))
        · exact .inl (Or.inl (Or.inl ((tildeD_vis_adj_iff G V_s hLift hCond a₁ a₂ (.inl ha₂A)).mpr
            (hCond.2.2.2.2 M₂.1 (mf_max M₂) ⟨c, hcM₂, hcA⟩ a₁ c ha₁M₂ hcM₂ hG1 a₂ ha₂M₂))))
      · by_cases ha₂M₁ : a₂ ∈ M₁.1
        · rcases lt_or_gt_of_ne ((tildeDRank_spec G V_s hLift hCond).2.1 a₁ ha₁A a₂ ha₂A hne')
            with hlt | hgt
          · exact .inl (Or.inl (Or.inr ⟨ha₁A, ha₂A, hlt, M₁, ha₁M₁, ha₂M₁⟩))
          · exact .inr (Or.inl (Or.inr ⟨ha₂A, ha₁A, hgt, M₁, ha₂M₁, ha₁M₁⟩))
        · exact .inr (Or.inl (Or.inl ((tildeD_vis_adj_iff G V_s hLift hCond a₂ a₁ (.inl ha₁A)).mpr
            (hCond.2.2.2.2 M₁.1 (mf_max M₁) ⟨c, hcM₁, hcA⟩ a₂ c ha₂M₁ hcM₁ hG2 a₁ ha₁M₁))))
      · have hEq := hCond.2.2.2.1 M₁.1 (mf_max M₁) M₂.1 (mf_max M₂) ⟨c, hcM₁, hcA⟩ ⟨c, hcM₂, hcA⟩
          ⟨c, hcM₁, hcM₂⟩
        rcases lt_or_gt_of_ne ((tildeDRank_spec G V_s hLift hCond).2.1 a₁ ha₁A a₂ ha₂A hne')
          with hlt | hgt
        · exact .inl (Or.inl (Or.inr ⟨ha₁A, ha₂A, hlt, M₁, ha₁M₁, hEq ▸ ha₂M₂⟩))
        · exact .inr (Or.inl (Or.inr ⟨ha₂A, ha₁A, hgt, M₁, hEq ▸ ha₂M₂, ha₁M₁⟩))
    · by_cases ha₁M₂ : a₁ ∈ M₂.1; · exact .inr (Or.inl ha₁M₂)
      · rcases h1 with (hD | ⟨_, _, _, M₁, ha₁M₁, hcM₁⟩) | hF
        · exact .inl (Or.inr ⟨ha₁A, M₂, rfl, ha₁M₂, hM₂A, c, hcM₂,
            (tildeD_vis_adj_iff G V_s hLift hCond a₁ c (.inl hcA)).mp hD⟩)
        · have hEq := hCond.2.2.2.1 M₁.1 (mf_max M₁) M₂.1 (mf_max M₂) ⟨c, hcM₁, hcA⟩ hM₂A
            ⟨c, hcM₁, hcM₂⟩
          exact (ha₁M₂ (hEq ▸ ha₁M₁)).elim
        · exact hF.elim
    · by_cases ha₂M₁ : a₂ ∈ M₁.1; · exact .inl (Or.inl ha₂M₁)
      · rcases h2 with (hD | ⟨_, _, _, M₂, ha₂M₂, hcM₂⟩) | hF
        · exact .inr (Or.inr ⟨ha₂A, M₁, rfl, ha₂M₁, hM₁A, c, hcM₁,
            (tildeD_vis_adj_iff G V_s hLift hCond a₂ c (.inl hcA)).mp hD⟩)
        · have hEq := hCond.2.2.2.1 M₂.1 (mf_max M₂) M₁.1 (mf_max M₁) ⟨c, hcM₂, hcA⟩ hM₁A
            ⟨c, hcM₂, hcM₁⟩
          exact (ha₂M₁ (hEq ▸ ha₂M₂)).elim
        · exact hF.elim
    · exact (hne (congrArg (CausalVertex.marg ∘ Sum.inr) (Subtype.ext (hCond.2.2.2.1 M₁.1
        (mf_max M₁) M₂.1 (mf_max M₂) hM₁A hM₂A ⟨c, hcM₁, hcM₂⟩)))).elim
  · rcases u₁ with a₁ | _ | _ <;> try exact h1.elim False.elim False.elim
    rcases u₂ with a₂ | _ | _ <;> try exact h2.elim False.elim False.elim
    rcases h1 with h1' | ⟨ha₁A, M₁, hm₁, ha₁NM, _, v₁, hv₁M, ha₁v₁⟩; · exact h1'.elim
    have hM₁ : M₁ = M := Sum.inr.inj hm₁.symm
    rw [hM₁] at ha₁NM hv₁M
    rcases h2 with h2' | ⟨ha₂A, M₂, hm₂, ha₂NM, _, v₂, hv₂M, ha₂v₂⟩; · exact h2'.elim
    have hM₂ : M₂ = M := Sum.inr.inj hm₂.symm
    rw [hM₂] at ha₂NM hv₂M
    obtain ⟨w, hwM, hwA⟩ := hMA
    exact hPair a₁ a₂ ha₁A ha₂A (fun h ↦ hne (congrArg _ h)) (.inl ⟨w, hwA,
      hCond.2.2.2.2 M.1 (mf_max M) ⟨w, hwM, hwA⟩ a₁ v₁ ha₁NM hv₁M ha₁v₁ w hwM,
      hCond.2.2.2.2 M.1 (mf_max M) ⟨w, hwM, hwA⟩ a₂ v₂ ha₂NM hv₂M ha₂v₂ w hwM⟩)
  · rcases u₁ with a₁ | (e₁ | M₁) | s₁ <;> try exact h1.elim False.elim False.elim
    rcases u₂ with a₂ | (e₂ | M₂) | s₂ <;> try exact h2.elim False.elim False.elim
    exact hPair a₁ a₂ (Digraph.subset_ancestralClosure G.dirGraph V_s (h1.elim id False.elim))
      (Digraph.subset_ancestralClosure G.dirGraph V_s (h2.elim id False.elim))
      (fun h ↦ hne (congrArg _ h))
      (.inr ⟨V_s, (IndependenceSystem.mem_maximalFaces_iff.mp hCond.1).1,
        h1.elim id False.elim, h2.elim id False.elim⟩)

/-- Lemma `le:remove-s-noncanon` (`supp_arXiv.tex:1374-1399`): deleting `s₀` from `tildeD` preserves
observational equivalence. -/
theorem tildeD_obsEquiv_eraseSel {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s) (hNe : V_s.Nonempty)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    let s₀ : (tildeD G V_s hLift hCond).S := tildeSelFace G V_s hLift hCond hNe
    ObsEquiv (tildeD G V_s hLift hCond) (eraseSel (tildeD G V_s hLift hCond) s₀) α := by
  dsimp only
  let s₀ : (tildeD G V_s hLift hCond).S := tildeSelFace G V_s hLift hCond hNe
  let s₀' : (tildeDShd G V_s hLift hCond).S := ⟨s₀, trivial⟩
  have h1 := tildeDShd_obsEquiv_tildeD G V_s hLift hCond α
  have h2 := obsEquiv_eraseSel_of_no_unshielded_colliders (tildeDShd G V_s hLift hCond) s₀'
    (tildeDShd_no_unshielded_colliders G V_s hLift hCond hNe) α
  let pS' : (tildeD G V_s hLift hCond).S → Prop := (· ≠ s₀)
  have hIsoE : Nonempty ((eraseSel (tildeDShd G V_s hLift hCond) s₀').toCausalGraph.NonVisIso
      (tildeDShdSub G V_s hLift hCond pS').toCausalGraph) :=
    ⟨{ equivM := Equiv.refl _,
       equivS := ⟨fun s ↦ ⟨s.1.1, fun h ↦ s.2 (Subtype.ext h)⟩,
         fun s ↦ ⟨⟨s.1, trivial⟩, fun h ↦ s.2 (congrArg Subtype.val h)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
       adj_iff := fun u w ↦ by rcases u with _ | _ | _ <;> rcases w with _ | _ | _ <;> rfl }⟩
  have h3 := obsEquiv_of_nonVisIso hIsoE.some α
  have h4 := ((obsAndDoEquiv_exog (tildeDShdSub G V_s hLift hCond pS') α).trans
    (obsAndDoEquiv_of_nonVisIso (exog_tildeDShdSub_eq G V_s hLift hCond pS').some α)).obsEquiv
  have h5 := tildeD_sub_obsEquiv_op1 G V_s hLift hCond pS' α
  rw [obsEquiv_iff] at h1 h2 h3 h4 h5 ⊢
  exact h1.symm.trans (h2.trans (h3.trans (h4.trans h5.symm)))

private lemma removeSelFace_nonemptyMaxFaces {V : Type u} {G : SmDG V} {V_s B : Set V} :
    B ∈ (G.removeSelFace V_s).selSys.nonemptyMaxFaces ↔
      B ∈ G.selSys.nonemptyMaxFaces ∧ B ≠ V_s := by
  rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_nonemptyMaxFaces_iff,
    IndependenceSystem.mem_maximalFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
  constructor
  · rintro ⟨⟨hB, hMax⟩, hNe⟩
    rcases mem_removeSelFace_selSys_iff.mp hB with rfl | ⟨F, hF, hFV, hBF⟩
    · exact (hNe.ne_empty rfl).elim
    · have hF' : F ∈ (G.removeSelFace V_s).selSys :=
        mem_removeSelFace_selSys_iff.mpr (.inr ⟨F, hF, hFV, .rfl⟩)
      have hEq : B = F := Set.Subset.antisymm hBF (hMax hF' hBF)
      subst hEq; exact ⟨⟨IndependenceSystem.mem_maximalFaces_iff.mp hF, hNe⟩, hFV⟩
  · rintro ⟨⟨hBMax, hNe⟩, hBV⟩
    have hBF : B ∈ G.selSys.maximalFaces := IndependenceSystem.mem_maximalFaces_iff.mpr hBMax
    refine ⟨⟨mem_removeSelFace_selSys_iff.mpr (.inr ⟨B, hBF, hBV, .rfl⟩), fun C hC hBC ↦ ?_⟩, hNe⟩
    exact hBMax.2 (removeSelFace_selSys_subset hC) hBC

/-- Proposition 9 (`prop:smDG-split`, `smdag_arXiv.tex:1472-1489`): removing a maximal selected face
`V_s` satisfying `(a)–(d)` from a liftable smDG `G` yields a liftable, observationally equivalent
smDG `G.removeSelFace V_s`. -/
theorem obsEquiv_removeSelFace_of_smDGSplit {V : Type u} [Fintype V] (G : SmDG V) (V_s : Set V)
    (hLift : G.IsLiftable) (hCond : G.SatisfiesRemoveSelConds V_s)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    SmDG.ObsEquiv G (G.removeSelFace V_s) hLift (G.isLiftable_removeSelFace hLift hCond) α := by
  classical
  let G' := G.removeSelFace V_s; have hLift' := G.isLiftable_removeSelFace hLift hCond
  by_cases hNe : V_s.Nonempty
  · let s₀ : (tildeD G V_s hLift hCond).S := tildeSelFace G V_s hLift hCond hNe
    have h1 := tildeD_obsEquiv_canDAG G V_s hLift hCond α
    have h2 := tildeD_obsEquiv_eraseSel G V_s hLift hCond hNe α
    let pS' : G.SelFaceType → Prop := fun B ↦ B.1 ≠ V_s
    let hA_t := isAcyclic_vis_conv hLift hCond.2.1 (pTilde G V_s) fun _ _ h ↦ h
    have hIso1 : Nonempty ((eraseSel (tildeD G V_s hLift hCond) s₀).toCausalGraph.NonVisIso
        (canDAGConv G (pTilde G V_s) pS' hA_t).toCausalGraph) :=
      ⟨{ equivM := Equiv.refl _,
         equivS :=
           { toFun := (fun | ⟨Sum.inl e, _⟩ => Sum.inl e
                           | ⟨Sum.inr B, hne⟩ => Sum.inr ⟨B.1, fun h ↦ hne (congrArg Sum.inr
                               (Subtype.ext (Subtype.ext h)))⟩),
             invFun := (fun | Sum.inl e => ⟨Sum.inl e, fun h ↦ nomatch h⟩
                            | Sum.inr B => ⟨Sum.inr ⟨B.1, trivial⟩, fun h ↦ B.2 (congrArg
                                (fun x : G.SelFaceType ↦ x.1) (Subtype.ext_iff.mp
                                  (Sum.inr.inj h)))⟩),
             left_inv := (fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl),
             right_inv := (fun | Sum.inl _ => rfl | Sum.inr _ => rfl) }
         adj_iff := fun u w ↦ by
           rcases u with a | (e | M) | ⟨e | B, _⟩ <;> rcases w with b | (e' | M') | ⟨e' | B', _⟩ <;>
             exact Iff.rfl }⟩
    let p₂ : V → V → Prop := fun a b ↦ G.IsSpecialEdge a b ∧ ¬ G'.IsSpecialEdge a b
    have hSub : ∀ a b, p₂ a b → pTilde G V_s a b := fun a b ⟨hsp, hnp⟩ ↦ .inr
      (Digraph.subset_ancestralClosure G.dirGraph V_s (by
        by_contra ha; exact hnp (G'.isSpecialEdge_iff.mpr ⟨(G.isSpecialEdge_iff.mp hsp).1,
          singleton_mem_removeSelFace_of_not_mem ha (G.isSpecialEdge_iff.mp hsp).2.1,
          (G.isSpecialEdge_iff.mp hsp).2.2⟩)))
    have hA₂ : ({ Adj := fun a b ↦ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ p₂ a b) } :
        Digraph V).IsAcyclic := Digraph.Hom.isAcyclic_of_codomain
      { toFun := id, map_rel' := fun h ↦ h.imp_right fun ⟨hs, hp⟩ ↦ ⟨hs, hSub _ _ hp⟩ } hA_t
    have h3 := (obsAndDoEquiv_canDAGConv_subset G (p₁ := pTilde G V_s) (p₂ := p₂) (pS := pS')
      hSub (fun e _ hnp2 ↦ by
        have hsp' : G'.IsSpecialEdge e.1.1 e.1.2 := by_contra fun h ↦ hnp2 ⟨e.2, h⟩
        obtain ⟨B, hB, haB⟩ := G'.selSys.exists_nonemptyMaxFaces_superset
          (G'.isSpecialEdge_iff.mp hsp').2.1 (Set.singleton_nonempty _)
        obtain ⟨hBG, hBV⟩ := removeSelFace_nonemptyMaxFaces.mp hB
        exact ⟨⟨B, hBG⟩, hBV, haB rfl⟩) hA_t hA₂ α).obsEquiv
    have hSpIff : ∀ a b, (G.IsSpecialEdge a b ∧ ¬ p₂ a b) ↔ G'.IsSpecialEdge a b := fun a b ↦
      ⟨fun ⟨hs, hn⟩ ↦ by_contra fun h ↦ hn ⟨hs, h⟩, fun h' ↦
        ⟨G.isSpecialEdge_iff.mpr ⟨(G'.isSpecialEdge_iff.mp h').1,
          removeSelFace_selSys_subset (G'.isSpecialEdge_iff.mp h').2.1,
          (G'.isSpecialEdge_iff.mp h').2.2⟩, fun ⟨_, hn⟩ ↦ hn h'⟩⟩
    have hIso2 : Nonempty ((canDAGConv G p₂ pS' hA₂).toCausalGraph.NonVisIso
        (G'.canDAG hLift').toCausalGraph) :=
      ⟨{ equivM := Equiv.sumCongr
           { toFun := fun e ↦ ⟨e.1.1, (hSpIff _ _).mp ⟨e.1.2, e.2⟩⟩
             invFun := fun e ↦ ⟨⟨e.1, ((hSpIff _ _).mpr e.2).1⟩, ((hSpIff _ _).mpr e.2).2⟩
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
           { toFun := fun A ↦ ⟨A.1, show A.1 ∈ G'.margSys.nonemptyMaxFaces from A.2⟩,
             invFun := fun A ↦ ⟨A.1, show A.1 ∈ G.margSys.nonemptyMaxFaces from A.2⟩,
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
         equivS := Equiv.sumCongr
           { toFun := fun e ↦ ⟨e.1.1, (hSpIff _ _).mp ⟨e.1.2, e.2⟩⟩
             invFun := fun e ↦ ⟨⟨e.1, ((hSpIff _ _).mpr e.2).1⟩, ((hSpIff _ _).mpr e.2).2⟩
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
           { toFun := fun B ↦ ⟨B.1.1, removeSelFace_nonemptyMaxFaces.mpr ⟨B.1.2, B.2⟩⟩
             invFun := fun B ↦ ⟨⟨B.1, (removeSelFace_nonemptyMaxFaces.mp B.2).1⟩,
               (removeSelFace_nonemptyMaxFaces.mp B.2).2⟩
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
         adj_iff := fun u w ↦ by
           rcases u with a | (e | M) | (e | B) <;> rcases w with b | (e' | M') | (e' | B') <;>
             try exact Iff.rfl
           · change G'.IsOrdinaryEdge a b ↔ G.IsOrdinaryEdge a b ∨ (G.IsSpecialEdge a b ∧ p₂ a b)
             rw [SmDG.isOrdinaryEdge_iff, SmDG.isOrdinaryEdge_iff]
             change (G.dirGraph.Adj a b ∧ ¬ ({a} ∈ G'.selSys ∧ {b} ∈ G.margSys)) ↔ _
             refine ⟨fun ⟨hadj, hn⟩ ↦ ?_, fun h ↦ ?_⟩
             · by_cases hs : {a} ∈ G.selSys ∧ {b} ∈ G.margSys
               · exact .inr (let hGsp := G.isSpecialEdge_iff.mpr ⟨hadj, hs⟩;
                   ⟨hGsp, hGsp, fun h' ↦ hn ⟨(G'.isSpecialEdge_iff.mp h').2.1,
                     (G'.isSpecialEdge_iff.mp h').2.2⟩⟩)
               · exact .inl ⟨hadj, hs⟩
             · rcases h with ⟨hadj, hn⟩ | ⟨_, hsp, hn⟩
               · exact ⟨hadj, fun ⟨ha, hb⟩ ↦ hn ⟨removeSelFace_selSys_subset ha, hb⟩⟩
               · exact ⟨(G.isSpecialEdge_iff.mp hsp).1, fun ⟨ha, hb⟩ ↦
                   hn (G'.isSpecialEdge_iff.mpr ⟨(G.isSpecialEdge_iff.mp hsp).1, ha, hb⟩)⟩
           · change (⟨e.1, _⟩ : G'.SpecialEdgeType) = ⟨e'.1, _⟩ ↔ e = e'
             simp [Subtype.ext_iff] }⟩
    have h4 := obsEquiv_of_nonVisIso hIso1.some α; have h5 := obsEquiv_of_nonVisIso hIso2.some α
    rw [SmDG.obsEquiv_iff, obsEquiv_iff]
    rw [obsEquiv_iff] at h1 h2 h3 h4 h5
    exact h1.symm.trans (h2.trans (h4.trans (h3.trans h5)))
  · have hEq : G' = G := by
      have hV : V_s = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
      refine SmDG.ext rfl rfl (IndependenceSystem.eq_iff_nonemptyMaxFaces_eq.mpr (Set.ext fun B ↦ by
        rw [removeSelFace_nonemptyMaxFaces, hV]
        exact ⟨fun h ↦ h.1,
          fun h ↦ ⟨h, (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp h).2.ne_empty⟩⟩))
    have hAux : ∀ (H : SmDG V) (hH : G = H) (hLH : H.IsLiftable),
        Nonempty ((G.canDAG hLift).toCausalGraph.NonVisIso (H.canDAG hLH).toCausalGraph) := by
      rintro _ rfl _; exact ⟨CausalGraph.NonVisIso.refl _⟩
    exact SmDG.obsEquiv_iff.mpr (obsEquiv_of_nonVisIso (hAux G' hEq.symm hLift').some α)

end Papers.arxiv_2509_20433

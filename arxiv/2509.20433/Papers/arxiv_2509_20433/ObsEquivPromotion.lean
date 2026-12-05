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

public import Papers.arxiv_2509_20433.ObsEquivNoColliders
public import Papers.arxiv_2509_20433.CompletenessDir
import Papers.arxiv_2509_20433.InvariancesSpecial
import Mathlib.Tactic.Ring

/-!
# Selected-Vertex Promotion and Sharp Proposition 10 (`prop:equivalence`)

Formalizes `relabelVis`, `relabelSmDG`, selected-vertex promotion `promoteSelWithNoise`, and the
sharp repaired Proposition 10 (`obsEquiv_of_promoteSelWithNoise_obsEquiv`,
`SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv`, and the mDAG/SLP corollary
`SmDG.obsEquiv_of_promote_slp_obsEquiv`) of `arXiv:2509.20433` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».relabelVis`, `Papers.«arxiv-2509.20433».relabelSmDG`
- `Papers.«arxiv-2509.20433».promoteSelWithNoise`
- `Papers.«arxiv-2509.20433».obsEquiv_of_promoteSelWithNoise_obsEquiv`
- `Papers.«arxiv-2509.20433».SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv`
- `Papers.«arxiv-2509.20433».SmDG.obsEquiv_of_promote_slp_obsEquiv`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, `subsec:leveraging-mdag`: Proposition 10
  (`prop:equivalence`).

## Formalization notes

- Proposition 10 (`prop:equivalence`, `smdag_arXiv.tex:1578-1595`): the paper assumes liftable
  smDGs sharing `selSys` share selected vertices in `can(G)`, which fails when one graph has
  extra special edges; replacing `G₁.selSys = G₂.selSys` with an explicit equivalence
  `eS : (G₁.canDAG hLift₁).S ≃ (G₂.canDAG hLift₂).S` repairs the statement
  (`SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv`).
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

private lemma inN {V : Type*} {G : Digraph V} {u w : V} (h : G.Adj u w) :
    u ∈ G.inNeighborSet w := Digraph.mem_inNeighborSet_iff.mpr h

private lemma nonempty_vis_of_pos {V : Type u} {α : V → Type v} {f : (∀ a, α a) → ℝ}
    (h : 0 < ∑' x, f x) : ∀ a : V, Nonempty (α a) := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
  have _ : IsEmpty (∀ a : V, α a) := ⟨fun g ↦ ha₀.false (g a₀)⟩; exact h.ne' tsum_empty

/-- Relabel the visible vertices of a `CausalDAG V₁` along an equivalence `e : V₁ ≃ V₂`. -/
abbrev relabelVis {V₁ V₂ : Type u} (e : V₁ ≃ V₂) (D : CausalDAG V₁) : CausalDAG V₂ :=
  let rv : CausalVertex V₂ D.M D.S → CausalVertex V₁ D.M D.S
    | .vis b => .vis (e.symm b) | .marg m => .marg m | .sel s => .sel s
  let g : Digraph (CausalVertex V₂ D.M D.S) := { Adj := fun u w ↦ D.graph.Adj (rv u) (rv w) }
  { M := D.M, S := D.S, graph := g, acyclic := Digraph.Hom.isAcyclic_of_codomain
      ({ toFun := rv, map_rel' := id } : Digraph.Hom g D.graph) D.acyclic }

/-- Promote every selected vertex `s : D.S` to a visible vertex `.inr s` paired with a fresh
private marginalized parent `.inr s` (`prop:equivalence`). -/
abbrev promoteSelWithNoise {V : Type u} (D : CausalDAG V) : CausalDAG (V ⊕ D.S) :=
  let unp : CausalVertex (V ⊕ D.S) (D.M ⊕ D.S) PEmpty → Option D.Vertex
    | .vis (.inl a) => some (.vis a) | .vis (.inr s) => some (.sel s)
    | .marg (.inl m) => some (.marg m) | .marg (.inr _) => none | .sel p => p.elim
  let g : Digraph (CausalVertex (V ⊕ D.S) (D.M ⊕ D.S) PEmpty) :=
    { Adj := fun u w ↦ (∃ s, u = .marg (.inr s) ∧ w = .vis (.inr s)) ∨
        (∃ u₀ w₀, unp u = some u₀ ∧ unp w = some w₀ ∧ D.graph.Adj u₀ w₀) }
  { M := D.M ⊕ D.S, S := PEmpty, graph := g, acyclic := by
      rw [Digraph.isAcyclic_iff]; intro v hcyc
      have hTr : ∀ {u w}, Relation.TransGen g.Adj u w → ∀ u₀, unp u = some u₀ →
          ∃ w₀, unp w = some w₀ ∧ Relation.TransGen D.graph.Adj u₀ w₀ := by
        intro u w htr; induction htr with
        | single h1 => rintro u₀ h; rcases h1 with ⟨_, rfl, _⟩ | ⟨_, w₀, hu, hw, ha⟩ <;>
            [cases h; exact ⟨w₀, hw, (Option.some.inj (hu.symm.trans h)) ▸ .single ha⟩]
        | tail _ h2 ih =>
          intro u₀ h; obtain ⟨z₀, hz, h'⟩ := ih u₀ h
          rcases h2 with ⟨_, rfl, _⟩ | ⟨_, w₀, hu, hw, ha⟩ <;>
            [cases hz; exact ⟨w₀, hw, .tail h' ((Option.some.inj (hu.symm.trans hz)) ▸ ha)⟩]
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, unp v = some v₀ := by
        cases hcyc with | single h1 | tail _ h1 =>
          rcases h1 with ⟨s, _, rfl⟩ | ⟨_, w₀, _, hw, _⟩; exacts [⟨.sel s, rfl⟩, ⟨w₀, hw⟩]
      obtain ⟨w₀, hw₀, htr0⟩ := hTr hcyc v₀ hv₀
      exact D.acyclic.not_transGen_self v₀ ((Option.some.inj (hv₀.symm.trans hw₀)) ▸ htr0) }

private abbrev promBeta {V S : Type u} (α : V → Type v) (γ : S → Type (max u v)) :
    V ⊕ S → Type (max u v) | .inl a => ULift.{u, v} (α a) | .inr s => γ s
private abbrev mkBeta {V S : Type u} {α : V → Type v} {γ : S → Type (max u v)}
    (f : ∀ a, α a) (g : ∀ s, γ s) : ∀ x : V ⊕ S, promBeta α γ x
  | .inl a => ULift.up (f a) | .inr s => g s
private instance instFintypePromBeta {V S : Type u} {α : V → Type v} [∀ a, Fintype (α a)]
    {γ : S → Type (max u v)} [∀ s, Fintype (γ s)] (x : V ⊕ S) : Fintype (promBeta α γ x) := by
  cases x <;> dsimp only [promBeta] <;> infer_instance
private abbrev promV {V : Type u} (D : CausalDAG V) : D.Vertex → (promoteSelWithNoise D).Vertex
  | .vis a => .vis (.inl a) | .marg m => .marg (.inl m) | .sel s => .vis (.inr s)
private lemma prom_adj_visInl {V : Type u} (D : CausalDAG V) (u₀ w₀ : D.Vertex) :
    (promoteSelWithNoise D).graph.Adj (promV D u₀) (promV D w₀) ↔ D.graph.Adj u₀ w₀ := by
  cases u₀ <;> cases w₀ <;> simp [promoteSelWithNoise, promV]
private lemma prom_adj_margInr {V : Type u} (D : CausalDAG V) (s : D.S)
    (w : (promoteSelWithNoise D).Vertex) :
    (promoteSelWithNoise D).graph.Adj (.marg (.inr s)) w ↔ w = .vis (.inr s) :=
  ⟨(fun | .inl ⟨_, h, h2⟩ => (Sum.inr.inj (CausalVertex.marg.inj h)).symm ▸ h2
        | .inr ⟨_, _, hu, _⟩ => nomatch hu), fun h ↦ .inl ⟨s, rfl, h⟩⟩
private lemma prom_margInr_inN_empty {V : Type u} (D : CausalDAG V) {s : D.S}
    {w : (promoteSelWithNoise D).Vertex}
    (h : w ∈ (promoteSelWithNoise D).graph.inNeighborSet (.marg (.inr s))) : False := by
  rcases Digraph.mem_inNeighborSet_iff.mp h with ⟨_, _, h1⟩ | ⟨_, _, _, h1, _⟩ <;> exact nomatch h1

private lemma bayesianJoint_prom {V : Type u} [Fintype V] (D : CausalDAG V) {β : V ⊕ D.S → Type w}
    [∀ x, Fintype (β x)] (Q : CausalParam (promoteSelWithNoise D).toCausalGraph β)
    (asg : ∀ z : (promoteSelWithNoise D).Vertex, Q.vertexSpace z) :
    bayesianJointDist (promoteSelWithNoise D).graph Q.K asg =
      (∏ a : V, Q.K (.vis (.inl a)) (fun u ↦ asg u.1) (asg (.vis (.inl a)))) *
      (∏ m : D.M, Q.K (.marg (.inl m)) (fun u ↦ asg u.1) (asg (.marg (.inl m)))) *
      (∏ s : D.S, Q.K (.marg (.inr s)) (fun u ↦ asg u.1) (asg (.marg (.inr s))) *
        Q.K (.vis (.inr s)) (fun u ↦ asg u.1) (asg (.vis (.inr s)))) := by
  rw [bayesianJointDist_apply, prod_causalVertex]; simp only [Fintype.prod_empty, mul_one]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun s _ ↦ mul_comm _ _

private lemma liftToPromote {V : Type u} [Fintype V] (D : CausalDAG V) {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam D.toCausalGraph α) (hsel : 0 < smoSelProb P) :
    ∃ Q : CausalParam (promoteSelWithNoise D).toCausalGraph (promBeta α P.αS),
      0 < smoSelProb Q ∧ ∀ xV : ∀ a, α a,
        smoJointWeight Q (mkBeta xV P.zeroS) = smoJointWeight P xV := by
  classical
  have _ : ∀ a : V, Nonempty (α a) := nonempty_vis_of_pos (by simpa [smoSelProb_def] using hsel)
  let αMR s := (∀ u : D.graph.inNeighborSet (.sel s), P.vertexSpace u.1) → P.αS s
  let αM' := Sum.elim P.αM αMR; let αS' : PEmpty → Type (max u v) := PEmpty.elim
  let _ : ∀ m', Fintype (αM' m') := fun | .inl m => P.instFintypeαM m | .inr _ => Pi.instFintype
  let _ : ∀ m', Nonempty (αM' m') := fun
    | .inl m => P.instNonemptyαM m | .inr _ => ⟨fun _ ↦ P.zeroS _⟩
  let _ : ∀ s', Fintype (αS' s') := fun p ↦ p.elim
  let castPa u₀ (pa' : ∀ w' : (promoteSelWithNoise D).graph.inNeighborSet (promV D u₀),
      causalSpaceFamily (promBeta α P.αS) αM' αS' w'.1) (u : D.graph.inNeighborSet u₀) :
      P.vertexSpace u.1 := match u.1, Digraph.mem_inNeighborSet_iff.mp u.2 with
    | .vis a, hu => ⟨(pa' ⟨.vis (.inl a), inN ((prom_adj_visInl D (.vis a) u₀).mpr hu)⟩).down.down⟩
    | .marg m, hu => pa' ⟨.marg (.inl m), inN ((prom_adj_visInl D (.marg m) u₀).mpr hu)⟩
    | .sel s, hu => (pa' ⟨.vis (.inr s), inN ((prom_adj_visInl D (.sel s) u₀).mpr hu)⟩).down
  let visF : ∀ x : V ⊕ D.S, paSp (promoteSelWithNoise D) (promBeta α P.αS) αM' αS' (.vis x) →
      promBeta α P.αS x
    | .inl a, pa' => ULift.up (P.visFun a (castPa (.vis a) pa'))
    | .inr s, pa' => (pa' ⟨.marg (.inr s), inN ((prom_adj_margInr D s _).mpr rfl)⟩)
        (castPa (.sel s) pa')
  let margK : ∀ m' : (promoteSelWithNoise D).M,
      paSp (promoteSelWithNoise D) (promBeta α P.αS) αM' αS' (.marg m') → αM' m' → ℝ
    | .inl m, pa', y => P.K (.marg m) (castPa (.marg m) pa') y
    | .inr s, _, f => ∏ pa_s, P.K (.sel s) pa_s (f pa_s)
  let Q : CausalParam (promoteSelWithNoise D).toCausalGraph (promBeta α P.αS) :=
    CausalParam.ofKernels αM' αS' (fun p ↦ p.elim) visF margK (fun p _ _ ↦ p.elim)
      (fun | .inl m, pa' => P.isCPT (.marg m) (castPa (.marg m) pa')
           | .inr s, _ => isProbDist_pi fun pa_s ↦ P.isCPT (.sel s) pa_s) (fun p _ ↦ p.elim)
  have hQ_m m pa y : Q.K (.marg m) pa y = margK m pa y := CausalParam.ofKernelsK_marg ..
  let eM : (∀ m', Sum.elim P.αM αMR m') ≃ (∀ m, P.αM m) × (∀ s, αMR s) :=
    ⟨fun f ↦ (fun m ↦ f (.inl m), fun s ↦ f (.inr s)),
     (fun p ↦ fun | .inl m => p.1 m | .inr s => p.2 s),
     fun _ ↦ funext (fun | .inl _ => rfl | .inr _ => rfl), fun _ ↦ rfl⟩
  have hJW xV : smoJointWeight Q (mkBeta xV P.zeroS) = smoJointWeight P xV := by
    rw [smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype]
    let _ := instFintypeProd (∀ m : D.M, P.αM m) (∀ s : D.S, αMR s)
    rw [← Fintype.sum_equiv eM.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xM _ ↦ ?_; rw [bayesianJointDist_apply, prod_causalVertex]
    have hProd : (∏ s : D.S, P.K (.sel s) (paMk P xV xM) (P.mkAssign xV xM P.zeroS (.sel s))) =
        ∑ f : ∀ s : D.S, αMR s, ∏ s : D.S, (∏ pa_s, P.K (.sel s) pa_s (f s pa_s)) *
          indEq (P.zeroS s) (f s (paMk P xV xM)) := by
      rw [← Fintype.prod_sum (fun (s : D.S) (g : αMR s) ↦ (∏ pa_s, P.K (.sel s) pa_s (g pa_s)) *
        indEq (P.zeroS s) (g (paMk P xV xM)))]
      exact Finset.prod_congr rfl fun s _ ↦ ((split_pi_point_sum (fun pa_s y ↦ P.K (.sel s) pa_s y)
        (paMk P xV xM) (fun pa_s _ ↦ P.isCPT (.sel s) pa_s)
        (fun y ↦ indEq (P.zeroS s) y)).trans (by simp [indEq_eq_ite])).symm
    rw [hProd, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    let asgQ := Q.mkAssign (mkBeta xV P.zeroS) (eM.symm (xM, f)) Q.zeroS
    have hcast u₀ (u : D.graph.inNeighborSet u₀) : castPa u₀ (fun w' ↦ asgQ w'.1) u =
        P.mkAssign xV xM P.zeroS u.1 := by
      rcases u with ⟨a | m | s, _⟩ <;> dsimp only [castPa, asgQ]
      · rw [Q.mkAssign_vis, P.mkAssign_vis]
      · exact (Q.mkAssign_marg ..).trans (P.mkAssign_marg ..).symm
      · rw [Q.mkAssign_vis, P.mkAssign_sel]
    rw [bayesianJoint_prom]; refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun a _ ↦ by
        dsimp only [asgQ]; rw [P.K_vis_apply, Q.K_vis_apply, Q.mkAssign_vis, P.mkAssign_vis,
          nc_ofKernels_visFun]; dsimp only [visF, mkBeta]
        rw [funext (hcast (.vis a)), indEq_eq_ite, indEq_eq_ite]; split_ifs <;>
          (first | rfl | exact absurd (congrArg ULift.down ‹_›) ‹_› |
            exact absurd (congrArg ULift.up ‹_›) ‹_›))
      (Finset.prod_congr rfl fun m _ ↦ by
        dsimp only [asgQ]; rw [hQ_m, Q.mkAssign_marg, P.mkAssign_marg]
        exact congrArg (fun pa ↦ P.K (.marg m) pa (xM m)) (funext (hcast (.marg m)))))
      (Finset.prod_congr rfl fun s _ ↦ by
        have hm : Q.mkAssign (mkBeta xV P.zeroS) (eM.symm (xM, f)) Q.zeroS (.marg (.inr s)) =
            f s := Q.mkAssign_marg ..
        dsimp only [asgQ]; rw [hQ_m, Q.K_vis_apply, nc_ofKernels_visFun, Q.mkAssign_marg,
          Q.mkAssign_vis, mul_comm]; dsimp only [visF, margK, mkBeta]
        rw [funext (hcast (.sel s)), hm, mul_comm]; rfl)
  refine ⟨Q, ?_, hJW⟩; rw [smoSelProb_def, tsum_fintype]
  have hsum : smoSelProb P = ∑ xV, smoJointWeight Q (mkBeta xV P.zeroS) := by
    rw [smoSelProb_def, tsum_fintype]; exact Finset.sum_congr rfl fun xV _ ↦ (hJW xV).symm
  exact lt_of_lt_of_eq hsel hsum |>.trans_le ((Finset.sum_map Finset.univ
    ⟨fun xV ↦ mkBeta xV P.zeroS, fun _ _ h ↦ funext fun a ↦ ULift.up.inj (congrFun h (.inl a))⟩
    (fun y ↦ smoJointWeight Q y)).symm ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ smoJointWeight_nonneg Q _)

private lemma projectFromPromote {V : Type u} [Fintype V] (D : CausalDAG V) {α : V → Type v}
    [∀ a, Fintype (α a)] (γ : D.S → Type (max u v)) [∀ s, Fintype (γ s)] (zeroS' : ∀ s, γ s)
    (Q : CausalParam (promoteSelWithNoise D).toCausalGraph (promBeta α γ)) :
    ∃ P : CausalParam D.toCausalGraph α, ∀ xV : ∀ a, α a,
      smoJointWeight P xV = smoJointWeight Q (mkBeta xV zeroS') := by
  classical
  let αM m := Q.αM (.inl m); let αMR s := Q.αM (.inr s)
  let _ : ∀ m, Fintype (αM m) := fun m ↦ Q.instFintypeαM (.inl m)
  let _ : ∀ m, Nonempty (αM m) := fun m ↦ Q.instNonemptyαM (.inl m)
  let _ : ∀ s, Fintype (αMR s) := fun s ↦ Q.instFintypeαM (.inr s)
  let liftPa u₀ (pa : ∀ u : D.graph.inNeighborSet u₀, causalSpaceFamily α αM γ u.1)
      (fxm : ∀ s : D.S, u₀ = .sel s → αMR s)
      (w' : (promoteSelWithNoise D).graph.inNeighborSet (promV D u₀)) : Q.vertexSpace w'.1 :=
    match w'.1, Digraph.mem_inNeighborSet_iff.mp w'.2 with
    | .vis (.inl a), hw => ULift.up (pa ⟨.vis a, inN ((prom_adj_visInl D (.vis a) u₀).mp hw)⟩)
    | .vis (.inr s), hw => ULift.up (pa ⟨.sel s, inN ((prom_adj_visInl D (.sel s) u₀).mp hw)⟩)
    | .marg (.inl m), hw => pa ⟨.marg m, inN ((prom_adj_visInl D (.marg m) u₀).mp hw)⟩
    | .marg (.inr t), hw => match u₀, fxm with
      | .sel s, f => (Sum.inr.inj (CausalVertex.vis.inj
          ((prom_adj_margInr D t (promV D (.sel s))).mp hw))) ▸ f s rfl
      | .vis v, _ => False.elim (nomatch (prom_adj_margInr D t (promV D (.vis v))).mp hw)
      | .marg m, _ => False.elim (nomatch (prom_adj_margInr D t (promV D (.marg m))).mp hw)
  let hmEmp (s : D.S) (w' : (promoteSelWithNoise D).graph.inNeighborSet (.marg (.inr s))) :
      Q.vertexSpace w'.1 := False.elim (prom_margInr_inN_empty D w'.2)
  let selK (s : D.S) (pa) (x : γ s) : ℝ := ∑ xm : αMR s, Q.K (.marg (.inr s)) (hmEmp s) xm *
    indEq x (Q.visFun (.inr s) (liftPa (.sel s) pa (fun s' hs' ↦ (CausalVertex.sel.inj hs') ▸ xm)))
  have hSel (s : D.S) (pa) : IsProbDist (selK s pa) := by
    rw [isProbDist_iff]; refine ⟨fun _ ↦ Finset.sum_nonneg fun xm _ ↦
      mul_nonneg (Q.isCPT.nonneg (.marg (.inr s)) _ xm) (indEq_nonneg _ _), ?_⟩
    dsimp only [selK]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,
      show ∀ y : γ s, ∑ x : γ s, indEq x y = 1 from fun y ↦ by simp [indEq_eq_ite]]
    simpa using (Q.isCPT (.marg (.inr s)) (hmEmp s)).sum_eq_one
  let P : CausalParam D.toCausalGraph α := CausalParam.ofKernels αM γ zeroS'
    (fun a pa ↦ (Q.visFun (.inl a) (liftPa (.vis a) pa (fun _ h ↦ nomatch h))).down)
    (fun m pa ↦ Q.K (.marg (.inl m)) (liftPa (.marg m) pa (fun _ h ↦ nomatch h))) selK
    (fun m _ ↦ Q.isCPT (.marg (.inl m)) _) hSel
  have hP_m m pa x : P.K (.marg m) pa x =
      Q.K (.marg (.inl m)) (liftPa (.marg m) pa (fun _ h ↦ nomatch h)) x :=
    CausalParam.ofKernelsK_marg ..
  have hP_s s pa x : P.K (.sel s) pa x = selK s pa x := CausalParam.ofKernelsK_sel ..
  refine ⟨P, fun xV ↦ ?_⟩; let yV := mkBeta xV zeroS'
  let eM : (∀ m', Q.αM m') ≃ (∀ m, αM m) × (∀ s, αMR s) :=
    ⟨fun f ↦ (fun m ↦ f (.inl m), fun s ↦ f (.inr s)),
     (fun p ↦ fun | .inl m => p.1 m | .inr s => p.2 s),
     fun _ ↦ funext (fun | .inl _ => rfl | .inr _ => rfl), fun _ ↦ rfl⟩
  rw [smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype]
  let _ := instFintypeProd (∀ m : D.M, αM m) (∀ s : D.S, αMR s)
  rw [← Fintype.sum_equiv eM.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xM _ ↦ ?_; rw [bayesianJointDist_apply, prod_causalVertex]
  have hProdS : (∏ s : D.S, P.K (.sel s) (paMk P xV xM) (P.mkAssign xV xM P.zeroS (.sel s))) =
      ∑ xm : ∀ s : D.S, αMR s, ∏ s : D.S, Q.K (.marg (.inr s)) (hmEmp s) (xm s) *
        indEq (zeroS' s) (Q.visFun (.inr s) (liftPa (.sel s) (paMk P xV xM)
          (fun s1 hs1 ↦ (CausalVertex.sel.inj hs1) ▸ xm s))) := by
    rw [← Fintype.prod_sum (fun (s : D.S) (x : αMR s) ↦ Q.K (.marg (.inr s)) (hmEmp s) x *
      indEq (zeroS' s) (Q.visFun (.inr s) (liftPa (.sel s) (paMk P xV xM)
        (fun s1 hs1 ↦ (CausalVertex.sel.inj hs1) ▸ x))))]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [P.mkAssign_sel, hP_s]
  rw [hProdS, Finset.mul_sum]; refine Finset.sum_congr rfl fun xm _ ↦ Eq.symm ?_
  let asgQ := Q.mkAssign yV (eM.symm (xM, xm)) Q.zeroS
  have hLift u₀ (fxm : ∀ s, u₀ = .sel s → αMR s) (hfxm : ∀ s (hs : u₀ = .sel s), fxm s hs = xm s)
      (w' : (promoteSelWithNoise D).graph.inNeighborSet (promV D u₀)) :
      liftPa u₀ (paMk P xV xM) fxm w' = asgQ w'.1 := by
    rcases w' with ⟨(a | s) | (m | t) | p, hw'⟩ <;> dsimp only [liftPa, asgQ]
    · rw [paMk_apply, P.mkAssign_vis, Q.mkAssign_vis]
    · rw [paMk_apply, P.mkAssign_sel, Q.mkAssign_vis]
    · rw [paMk_apply, P.mkAssign_marg, Q.mkAssign_marg]; rfl
    · cases u₀ with
      | vis v => exact nomatch (prom_adj_margInr D t (promV D (.vis v))).mp hw'
      | marg m => exact nomatch (prom_adj_margInr D t (promV D (.marg m))).mp hw'
      | sel s =>
        have hts : t = s := (Sum.inr.inj (CausalVertex.vis.inj
          ((prom_adj_margInr D t (promV D (.sel s))).mp hw'))).symm
        cases hts; dsimp only [asgQ]; rw [Q.mkAssign_marg]; exact hfxm t rfl
    · exact p.elim
  rw [bayesianJoint_prom]; refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun a _ ↦ by
      dsimp only [asgQ]; rw [Q.mkAssign_vis, P.K_vis_apply, P.mkAssign_vis, nc_ofKernels_visFun,
        Q.K_vis_apply (.inl a), funext (hLift (.vis a) (fun _ h ↦ nomatch h)
          (fun _ h ↦ nomatch h))]
      simp only [indEq_eq_ite]; congr 1
      exact propext ⟨fun h ↦ congrArg ULift.down h, fun h ↦ congrArg ULift.up h⟩)
    (Finset.prod_congr rfl fun m _ ↦ by
      dsimp only [asgQ]; rw [P.mkAssign_marg, Q.mkAssign_marg, hP_m,
        funext (hLift (.marg m) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h))]; rfl))
    (Finset.prod_congr rfl fun s _ ↦ by
      dsimp only [asgQ]; rw [Q.mkAssign_vis, Q.mkAssign_marg, Q.K_vis_apply (.inr s)]
      have hpa := funext (hLift (.sel s) (fun s1 hs1 ↦ (CausalVertex.sel.inj hs1) ▸ xm s)
        fun _ hs1 ↦ by cases hs1; rfl)
      exact congrArg₂ (· * ·) (congrArg (fun pa ↦ Q.K (.marg (.inr s)) pa (xm s))
        (funext fun w' ↦ False.elim (prom_margInr_inN_empty D w'.2)))
        (congrArg (fun pa ↦ indEq (zeroS' s) (Q.visFun (.inr s) pa)) hpa.symm))

private lemma heq_eq_iff {T₁ T₂ : Type w} (h : T₁ = T₂) {x₁ y₁ : T₁} {x₂ y₂ : T₂}
    (hx : HEq x₂ x₁) (hy : HEq y₂ y₁) : x₂ = y₂ ↔ x₁ = y₁ := by subst h; simp_all

private lemma relabel_cast_fwd {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (e : V₁ ≃ V₂)
    (D : CausalDAG V₁) {γ : V₁ → Type w} {β : V₂ → Type w} (hβ : ∀ a, γ a = β (e a))
    [∀ a, Fintype (γ a)] [∀ b, Fintype (β b)] (P : CausalParam D.toCausalGraph γ) :
    ∃ Q : CausalParam (relabelVis e D).toCausalGraph β, smoSelProb Q = smoSelProb P ∧
      ∀ (xV : ∀ a, γ a) (yV : ∀ b, β b), (∀ a, yV (e a) = cast (hβ a) (xV a)) →
        smoJointWeight Q yV = smoJointWeight P xV := by
  classical
  let eqV : (∀ a, γ a) ≃ (∀ b, β b) :=
    { toFun := fun x b ↦
        cast ((hβ (e.symm b)).trans (congrArg β (e.apply_symm_apply b))) (x (e.symm b))
      invFun := fun y a ↦ cast (hβ a).symm (y (e a))
      left_inv := fun x ↦ funext fun a ↦ eq_of_heq
        ((cast_heq _ _).trans ((cast_heq _ _).trans (by rw [e.symm_apply_apply])))
      right_inv := fun y ↦ funext fun b ↦ by
        obtain ⟨a, rfl⟩ := e.surjective b
        exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (by rw [e.symm_apply_apply]))) }
  let mV : (relabelVis e D).Vertex → D.Vertex
    | .vis b => .vis (e.symm b) | .marg m => .marg m | .sel s => .sel s
  have hadj u w : (relabelVis e D).graph.Adj u w ↔ D.graph.Adj (mV u) (mV w) := by
    cases u <;> cases w <;> rfl
  let pullPa w₀ (pa : ∀ u : (relabelVis e D).graph.inNeighborSet w₀,
      causalSpaceFamily β P.αM P.αS u.1) (u : D.graph.inNeighborSet (mV w₀)) :
      P.vertexSpace u.1 := match u.1, u.2 with
    | .vis a, hu => ULift.up (cast (hβ a).symm
        (pa ⟨.vis (e a), inN ((hadj _ _).mpr (by simpa [mV] using hu))⟩).down)
    | .marg m, hu => pa ⟨.marg m, inN ((hadj _ _).mpr hu)⟩
    | .sel s, hu => pa ⟨.sel s, inN ((hadj _ _).mpr hu)⟩
  let Q : CausalParam (relabelVis e D).toCausalGraph β := CausalParam.ofKernels P.αM P.αS P.zeroS
    (fun b pa ↦ cast ((hβ (e.symm b)).trans (congrArg β (e.apply_symm_apply b)))
      (P.visFun (e.symm b) (pullPa (.vis b) pa)))
    (fun m pa ↦ P.K (.marg m) (pullPa (.marg m) pa))
    (fun s pa ↦ P.K (.sel s) (pullPa (.sel s) pa))
    (fun m _ ↦ P.isCPT (.marg m) _) (fun s _ ↦ P.isCPT (.sel s) _)
  have hQ_m m pa x : Q.K (.marg m) pa x = P.K (.marg m) (pullPa (.marg m) pa) x :=
    CausalParam.ofKernelsK_marg ..
  have hQ_s s pa x : Q.K (.sel s) pa x = P.K (.sel s) (pullPa (.sel s) pa) x :=
    CausalParam.ofKernelsK_sel ..
  have hJW (xV : ∀ a, γ a) (yV : ∀ b, β b) (hy : ∀ a, yV (e a) = cast (hβ a) (xV a)) :
      smoJointWeight Q yV = smoJointWeight P xV := by
    rw [smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun xM _ ↦ ?_
    have hpull w₀ : pullPa w₀ (fun u ↦ Q.mkAssign yV xM Q.zeroS u.1) =
        fun u : D.graph.inNeighborSet (mV w₀) ↦ P.mkAssign xV xM P.zeroS u.1 :=
      funext fun ⟨u, hu⟩ ↦ by cases u with
        | vis a => dsimp only [pullPa]; rw [Q.mkAssign_vis, P.mkAssign_vis, hy a]; simp
        | marg m => dsimp only [pullPa]; rw [Q.mkAssign_marg, P.mkAssign_marg]
        | sel s => dsimp only [pullPa]; rw [Q.mkAssign_sel, P.mkAssign_sel]
    rw [bayesianJointDist_apply, bayesianJointDist_apply, prod_causalVertex, prod_causalVertex]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun m _ ↦ by
      rw [Q.mkAssign_marg, P.mkAssign_marg, hQ_m, hpull (.marg m)]))
      (Finset.prod_congr rfl fun s _ ↦ by
        rw [Q.mkAssign_sel, P.mkAssign_sel, hQ_s, hpull (.sel s)])
    rw [← e.prod_comp]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Q.K_vis_apply, P.K_vis_apply, Q.mkAssign_vis, P.mkAssign_vis, nc_ofKernels_visFun,
      hpull (.vis (e a)), indEq_eq_ite, indEq_eq_ite]
    have hxa : HEq (yV (e a)) (xV a) := by rw [hy a]; exact cast_heq _ _
    have hfb : HEq (cast ((hβ (e.symm (e a))).trans (congrArg β (e.apply_symm_apply (e a))))
        (P.visFun (e.symm (e a)) (fun u ↦ P.mkAssign xV xM P.zeroS u.1)))
        (P.visFun a (fun u ↦ P.mkAssign xV xM P.zeroS u.1)) :=
      (cast_heq _ _).trans (by rw [e.symm_apply_apply])
    dsimp only; congr 1; exact propext (heq_eq_iff (hβ a) hxa hfb)
  refine ⟨Q, ?_, hJW⟩
  rw [smoSelProb_def, smoSelProb_def, tsum_fintype, tsum_fintype, ← eqV.sum_comp]
  exact Finset.sum_congr rfl fun xV _ ↦ hJW xV (eqV xV) fun a ↦
    eq_of_heq ((cast_heq _ _).trans (by rw [e.symm_apply_apply]; exact (cast_heq _ _).symm))

private lemma relabel_nonVisIso {V₁ V₂ : Type u} (e : V₁ ≃ V₂) (D : CausalDAG V₁) :
    Nonempty ((relabelVis e.symm (relabelVis e D)).toCausalGraph.NonVisIso D.toCausalGraph) :=
  ⟨{ equivM := Equiv.refl _, equivS := Equiv.refl _, adj_iff := fun u w ↦ by
      rcases u with _ | _ | _ <;> rcases w with _ | _ | _ <;>
        simp only [relabelVis, Equiv.symm_symm, Equiv.symm_apply_apply]; all_goals exact Iff.rfl }⟩

private lemma smoWeight_mul_of_smoDist {V : Type u} [Fintype V] {G₁ G₂ : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P₁ : CausalParam G₁ α) (P₂ : CausalParam G₂ α)
    (h₁ : 0 < smoSelProb P₁) (h₂ : 0 < smoSelProb P₂) (hd : smoDist P₁ = smoDist P₂) xV :
    smoJointWeight P₁ xV * smoSelProb P₂ = smoJointWeight P₂ xV * smoSelProb P₁ :=
  (div_eq_div_iff h₁.ne' h₂.ne').mp (by simpa only [smoDist_apply] using congrFun hd xV)

/-- Sharp repaired Proposition 10 (`prop:equivalence`, `smdag_arXiv.tex:1578-1595`) at the
`CausalDAG` level. -/
theorem obsEquiv_of_promoteSelWithNoise_obsEquiv {V : Type u} [Fintype V]
    {D₁ D₂ : CausalDAG V} (eS : D₁.S ≃ D₂.S) (α : V → Type v) [∀ a, Fintype (α a)]
    (hObs : ∀ (β : V ⊕ D₁.S → Type (max u v)) [∀ x, Fintype (β x)],
      ObsEquiv (promoteSelWithNoise D₁)
        (relabelVis (Equiv.sumCongr (Equiv.refl V) eS.symm) (promoteSelWithNoise D₂)) β) :
    ObsEquiv D₁ D₂ α := by
  classical
  let e := Equiv.sumCongr (Equiv.refl V) eS.symm
  refine obsEquiv_iff.mpr (Set.Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_))
  · obtain ⟨P₁, hsel₁, rfl⟩ := mem_smoModel_iff.mp hp
    obtain ⟨Q₁, hselQ₁, hJW₁⟩ := liftToPromote D₁ P₁ hsel₁
    let β₁ := promBeta α P₁.αS; let γ₂ : D₂.S → Type (max u v) := fun s₂ ↦ P₁.αS (eS.symm s₂)
    have hβ : ∀ x : V ⊕ D₁.S, β₁ x = promBeta α γ₂ (e.symm x) := fun
      | .inl _ => rfl | .inr s₁ => congrArg P₁.αS (eS.symm_apply_apply s₁).symm
    let _ : ∀ s₂, Fintype (γ₂ s₂) := fun s₂ ↦ P₁.instFintypeαS (eS.symm s₂)
    obtain ⟨Q₂', hselQ₂', hDistQ'⟩ := mem_smoModel_iff.mp ((obsEquiv_iff.mp (hObs β₁)).le
      (mem_smoModel_iff.mpr ⟨Q₁, hselQ₁, rfl⟩))
    obtain ⟨Q₂'', hselQ₂'', hJW₂''⟩ := relabel_cast_fwd e.symm
      (relabelVis e (promoteSelWithNoise D₂)) hβ Q₂'
    obtain ⟨Q₂, hselQ₂, hDistQ⟩ := mem_smoModel_iff.mp ((obsEquiv_iff.mp
      (obsEquiv_of_nonVisIso (relabel_nonVisIso e (promoteSelWithNoise D₂)).some _)).le
      (mem_smoModel_iff.mpr ⟨Q₂'', hselQ₂''.symm ▸ hselQ₂', rfl⟩))
    obtain ⟨P₂, hJWP₂⟩ := projectFromPromote D₂ γ₂ (fun s₂ ↦ P₁.zeroS (eS.symm s₂)) Q₂
    have hDist := smoDist_eq_of_smoJointWeight_smul P₁ P₂ (div_pos hselQ₁ hselQ₂) fun xV ↦ by
      let yV₁ := mkBeta xV P₁.zeroS; let yV₂ := mkBeta xV (fun s₂ ↦ P₁.zeroS (eS.symm s₂))
      have hy := hJW₂'' yV₁ yV₂ fun | .inl _ => rfl | .inr s₁ => eq_of_heq (HEq.trans
        (by change HEq (P₁.zeroS (eS.symm (eS s₁))) (P₁.zeroS s₁); rw [eS.symm_apply_apply])
        (cast_heq (hβ (.inr s₁)) (yV₁ (.inr s₁))).symm)
      have hMul : smoJointWeight Q₁ yV₁ * smoSelProb Q₂ = smoSelProb Q₁ * smoJointWeight Q₂ yV₂ :=
        mul_right_cancel₀ hselQ₂'.ne' <| by
          have h1 := smoWeight_mul_of_smoDist Q₁ Q₂' hselQ₁ hselQ₂' hDistQ' yV₁
          have h2 := smoWeight_mul_of_smoDist Q₂'' Q₂ (hselQ₂''.symm ▸ hselQ₂') hselQ₂ hDistQ yV₂
          calc smoJointWeight Q₁ yV₁ * smoSelProb Q₂ * smoSelProb Q₂'
              = (smoJointWeight Q₁ yV₁ * smoSelProb Q₂') * smoSelProb Q₂ := by ring
            _ = (smoJointWeight Q₂'' yV₂ * smoSelProb Q₂) * smoSelProb Q₁ := by rw [h1, hy]; ring
            _ = smoSelProb Q₁ * smoJointWeight Q₂ yV₂ * smoSelProb Q₂' := by rw [h2, hselQ₂'']; ring
      rw [← hJW₁ xV, hJWP₂ xV, div_mul_eq_mul_div, eq_div_iff hselQ₂.ne', hMul]
    exact mem_smoModel_iff.mpr ⟨P₂, hDist.1.mp hsel₁, hDist.2⟩
  · obtain ⟨P₂, hsel₂, rfl⟩ := mem_smoModel_iff.mp hp
    obtain ⟨Q₂, hselQ₂, hJW₂⟩ := liftToPromote D₂ P₂ hsel₂
    let γ₁ : D₁.S → Type (max u v) := fun s₁ ↦ P₂.αS (eS s₁); let β₁ := promBeta α γ₁
    have hβ : ∀ x : V ⊕ D₂.S, promBeta α P₂.αS x = β₁ (e x) := fun
      | .inl _ => rfl | .inr s₂ => congrArg P₂.αS (eS.apply_symm_apply s₂).symm
    let _ : ∀ s₁, Fintype (γ₁ s₁) := fun s₁ ↦ P₂.instFintypeαS (eS s₁)
    obtain ⟨Q₂', hselQ₂', hJW₂'⟩ := relabel_cast_fwd e (promoteSelWithNoise D₂) hβ Q₂
    obtain ⟨Q₁, hselQ₁, hDistQ⟩ := mem_smoModel_iff.mp ((obsEquiv_iff.mp (hObs β₁)).symm.le
      (mem_smoModel_iff.mpr ⟨Q₂', hselQ₂'.symm ▸ hselQ₂, rfl⟩))
    obtain ⟨P₁, hJWP₁⟩ := projectFromPromote D₁ γ₁ (fun s₁ ↦ P₂.zeroS (eS s₁)) Q₁
    have hDist := smoDist_eq_of_smoJointWeight_smul P₂ P₁ (div_pos hselQ₂ hselQ₁) fun xV ↦ by
      let yV₁ := mkBeta xV (fun s₁ ↦ P₂.zeroS (eS s₁)); let yV₂ := mkBeta xV P₂.zeroS
      have hy := hJW₂' yV₂ yV₁ fun | .inl _ => rfl | .inr s₂ => eq_of_heq (HEq.trans
        (by change HEq (P₂.zeroS (eS (eS.symm s₂))) (P₂.zeroS s₂); rw [eS.apply_symm_apply])
        (cast_heq (hβ (.inr s₂)) (yV₂ (.inr s₂))).symm)
      have h1 := smoWeight_mul_of_smoDist Q₂' Q₁ (hselQ₂'.symm ▸ hselQ₂) hselQ₁ hDistQ yV₁
      rw [← hJW₂ xV, hJWP₁ xV, div_mul_eq_mul_div, eq_div_iff hselQ₁.ne', ← hy, ← hselQ₂', h1,
        mul_comm]
    exact mem_smoModel_iff.mpr ⟨P₁, hDist.1.mp hsel₂, hDist.2⟩

/-- Sharp repaired Proposition 10 (`prop:equivalence`, `smdag_arXiv.tex:1578-1595`) for liftable
smDGs `G₁, G₂` equipped with a bijection `eS : (G₁.canDAG hLift₁).S ≃ (G₂.canDAG hLift₂).S`
whose promoted canonical DAGs are observationally equivalent. -/
theorem SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv {V : Type u} [Fintype V]
    {G₁ G₂ : SmDG V} (hLift₁ : G₁.IsLiftable) (hLift₂ : G₂.IsLiftable)
    (eS : (G₁.canDAG hLift₁).S ≃ (G₂.canDAG hLift₂).S) (α : V → Type v) [∀ a, Fintype (α a)]
    (hObs : ∀ (β : V ⊕ (G₁.canDAG hLift₁).S → Type (max u v)) [∀ x, Fintype (β x)],
      Papers.arxiv_2509_20433.ObsEquiv (promoteSelWithNoise (G₁.canDAG hLift₁))
        (relabelVis (Equiv.sumCongr (Equiv.refl V) eS.symm)
          (promoteSelWithNoise (G₂.canDAG hLift₂))) β) :
    SmDG.ObsEquiv G₁ G₂ hLift₁ hLift₂ α :=
  SmDG.obsEquiv_iff.mpr
    (Papers.arxiv_2509_20433.obsEquiv_of_promoteSelWithNoise_obsEquiv eS α hObs)

/-- Relabel the visible vertices of an `SmDG V₁` along an equivalence `e : V₁ ≃ V₂`. -/
abbrev relabelSmDG {V₁ V₂ : Type u} (e : V₁ ≃ V₂) (G : SmDG V₁) : SmDG V₂ where
  dirGraph := { Adj := fun a b ↦ G.dirGraph.Adj (e.symm a) (e.symm b) }
  margSys :=
    { faces := {A | e.symm '' A ∈ G.margSys}
      empty_mem := by simp
      isLowerSet _ _ hAB hA := G.margSys.subset_mem hA (Set.image_mono hAB) }
  selSys :=
    { faces := {A | e.symm '' A ∈ G.selSys}
      empty_mem := by simp
      isLowerSet _ _ hAB hA := G.selSys.subset_mem hA (Set.image_mono hAB) }

private lemma relabelSmDG_isOrd_iff {V₁ V₂ : Type u} (e : V₁ ≃ V₂) (G : SmDG V₁) (a b : V₂) :
    (relabelSmDG e G).IsOrdinaryEdge a b ↔ G.IsOrdinaryEdge (e.symm a) (e.symm b) := by
  rw [SmDG.isOrdinaryEdge_iff, SmDG.isOrdinaryEdge_iff]
  change (G.dirGraph.Adj (e.symm a) (e.symm b) ∧
      ¬ (e.symm '' {a} ∈ G.selSys ∧ e.symm '' {b} ∈ G.margSys)) ↔ _
  simp only [Set.image_singleton]

private lemma relabelSmDG_isSpec_iff {V₁ V₂ : Type u} (e : V₁ ≃ V₂) (G : SmDG V₁) (a b : V₂) :
    (relabelSmDG e G).IsSpecialEdge a b ↔ G.IsSpecialEdge (e.symm a) (e.symm b) := by
  rw [SmDG.isSpecialEdge_iff, SmDG.isSpecialEdge_iff]
  change (G.dirGraph.Adj (e.symm a) (e.symm b) ∧
      e.symm '' {a} ∈ G.selSys ∧ e.symm '' {b} ∈ G.margSys) ↔ _
  simp only [Set.image_singleton]

private lemma mem_relabel_nonemptyMaxFaces {V₁ V₂ : Type u} (e : V₁ ≃ V₂)
    (B : IndependenceSystem V₁) (A : Set V₂) :
    A ∈ (relabelSmDG e ⟨⊥, B, B⟩).margSys.nonemptyMaxFaces ↔
      e.symm '' A ∈ B.nonemptyMaxFaces := by
  rw [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_nonemptyMaxFaces_iff,
    IndependenceSystem.mem_maximalFaces_iff, IndependenceSystem.mem_maximalFaces_iff]
  refine ⟨fun ⟨⟨hA, hmax⟩, hne⟩ ↦ ⟨⟨hA, fun C hC hAC ↦ ?_⟩, hne.image _⟩,
    fun ⟨⟨hA, hmax⟩, hne⟩ ↦ ⟨⟨hA, fun C hC hAC ↦ ?_⟩, ?_⟩⟩
  · have hsub : A ⊆ e '' C := fun x hx ↦ ⟨e.symm x, hAC ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    have himg : e.symm '' (e '' C) = C := by ext x; simp
    have hCA := hmax (show e.symm '' (e '' C) ∈ B by rw [himg]; exact hC) hsub
    intro y hy
    have hy' : e y ∈ A := hCA ⟨y, hy, rfl⟩
    exact ⟨e y, hy', e.symm_apply_apply y⟩
  · have hCA := hmax hC (Set.image_mono hAC)
    intro x hx
    obtain ⟨y, hy, hyEq⟩ := hCA ⟨x, hx, rfl⟩
    exact (e.symm.injective hyEq) ▸ hy
  · obtain ⟨y, hy⟩ := hne; obtain ⟨x, hx, _⟩ := hy; exact ⟨x, hx⟩

/-- Relabeling visible vertices preserves liftability of an smDG. -/
lemma relabelSmDG_isLiftable {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (e : V₁ ≃ V₂)
    {G : SmDG V₁} (hLift : G.IsLiftable) : (relabelSmDG e G).IsLiftable := by
  rw [SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic] at hLift ⊢
  exact Digraph.Hom.isAcyclic_of_codomain
    ({ toFun := e.symm, map_rel' := fun h ↦ (relabelSmDG_isOrd_iff e G _ _).mp h } :
      Digraph.Hom ({ Adj := (relabelSmDG e G).IsOrdinaryEdge } : Digraph V₂)
        ({ Adj := G.IsOrdinaryEdge } : Digraph V₁)) hLift

lemma relabelSmDG_canDAG_nonVisIso {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (G : SmDG V₁) (hLift : G.IsLiftable) :
    Nonempty (((relabelSmDG e G).canDAG (relabelSmDG_isLiftable e hLift)).toCausalGraph.NonVisIso
      (relabelVis e (G.canDAG hLift)).toCausalGraph) := by
  have hmIff (A : Set V₂) : A ∈ (relabelSmDG e G).margSys.nonemptyMaxFaces ↔
      e.symm '' A ∈ G.margSys.nonemptyMaxFaces := mem_relabel_nonemptyMaxFaces e G.margSys A
  have hsIff (B : Set V₂) : B ∈ (relabelSmDG e G).selSys.nonemptyMaxFaces ↔
      e.symm '' B ∈ G.selSys.nonemptyMaxFaces := mem_relabel_nonemptyMaxFaces e G.selSys B
  let eqSp : (relabelSmDG e G).SpecialEdgeType ≃ G.SpecialEdgeType :=
    { toFun := fun p ↦ ⟨(e.symm p.1.1, e.symm p.1.2), (relabelSmDG_isSpec_iff e G _ _).mp p.2⟩
      invFun := fun p ↦ ⟨(e p.1.1, e p.1.2),
        (relabelSmDG_isSpec_iff e G (e p.1.1) (e p.1.2)).mpr (by simpa using p.2)⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext (e.apply_symm_apply a)
        (e.apply_symm_apply b))
      right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext (e.symm_apply_apply a)
        (e.symm_apply_apply b)) }
  let eqM : (relabelSmDG e G).MargFaceType ≃ G.MargFaceType :=
    { toFun := fun A ↦ ⟨e.symm '' A.1, (hmIff A.1).mp A.2⟩
      invFun := fun A ↦ ⟨e '' A.1, (hmIff _).mpr (by simp)⟩
      left_inv := fun A ↦ Subtype.ext (by ext x; simp)
      right_inv := fun A ↦ Subtype.ext (by ext x; simp) }
  let eqS : (relabelSmDG e G).SelFaceType ≃ G.SelFaceType :=
    { toFun := fun B ↦ ⟨e.symm '' B.1, (hsIff B.1).mp B.2⟩
      invFun := fun B ↦ ⟨e '' B.1, (hsIff _).mpr (by simp)⟩
      left_inv := fun B ↦ Subtype.ext (by ext x; simp)
      right_inv := fun B ↦ Subtype.ext (by ext x; simp) }
  refine ⟨{ equivM := Equiv.sumCongr eqSp eqM, equivS := Equiv.sumCongr eqSp eqS, adj_iff := ?_ }⟩
  intro u w; rcases u with a | (p | A) | (p | B) <;> rcases w with b | (p' | A') | (p' | B') <;>
    try exact Iff.rfl
  · exact (relabelSmDG_isOrd_iff e G a b).symm
  · change e.symm a = e.symm p'.1.1 ↔ a = p'.1.1; exact e.symm.injective.eq_iff
  · change e.symm a ∈ e.symm '' B'.1 ↔ a ∈ B'.1; exact e.symm.injective.mem_set_image
  · change e.symm b = e.symm p.1.2 ↔ b = p.1.2; exact e.symm.injective.eq_iff
  · change eqSp p = eqSp p' ↔ p = p'; exact eqSp.injective.eq_iff
  · change e.symm b ∈ e.symm '' A.1 ↔ b ∈ A.1; exact e.symm.injective.mem_set_image

private lemma relabelVis_obsDominates {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) {D₁ D₂ : CausalDAG V₁} {β : V₂ → Type w} [∀ b, Fintype (β b)]
    (hObs : ObsDominates D₁ D₂ (fun a ↦ β (e a))) :
    ObsDominates (relabelVis e D₁) (relabelVis e D₂) β := by
  rw [obsDominates_iff]; intro p hp; obtain ⟨Q₁, hselQ₁, rfl⟩ := mem_smoModel_iff.mp hp
  obtain ⟨P₁', hsel₁', hJW₁'⟩ := relabel_cast_fwd (γ := β) (β := fun a ↦ β (e a)) e.symm
    (relabelVis e D₁) (fun b ↦ congrArg β (e.apply_symm_apply b).symm) Q₁
  obtain ⟨P₁, hsel₁, hDist₁⟩ := mem_smoModel_iff.mp ((obsEquiv_iff.mp
    (obsEquiv_of_nonVisIso (relabel_nonVisIso e D₁).some (fun a ↦ β (e a)))).le
    (mem_smoModel_iff.mpr ⟨P₁', hsel₁'.symm ▸ hselQ₁, rfl⟩))
  obtain ⟨P₂, hsel₂, hDist₂⟩ := mem_smoModel_iff.mp ((obsDominates_iff.mp hObs)
    (mem_smoModel_iff.mpr ⟨P₁, hsel₁, rfl⟩))
  obtain ⟨Q₂, hselQ₂, hJW₂⟩ := relabel_cast_fwd e D₂ (fun _ ↦ rfl) P₂
  have hDist := smoDist_eq_of_smoJointWeight_smul Q₂ Q₁
    (div_pos (hselQ₂.symm ▸ hsel₂) hselQ₁ : 0 < smoSelProb Q₂ / smoSelProb Q₁) fun yV ↦ by
      let xV : ∀ a, β (e a) := fun a ↦ yV (e a)
      have hy1 : smoJointWeight P₁' xV = smoJointWeight Q₁ yV := hJW₁' yV xV fun b ↦
        eq_of_heq ((show HEq (yV (e (e.symm b))) (yV b) by rw [e.apply_symm_apply]).trans
          (cast_heq _ _).symm)
      have hy2 : smoJointWeight Q₂ yV = smoJointWeight P₂ xV := hJW₂ xV yV fun _ ↦ rfl
      have hm1 := smoWeight_mul_of_smoDist P₁' P₁ (hsel₁'.symm ▸ hselQ₁) hsel₁ hDist₁ xV
      have hm2 := smoWeight_mul_of_smoDist P₁ P₂ hsel₁ hsel₂ hDist₂ xV
      have hm' : smoJointWeight Q₁ yV * smoSelProb P₂ = smoJointWeight P₂ xV * smoSelProb Q₁ :=
        mul_right_cancel₀ hsel₁.ne' <| by
          calc smoJointWeight Q₁ yV * smoSelProb P₂ * smoSelProb P₁
              = (smoJointWeight P₁' xV * smoSelProb P₁) * smoSelProb P₂ := by rw [hy1]; ring
            _ = (smoJointWeight P₁ xV * smoSelProb P₂) * smoSelProb P₁' := by rw [hm1]; ring
            _ = smoJointWeight P₂ xV * smoSelProb Q₁ * smoSelProb P₁ := by
                  rw [hm2, hsel₁']; ring
      rw [hy2, div_mul_eq_mul_div, eq_div_iff hselQ₁.ne', ← hm', hselQ₂, mul_comm]
  exact mem_smoModel_iff.mpr ⟨Q₂, hselQ₂.symm ▸ hsel₂, hDist.2.symm⟩

lemma relabelVis_obsEquiv {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) {D₁ D₂ : CausalDAG V₁} {β : V₂ → Type w} [∀ b, Fintype (β b)]
    (hObs : Papers.arxiv_2509_20433.ObsEquiv D₁ D₂ (fun a ↦ β (e a))) :
    Papers.arxiv_2509_20433.ObsEquiv (relabelVis e D₁) (relabelVis e D₂) β :=
  obsEquiv_iff.mpr (Set.Subset.antisymm
    (obsDominates_iff.mp (relabelVis_obsDominates e
      (obsDominates_iff.mpr (obsEquiv_iff.mp hObs).le)))
    (obsDominates_iff.mp (relabelVis_obsDominates e
      (obsDominates_iff.mpr (obsEquiv_iff.mp hObs).symm.le))))

/-- mDAG (`slp`) formulation of sharp repaired Proposition 10 (`prop:equivalence`,
`smdag_arXiv.tex:1578-1595`): if the latent projections
`slp (promoteSelWithNoise (G₁.canDAG hLift₁))` and
`relabelSmDG e (slp (promoteSelWithNoise (G₂.canDAG hLift₂)))` (both pure mDAGs with empty
selected independence systems) are observationally equivalent for all finite state-space families,
then `G₁` and `G₂` are observationally equivalent. -/
theorem SmDG.obsEquiv_of_promote_slp_obsEquiv {V : Type u} [Fintype V]
    {G₁ G₂ : SmDG V} (hLift₁ : G₁.IsLiftable) (hLift₂ : G₂.IsLiftable)
    (eS : (G₁.canDAG hLift₁).S ≃ (G₂.canDAG hLift₂).S) (α : V → Type v) [∀ a, Fintype (α a)]
    (hObs : ∀ (β : V ⊕ (G₁.canDAG hLift₁).S → Type (max u v)) [∀ x, Fintype (β x)],
      SmDG.ObsEquiv
        (slp (promoteSelWithNoise (G₁.canDAG hLift₁)))
        (relabelSmDG (Equiv.sumCongr (Equiv.refl V) eS.symm)
          (slp (promoteSelWithNoise (G₂.canDAG hLift₂))))
        (isLiftable_slp _)
        (relabelSmDG_isLiftable _ (isLiftable_slp _)) β) :
    SmDG.ObsEquiv G₁ G₂ hLift₁ hLift₂ α := by
  let e := Equiv.sumCongr (Equiv.refl V) eS.symm
  let D₁ := promoteSelWithNoise (G₁.canDAG hLift₁)
  let D₂ := promoteSelWithNoise (G₂.canDAG hLift₂)
  refine SmDG.obsEquiv_of_promoteSelWithNoise_obsEquiv hLift₁ hLift₂ eS α fun β _ ↦ ?_
  have h1 := Papers.arxiv_2509_20433.obsEquiv_iff.mp
    (obsAndDoEquiv_canDAG_slp_lift D₁ (isLiftable_slp D₁) β).obsEquiv
  have hM := Papers.arxiv_2509_20433.obsEquiv_iff.mp (SmDG.obsEquiv_iff.mp (hObs β))
  have hIso := Papers.arxiv_2509_20433.obsEquiv_iff.mp (obsEquiv_of_nonVisIso
    (relabelSmDG_canDAG_nonVisIso e (slp D₂) (isLiftable_slp D₂)).some β)
  have h2 := Papers.arxiv_2509_20433.obsEquiv_iff.mp (relabelVis_obsEquiv e
    (obsAndDoEquiv_canDAG_slp_lift D₂ (isLiftable_slp D₂) (fun a ↦ β (e a))).obsEquiv)
  exact Papers.arxiv_2509_20433.obsEquiv_iff.mpr (h1.trans (hM.trans (hIso.trans h2.symm)))

end Papers.arxiv_2509_20433

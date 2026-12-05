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

public import Papers.arxiv_2509_20433.ObsEquivAddMarg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Special-Edge Removal and Sharp Repaired Proposition 8 and Corollary 1

Formalizes the directed-edge removal operator `removeEdge`, liftability preservation
(`isLiftable_removeEdge`), and the sharp repaired Proposition 8 and Corollary 1
(`obsEquiv_removeSpecialEdge_of_ancestors_in_district`,
`obsEquiv_removeSelfLoop_of_ancestors_in_district`) plus a non-vacuity witness
(`prop8_repaired_fin4_witness`) for `arXiv:2509.20433` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».removeEdge`
- `Papers.«arxiv-2509.20433».isLiftable_removeEdge`
- `Papers.«arxiv-2509.20433».obsEquiv_removeSpecialEdge_of_ancestors_in_district`
- `Papers.«arxiv-2509.20433».obsEquiv_removeSelfLoop_of_ancestors_in_district`
- `Papers.«arxiv-2509.20433».prop8_repaired_fin4_witness`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec_remove_special_obs`: Proposition 8
  (`prop:special-edge-in-district-removal`) and Corollary 1 (`prop:self-loop-smo-equivalent`).
- `arXiv:2509.20433`, `supp_arXiv.tex`, Appendix `app_proof_special_edge_obs_removal`.

## Formalization notes

- Proposition 8 (`prop:special-edge-in-district-removal`, `smdag_arXiv.tex:1405-1408`) and
  Corollary 1 (`prop:self-loop-smo-equivalent`, `smdag_arXiv.tex:1413-1418`): the kernel-ratio
  normalization claimed in `supp_arXiv.tex:1132-1137` requires `an_{G'}(a)` to admit no
  marginalized faces outside `V_m` and no incoming special edges (witnessed by
  `prop8_counterexample` and `cor1_counterexample` in `ObsEquivSpecialCounterex`).
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

/-! ### Directed-edge removal in smDGs -/

/-- Remove the directed edge `a → b` from `G.dirGraph`, leaving `margSys` and `selSys`
unchanged. -/
@[expose] def removeEdge {V : Type u} (G : SmDG V) (a b : V) : SmDG V where
  dirGraph := { Adj := fun u v ↦ G.dirGraph.Adj u v ∧ ¬ (u = a ∧ v = b) }
  margSys := G.margSys
  selSys := G.selSys

lemma removeEdge_def {V : Type u} (G : SmDG V) (a b : V) : removeEdge G a b =
    ⟨{ Adj := fun u v ↦ G.dirGraph.Adj u v ∧ ¬ (u = a ∧ v = b) }, G.margSys, G.selSys⟩ := rfl
@[simp] lemma removeEdge_dirGraph_adj {V : Type u} (G : SmDG V) (a b u v : V) :
    (removeEdge G a b).dirGraph.Adj u v ↔ G.dirGraph.Adj u v ∧ ¬ (u = a ∧ v = b) := Iff.rfl
@[simp] lemma removeEdge_margSys {V : Type u} (G : SmDG V) (a b : V) :
    (removeEdge G a b).margSys = G.margSys := rfl
@[simp] lemma removeEdge_selSys {V : Type u} (G : SmDG V) (a b : V) :
    (removeEdge G a b).selSys = G.selSys := rfl

lemma removeEdge_isSpecialEdge_iff {V : Type u} (G : SmDG V) (a b u v : V) :
    (removeEdge G a b).IsSpecialEdge u v ↔ G.IsSpecialEdge u v ∧ ¬ (u = a ∧ v = b) := by
  simp only [SmDG.isSpecialEdge_iff, removeEdge_dirGraph_adj, removeEdge_margSys,
    removeEdge_selSys]; tauto

lemma removeEdge_isOrdinaryEdge_iff {V : Type u} (G : SmDG V) (a b u v : V) :
    (removeEdge G a b).IsOrdinaryEdge u v ↔ G.IsOrdinaryEdge u v ∧ ¬ (u = a ∧ v = b) := by
  simp only [SmDG.isOrdinaryEdge_iff, removeEdge_dirGraph_adj, removeEdge_margSys,
    removeEdge_selSys]; tauto

/-- Removing any directed edge preserves liftability of `G`. -/
theorem isLiftable_removeEdge {V : Type u} [Fintype V] (G : SmDG V) (hLift : G.IsLiftable)
    (a b : V) : (removeEdge G a b).IsLiftable :=
  (SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic _).mpr <|
    ((SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic G).mp hLift).anti fun u v huv ↦
      ((removeEdge_isOrdinaryEdge_iff G a b u v).mp huv).1

/-! ### Sharp repaired Proposition 8 and Corollary 1 -/

private lemma cast_sub_app {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a₁ a₂ : α} (h : a₁ = a₂)
    (ht : β a₁ = β a₂ := congrArg β h) : cast ht (f a₁) = f a₂ := by subst h; rfl

private lemma removeEdge_isOrdinaryEdge_iff_of_isSpecialEdge {V : Type u} (G : SmDG V) {a b : V}
    (hSpec : G.IsSpecialEdge a b) (u v : V) :
    (removeEdge G a b).IsOrdinaryEdge u v ↔ G.IsOrdinaryEdge u v :=
  ⟨fun h ↦ ((removeEdge_isOrdinaryEdge_iff G a b u v).mp h).1,
   fun h ↦ (removeEdge_isOrdinaryEdge_iff G a b u v).mpr ⟨h, fun ⟨rfl, rfl⟩ ↦
     (G.isOrdinaryEdge_iff.mp h).2 ⟨(G.isSpecialEdge_iff.mp hSpec).2.1,
       (G.isSpecialEdge_iff.mp hSpec).2.2⟩⟩⟩

private abbrev rsOfSpec {V : Type u} {G : SmDG V} {a b : V}
    (e' : (removeEdge G a b).SpecialEdgeType) : G.SpecialEdgeType :=
  ⟨e'.1, ((removeEdge_isSpecialEdge_iff G a b _ _).mp e'.2).1⟩

private def rsToSpec {V : Type u} {G : SmDG V} {a b : V} (hSpec : G.IsSpecialEdge a b)
    (e : G.SpecialEdgeType) (hne : e ≠ ⟨(a, b), hSpec⟩) : (removeEdge G a b).SpecialEdgeType :=
  ⟨e.1, (removeEdge_isSpecialEdge_iff G a b _ _).mpr ⟨e.2, fun ⟨h1, h2⟩ ↦
    hne (Subtype.ext (Prod.ext h1 h2))⟩⟩

private lemma rsOfSpec_ne {V : Type u} {G : SmDG V} {a b : V} (hSpec : G.IsSpecialEdge a b)
    (e' : (removeEdge G a b).SpecialEdgeType) : rsOfSpec e' ≠ ⟨(a, b), hSpec⟩ := fun h ↦
  ((removeEdge_isSpecialEdge_iff G a b _ _).mp e'.2).2
    (Prod.ext_iff.mp (congrArg (fun z : G.SpecialEdgeType ↦ z.1) h))

private lemma obsDominates_removeEdge {V : Type u} [Fintype V] (G : SmDG V) (hLift : G.IsLiftable)
    (a b : V) (α : V → Type v) [∀ x, Fintype (α x)] :
    ObsDominates ((removeEdge G a b).canDAG (isLiftable_removeEdge G hLift a b))
      (G.canDAG hLift) α := by
  let G' := removeEdge G a b
  exact obsDominates_of_isSubgraph (D := G'.canDAG (isLiftable_removeEdge G hLift a b))
    (D' := G.canDAG hLift)
    { embM := ⟨Sum.map rsOfSpec fun A' ↦ ⟨A'.1, A'.2⟩, by
        rintro (_ | _) (_ | _) h <;> dsimp at h
        · injection h with h'
          exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.SpecialEdgeType ↦ z.1) h'))
        · cases h
        · cases h
        · injection h with h'; exact congrArg Sum.inr (Subtype.ext (congrArg Subtype.val h'))⟩
      embS := ⟨Sum.map rsOfSpec fun B' ↦ ⟨B'.1, B'.2⟩, by
        rintro (_ | _) (_ | _) h <;> dsimp at h
        · injection h with h'
          exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.SpecialEdgeType ↦ z.1) h'))
        · cases h
        · cases h
        · injection h with h'; exact congrArg Sum.inr (Subtype.ext (congrArg Subtype.val h'))⟩
      map_adj := fun {u w} huv ↦ by
        rcases u with _ | (_ | _) | (_ | _) <;> rcases w with _ | (_ | _) | (_ | _) <;>
          try exact huv.elim
        exacts [((removeEdge_isOrdinaryEdge_iff G a b _ _).mp huv).1, huv, huv, huv,
          congrArg rsOfSpec huv, huv] } α

private noncomputable def rsPaSe₀ {V : Type u} [Fintype V] {G : SmDG V} {α : V → Type v}
    [∀ x, Fintype (α x)] (a b : V) (hSpec : G.IsSpecialEdge a b) (P0 : CausalParam G.canGraph α)
    (val_a : α a) (xe₀ : P0.αM (canInlM ⟨(a, b), hSpec⟩)) :
    ∀ w : G.canGraph.graph.inNeighborSet (.sel (canInlS ⟨(a, b), hSpec⟩)), P0.vertexSpace w.1
  | ⟨.vis u, hu⟩ => .up (cast (congrArg α (Digraph.mem_inNeighborSet_iff.mp hu : u = a).symm) val_a)
  | ⟨.marg (.inl e), hu⟩ => cast (congrArg (fun z ↦ P0.αM (canInlM z))
      (Digraph.mem_inNeighborSet_iff.mp hu : e = ⟨(a, b), hSpec⟩).symm) xe₀
  | ⟨.marg (.inr A), hu⟩ => (not_inNeighborSet_selInl_margInr ⟨(a, b), hSpec⟩ A hu).elim
  | ⟨.sel _, hu⟩ => elimSel_canGraph hu

private lemma rsHpaSe₀ {V : Type u} [Fintype V] {G : SmDG V} {α : V → Type v} [∀ x, Fintype (α x)]
    (a b : V) (hSpec : G.IsSpecialEdge a b) (P0 : CausalParam G.canGraph α) (xV : ∀ x, α x)
    (xM : ∀ m, P0.αM m) (val_a : α a) (hxV : xV a = val_a) :
    (fun w : G.canGraph.graph.inNeighborSet (.sel (canInlS ⟨(a, b), hSpec⟩)) ↦
      P0.mkAssign xV xM P0.zeroS w.1) = rsPaSe₀ a b hSpec P0 val_a (xM (canInlM ⟨(a, b), hSpec⟩))
    := by
  funext ⟨u, hu⟩; rcases u with u | (e | A) | _
  · obtain rfl : u = a := hu; dsimp only [rsPaSe₀]; rw [P0.mkAssign_vis, hxV, cast_eq]
  · obtain rfl : e = ⟨(a, b), hSpec⟩ := hu; dsimp only [rsPaSe₀]
    rw [P0.mkAssign_marg xV xM P0.zeroS (canInlM ⟨(a, b), hSpec⟩), cast_eq]
  exacts [(not_inNeighborSet_selInl_margInr ⟨(a, b), hSpec⟩ A hu).elim, elimSel_canGraph hu]

private lemma rs_fwd_helper {V : Type u} [Fintype V] {α : V → Type v} [∀ x, Fintype (α x)]
    (G : SmDG V) (hLift : G.IsLiftable) (a b : V) (hSpec : G.IsSpecialEdge a b) (V_m : Set V)
    (hVm : V_m ∈ G.margSys.nonemptyMaxFaces) (hbVm : b ∈ V_m)
    (hLift' : (removeEdge G a b).IsLiftable) (P : CausalParam (G.canDAG hLift).toCausalGraph α)
    (hsel : 0 < smoSelProb P)
    (ancVal : P.αM (canInrM ⟨V_m, hVm⟩) → P.αM (canInlM ⟨(a, b), hSpec⟩) → ∀ v : V, α v)
    (hAncUniq : ∀ xV xM, (∀ v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a},
        xV v = P.visFun v fun w ↦ P.mkAssign xV xM P.zeroS w.1) →
      ∀ v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a},
        xV v = ancVal (xM (canInrM ⟨V_m, hVm⟩)) (xM (canInlM ⟨(a, b), hSpec⟩)) v) :
    ∃ P' : CausalParam ((removeEdge G a b).canDAG hLift').toCausalGraph α,
      0 < smoSelProb P' ∧ smoDist P = smoDist P' := by classical
  let G' := removeEdge G a b; let P0 : CausalParam G.canGraph α := P
  let e₀ : G.SpecialEdgeType := ⟨(a, b), hSpec⟩
  let m₀ : G.MargFaceType := ⟨V_m, hVm⟩; let m₀' : G'.MargFaceType := ⟨V_m, hVm⟩
  let w₀ (p : P0.αM (canInrM m₀) × P0.αM (canInlM e₀)) : ℝ :=
    P0.K (.marg (canInrM m₀)) (emptyMargPa_canGraph _) p.1 *
      P0.K (.marg (canInlM e₀)) (emptyMargPa_canGraph _) p.2 *
      P0.K (.sel (canInlS e₀)) (rsPaSe₀ a b hSpec P0 (ancVal p.1 p.2 a) p.2)
        (P0.zeroS (canInlS e₀))
  have hw₀ : ∀ p, 0 ≤ w₀ p := fun _ ↦ mul_nonneg (mul_nonneg (P0.isCPT.nonneg _ _ _)
    (P0.isCPT.nonneg _ _ _)) (P0.isCPT.nonneg _ _ _)
  let Z : ℝ := ∑ p, w₀ p
  have hZ_pos : 0 < Z := by
    obtain ⟨xV, xM, hpos⟩ := pos_of_smoSelProb_pos G P hsel
    obtain ⟨hv, hmE, hmA, hsE, _⟩ := extract_of_bayesian_pos G P0 hpos
    have hwpos : 0 < w₀ (xM (canInrM m₀), xM (canInlM e₀)) := by
      dsimp only [w₀]; rw [← rsHpaSe₀ a b hSpec P0 xV xM _ (hAncUniq xV xM (fun v _ ↦ hv v) a
        (Digraph.subset_ancestralClosure _ _ (Set.mem_singleton a)))]
      exact mul_pos (mul_pos (hmA m₀) (hmE e₀)) (hsE e₀)
    exact lt_of_lt_of_le hwpos (Finset.single_le_sum (fun p _ ↦ hw₀ p) (Finset.mem_univ _))
  let αM' : G'.canGraph.M → Type (max u v)
    | .inl e' => P0.αM (canInlM (rsOfSpec e'))
    | .inr A' => P0.αM (canInrM ⟨A'.1, A'.2⟩) × ({_u : Unit // A' = m₀'} → P0.αM (canInlM e₀))
  let αS' : G'.canGraph.S → Type (max u v)
    | .inl e' => P0.αS (canInlS (rsOfSpec e')) | .inr B' => P0.αS (canInrS ⟨B'.1, B'.2⟩)
  let pullVis (v : V) (pa' : ∀ u' : G'.canGraph.graph.inNeighborSet (.vis v),
      causalSpaceFamily α αM' αS' u'.1) :
      ∀ u : G.canGraph.graph.inNeighborSet (.vis v), P0.vertexSpace u.1
    | ⟨.vis w, hw⟩ =>
        pa' ⟨.vis w, (removeEdge_isOrdinaryEdge_iff_of_isSpecialEdge G hSpec w v).mpr hw⟩
    | ⟨.marg (.inl e), hw⟩ => if he : e = e₀ then cast (congrArg (fun z ↦ P0.αM (canInlM z))
          he.symm) ((pa' ⟨.marg (canInrM m₀'), (show v ∈ V_m from (show v = b from
          (Digraph.mem_inNeighborSet_iff.mp hw).trans
            (congrArg (fun z : G.SpecialEdgeType ↦ z.1.2) he)) ▸ hbVm)⟩).2 ⟨(), rfl⟩)
        else pa' ⟨.marg (canInlM (rsToSpec hSpec e he)), hw⟩
    | ⟨.marg (.inr A), hw⟩ => (pa' ⟨.marg (canInrM ⟨A.1, A.2⟩), hw⟩).1
    | ⟨.sel _, hw⟩ => elimSel_canGraph hw
  let margK' (m' : G'.canGraph.M) (_ : ∀ u' : G'.canGraph.graph.inNeighborSet (.marg m'),
      causalSpaceFamily α αM' αS' u'.1) (x : αM' m') : ℝ := match m', x with
    | .inl e', x => P0.K (.marg (canInlM (rsOfSpec e'))) (emptyMargPa_canGraph _) x
    | .inr A', x => if h : A' = m₀' then
        Z⁻¹ * w₀ (cast (congrArg (fun z ↦ P0.αM (canInrM ⟨z.1, z.2⟩)) h) x.1, x.2 ⟨(), h⟩)
      else P0.K (.marg (canInrM ⟨A'.1, A'.2⟩)) (emptyMargPa_canGraph _) x.1
  let selK' : ∀ s' : G'.canGraph.S, (∀ u' : G'.canGraph.graph.inNeighborSet (.sel s'),
      causalSpaceFamily α αM' αS' u'.1) → αS' s' → ℝ
    | .inl e', pa', y => P0.K (.sel (canInlS (rsOfSpec e')))
        (pullSelInlSpec rsOfSpec (fun _ ↦ rfl) (fun _ x ↦ x) e' pa') y
    | .inr B', pa', y => P0.K (.sel (canInrS ⟨B'.1, B'.2⟩))
        (pullSelInr (G₁ := G) (G₂ := G') rfl ⟨B'.1, B'.2⟩ pa') y
  let P' : CausalParam G'.canGraph α := @CausalParam.ofKernels V G'.canGraph α _ αM'
    (fun | .inl _ => P0.instFintypeαM _ | .inr _ => @instFintypeProd _ _ (P0.instFintypeαM _) _)
    (fun | .inl _ => P0.instNonemptyαM _
         | .inr _ => ⟨((P0.instNonemptyαM _).some, fun _ ↦ (P0.instNonemptyαM _).some)⟩)
    αS' (fun | .inl _ => P0.instFintypeαS _ | .inr B' => P0.instFintypeαS (canInrS ⟨B'.1, B'.2⟩))
    (fun | .inl e' => P0.zeroS (canInlS (rsOfSpec e')) | .inr B' => P0.zeroS (canInrS ⟨B'.1, B'.2⟩))
    (fun v pa' ↦ P0.visFun v (pullVis v pa')) margK' selK'
    (fun m' pa' ↦ by
      rcases m' with e' | A'
      · exact P0.isCPT (.marg (canInlM (rsOfSpec e'))) (emptyMargPa_canGraph _)
      · by_cases h : A' = m₀'
        · subst h; let eqv : αM' (.inr m₀') ≃ P0.αM (canInrM m₀) × P0.αM (canInlM e₀) :=
            ⟨fun x ↦ (x.1, x.2 ⟨(), rfl⟩), fun p ↦ (p.1, fun _ ↦ p.2),
              fun _ ↦ Prod.ext rfl (funext fun ⟨(), _⟩ ↦ rfl), fun _ ↦ rfl⟩
          rw [show margK' (.inr m₀') pa' = (fun p ↦ Z⁻¹ * w₀ p) ∘ eqv from funext fun x ↦ by
            dsimp only [margK', eqv, Function.comp_apply]; rw [dite_eq_left rfl, cast_eq]; rfl]
          exact @IsProbDist.comp_equiv _ _ (@instFintypeProd _ _ (P0.instFintypeαM _) _)
            (@instFintypeProd _ _ (P0.instFintypeαM _) (P0.instFintypeαM _)) _
            (isProbDist_mul_inv hw₀ hZ_pos) eqv
        · let eqv : αM' (.inr A') ≃ P0.αM (canInrM ⟨A'.1, A'.2⟩) :=
            ⟨Prod.fst, fun y ↦ (y, fun ⟨_, h'⟩ ↦ (h h').elim),
              fun _ ↦ Prod.ext rfl (funext fun ⟨_, h'⟩ ↦ (h h').elim), fun _ ↦ rfl⟩
          rw [show margK' (.inr A') pa' = P0.K (.marg (canInrM ⟨A'.1, A'.2⟩))
              (emptyMargPa_canGraph _) ∘ eqv from funext fun _ ↦ dite_eq_right h]
          exact @IsProbDist.comp_equiv _ _ (@instFintypeProd _ _ (P0.instFintypeαM _) _)
            (instFintypeCausalSpaceFamily (α := α) (αM := P0.αM) (αS := P0.αS)
              (.marg (canInrM ⟨A'.1, A'.2⟩))) _
            (P0.isCPT (.marg (canInrM ⟨A'.1, A'.2⟩)) (emptyMargPa_canGraph _)) eqv)
    (fun | .inl e', pa' => P0.isCPT (.sel (canInlS (rsOfSpec e')))
             (pullSelInlSpec rsOfSpec (fun _ ↦ rfl) (fun _ x ↦ x) e' pa')
         | .inr B', pa' => P0.isCPT (.sel (canInrS ⟨B'.1, B'.2⟩))
             (pullSelInr (G₁ := G) (G₂ := G') rfl ⟨B'.1, B'.2⟩ pa'))
  let eM : (∀ m' : G'.canGraph.M, P'.αM m') ≃ (∀ m : G.canGraph.M, P0.αM m) :=
    { toFun := fun y m ↦ match m with
        | .inl e => if he : e = e₀ then cast (congrArg (fun z ↦ P0.αM (canInlM z)) he.symm)
            ((y (canInrM m₀')).2 ⟨(), rfl⟩) else y (canInlM (rsToSpec hSpec e he))
        | .inr A => (y (canInrM ⟨A.1, A.2⟩)).1
      invFun := fun x m' ↦ match m' with
        | .inl e' => x (canInlM (rsOfSpec e'))
        | .inr A' => (x (canInrM ⟨A'.1, A'.2⟩), fun _ ↦ x (canInlM e₀))
      left_inv := fun _ ↦ funext fun m' ↦ match m' with
        | .inl e' => dite_eq_right (rsOfSpec_ne hSpec e')
        | .inr _ => Prod.ext rfl (funext fun ⟨(), h⟩ ↦ by
            cases h; exact (dite_eq_left rfl).trans (cast_eq _ _))
      right_inv := fun _ ↦ funext fun m ↦ match m with
        | .inl e => by by_cases he : e = e₀
                       · subst he; exact (dite_eq_left rfl).trans (cast_eq _ _)
                       · exact dite_eq_right he
        | .inr _ => rfl }
  have heM_e₀ (y) : eM y (canInlM e₀) = (y (canInrM m₀')).2 ⟨(), rfl⟩ :=
    (dite_eq_left rfl).trans (cast_eq _ _)
  have heM_ne y {e : G.SpecialEdgeType} (he : e ≠ e₀) :
      eM y (canInlM e) = y (canInlM (rsToSpec hSpec e he)) := dite_eq_right he
  have hPull xV y v : pullVis v (fun w' ↦ P'.mkAssign xV y P'.zeroS w'.1) =
      (fun w ↦ P0.mkAssign xV (eM y) P0.zeroS w.1 :
        ∀ w : G.canGraph.graph.inNeighborSet (.vis v), P0.vertexSpace w.1) := by
    funext ⟨u, hu⟩; rcases u with w | (e | A) | _
    · dsimp only [pullVis]; rw [P'.mkAssign_vis, P0.mkAssign_vis]
    · dsimp only [pullVis]; by_cases he : e = e₀
      · subst he; exact (dite_eq_left rfl).trans <| (cast_eq _ _).trans <|
          (congrArg (fun x : αM' (canInrM m₀') ↦ x.2 ⟨(), rfl⟩)
            (P'.mkAssign_marg xV y P'.zeroS _)).trans <|
          (heM_e₀ y).symm.trans (P0.mkAssign_marg xV _ P0.zeroS _).symm
      · exact (dite_eq_right he).trans <| (P'.mkAssign_marg xV y P'.zeroS _).trans <|
          (heM_ne y he).symm.trans (P0.mkAssign_marg xV _ P0.zeroS _).symm
    · exact (congrArg Prod.fst (P'.mkAssign_marg xV y P'.zeroS (canInrM ⟨A.1, A.2⟩))).trans
        (P0.mkAssign_marg xV (eM y) P0.zeroS (canInrM A)).symm
    · exact elimSel_canGraph hu
  have hBay xV y : bayesianJointDist G'.canGraph.graph P'.K (P'.mkAssign xV y P'.zeroS) =
      Z⁻¹ * bayesianJointDist G.canGraph.graph P0.K (P0.mkAssign xV (eM y) P0.zeroS) := by
    let xm₀ := (y (canInrM m₀')).1; let xe₀ := (y (canInrM m₀')).2 ⟨(), rfl⟩
    by_cases hAgree : ∀ v ∈ G'.dirGraph.ancestralClosure {a}, xV v = ancVal xm₀ xe₀ v
    · rw [bayesianJointDist_canGraph G' P' xV y, bayesianJointDist_canGraph G P0 xV (eM y),
        Fintype.prod_eq_mul_prod_subtype_ne (fun e ↦ P0.K (.marg (canInlM e)) _ _) e₀,
        Fintype.prod_eq_mul_prod_subtype_ne (fun e ↦ P0.K (.sel (canInlS e)) _ _) e₀,
        Fintype.prod_eq_mul_prod_subtype_ne (fun A ↦ P'.K (.marg (canInrM A)) _ _) m₀',
        Fintype.prod_eq_mul_prod_subtype_ne (fun A ↦ P0.K (.marg (canInrM A)) _ _) m₀]
      let eSub : G'.SpecialEdgeType ≃ {e : G.SpecialEdgeType // e ≠ e₀} :=
        ⟨fun e' ↦ ⟨rsOfSpec e', rsOfSpec_ne hSpec e'⟩, fun e ↦ rsToSpec hSpec e.1 e.2,
          fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
      have hV : (∏ b : V, indEq (xV b) (P'.visFun b fun w' ↦ P'.mkAssign xV y P'.zeroS w'.1)) =
          ∏ b : V, indEq (xV b) (P0.visFun b fun w ↦ P0.mkAssign xV (eM y) P0.zeroS w.1) :=
        Finset.prod_congr rfl fun b _ ↦ by rw [ofKernels_visFun, hPull]
      have hME := Fintype.prod_equiv eSub (fun e' ↦ P'.K (.marg (canInlM e'))
          (emptyMargPa_canGraph _) (y (canInlM e')))
        (fun e ↦ P0.K (.marg (canInlM e.1)) (emptyMargPa_canGraph _) (eM y (canInlM e.1))) fun e'
        ↦ (CausalParam.ofKernelsK_marg ..).trans <|
          congrArg _ (heM_ne y (rsOfSpec_ne hSpec e')).symm
      have hMA := Fintype.prod_equiv (⟨fun A ↦ ⟨⟨A.1.1, A.1.2⟩, fun h ↦ A.2 (Subtype.ext
          (congrArg Subtype.val h))⟩, fun A ↦ ⟨⟨A.1.1, A.1.2⟩, fun h ↦ A.2 (Subtype.ext
          (congrArg Subtype.val h))⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩ :
          {A : G'.MargFaceType // A ≠ m₀'} ≃ {A : G.MargFaceType // A ≠ m₀})
        (fun A ↦ P'.K (.marg (canInrM A.1)) (emptyMargPa_canGraph _) (y (canInrM A.1)))
        (fun A ↦ P0.K (.marg (canInrM A.1)) (emptyMargPa_canGraph _) (eM y (canInrM A.1)))
        fun A ↦ (CausalParam.ofKernelsK_marg ..).trans <| by
          dsimp only [margK']; exact dite_eq_right A.2
      have hMA0 : P'.K (.marg (canInrM m₀')) (emptyMargPa_canGraph _) (y (canInrM m₀')) =
          Z⁻¹ * w₀ (xm₀, xe₀) := (CausalParam.ofKernelsK_marg ..).trans
        (by dsimp only [margK']; rw [dite_eq_left rfl, cast_eq])
      have hSE := Fintype.prod_equiv eSub (fun e' ↦ P'.K (.sel (canInlS e'))
          (fun w' ↦ P'.mkAssign xV y P'.zeroS w'.1) (P'.zeroS (canInlS e')))
        (fun e ↦ P0.K (.sel (canInlS e.1)) (fun w ↦ P0.mkAssign xV (eM y) P0.zeroS w.1)
          (P0.zeroS (canInlS e.1))) fun e' ↦ (CausalParam.ofKernelsK_sel ..).trans <|
        congrArg (fun pa ↦ P0.K _ pa _) (pullSelInlSpec_mkAssign rsOfSpec (fun _ ↦ rfl) P0 P'
          (fun _ x ↦ x) e' xV _ _ _ _ (heM_ne y (rsOfSpec_ne hSpec e')).symm)
      have hSE0 : P0.K (.sel (canInlS e₀)) (fun w ↦ P0.mkAssign xV (eM y) P0.zeroS w.1)
          (P0.zeroS (canInlS e₀)) = P0.K (.sel (canInlS e₀))
            (rsPaSe₀ a b hSpec P0 (ancVal xm₀ xe₀ a) xe₀) (P0.zeroS (canInlS e₀)) :=
        have hax := hAgree a (Digraph.subset_ancestralClosure _ _ (Set.mem_singleton a))
        congrArg (fun pa ↦ P0.K _ pa _) ((rsHpaSe₀ a b hSpec P0 xV (eM y) _ hax).trans
          (congrArg (rsPaSe₀ a b hSpec P0 _) (heM_e₀ y)))
      have hSB := Fintype.prod_equiv (⟨fun B ↦ ⟨B.1, B.2⟩, fun B ↦ ⟨B.1, B.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ : G'.SelFaceType ≃ G.SelFaceType)
        (fun B ↦ P'.K (.sel (canInrS B)) (fun w' ↦ P'.mkAssign xV y P'.zeroS w'.1)
          (P'.zeroS (canInrS B)))
        (fun B ↦ P0.K (.sel (canInrS B)) (fun w ↦ P0.mkAssign xV (eM y) P0.zeroS w.1)
          (P0.zeroS (canInrS B))) fun B' ↦ (CausalParam.ofKernelsK_sel ..).trans <| by
        dsimp only [selK']; exact congrArg (fun pa ↦ P0.K _ pa _)
          (pullSelInr_mkAssign (G₁ := G) (G₂ := G') rfl P0 P' ⟨B'.1, B'.2⟩ xV _ _ _ _)
      refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) hV (congrArg₂ (· * ·) hME
        (congrArg₂ (· * ·) hMA0 hMA))) (congrArg₂ (· * ·) hSE hSB)).trans ?_
      rw [hSE0]; dsimp only [w₀]; rw [heM_e₀ y, show eM y (canInrM m₀) = xm₀ from rfl]; ring
    · have h0 (h1 : ∀ v ∈ G'.dirGraph.ancestralClosure {a},
          xV v = P0.visFun v fun w ↦ P0.mkAssign xV (eM y) P0.zeroS w.1) : False := by
        have hEq := hAncUniq xV (eM y) h1; rw [heM_e₀ y] at hEq; exact hAgree hEq
      have hL : bayesianJointDist G'.canGraph.graph P'.K (P'.mkAssign xV y P'.zeroS) = 0 :=
        by_contra fun hnz ↦ h0 fun v _ ↦ by
          rw [(extract_of_bayesian_pos G' P' (lt_of_le_of_ne (bayesian_nonneg G' P' xV y)
            (Ne.symm hnz))).1 v, ofKernels_visFun, hPull]
      have hR : bayesianJointDist G.canGraph.graph P0.K (P0.mkAssign xV (eM y) P0.zeroS) = 0 :=
        by_contra fun hnz ↦ h0 fun v _ ↦ (extract_of_bayesian_pos G P0
          (lt_of_le_of_ne (bayesian_nonneg G P0 xV (eM y)) (Ne.symm hnz))).1 v
      rw [hL, hR, mul_zero]
  have hW xV : smoJointWeight P' xV = Z⁻¹ * smoJointWeight P0 xV := by
    have : ∀ m', Fintype (P'.αM m') := P'.instFintypeαM
    rw [smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype]
    exact (Fintype.sum_equiv eM _ _ (hBay xV)).trans (Finset.mul_sum _ _ _).symm
  have hDist := smoDist_eq_of_smoJointWeight_smul P' P0 (inv_pos.mpr hZ_pos) hW
  exact ⟨P', hDist.1.mpr hsel, hDist.2.symm⟩

/-- Sharp repaired Proposition 8 (`prop:special-edge-in-district-removal`): removing a special
edge `a → b` inside a maximal marginalized face `V_m` (`b ∈ V_m`) preserves observational
equivalence whenever no vertex of `an_{G'}(a)` belongs to any marginalized face outside `V_m` or
has an incoming special edge in `G' = removeEdge G a b`. -/
theorem obsEquiv_removeSpecialEdge_of_ancestors_in_district {V : Type u} [Fintype V]
    (G : SmDG V) (hLift : G.IsLiftable) (a b : V) (hSpec : G.IsSpecialEdge a b)
    (V_m : Set V) (hVm : V_m ∈ G.margSys.nonemptyMaxFaces) (hbVm : b ∈ V_m)
    (hAncMarg : ∀ v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a},
      ∀ A ∈ (removeEdge G a b).margSys, v ∈ A → A ⊆ V_m)
    (hAncSpec : ∀ v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a},
      ∀ u, ¬ (removeEdge G a b).IsSpecialEdge u v)
    (α : V → Type v) [∀ x, Fintype (α x)] :
    SmDG.ObsEquiv G (removeEdge G a b) hLift (isLiftable_removeEdge G hLift a b) α := by
  classical
  let hLift' := isLiftable_removeEdge G hLift a b
  rw [SmDG.obsEquiv_iff, obsEquiv_iff]
  refine Set.Subset.antisymm ?_ (obsDominates_iff.mp (obsDominates_removeEdge G hLift a b α))
  refine obsDominates_iff.mp <| obsDominates_of_forall_param fun P hsel ↦ ?_
  obtain ⟨xV0, _, _⟩ := pos_of_smoSelProb_pos G P hsel
  have hAcyc' := (SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic (removeEdge G a b)).mp hLift'
  obtain ⟨σ, hσ⟩ := hAcyc'.exists_isTopologicalOrdering
  let rank : V → ℕ := fun v ↦ (σ.symm v).val
  have hRankOrd : ∀ u v, (removeEdge G a b).IsOrdinaryEdge u v → rank u < rank v := fun u v huv ↦
    (Digraph.IsAcyclic.isTopologicalOrdering_iff_adj_imp_lt hAcyc').mp hσ huv
  have he₀ {v} (hv : v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a}) (e : G.SpecialEdgeType)
      (hw : G.canGraph.graph.Adj (.marg (canInlM e)) (.vis v)) : e = ⟨(a, b), hSpec⟩ :=
    by_contra fun hne ↦ hAncSpec v hv e.1.1 ((removeEdge_isSpecialEdge_iff G a b _ _).mpr
      ⟨(show v = e.1.2 from hw) ▸ e.2, fun ⟨h1, h2⟩ ↦
        hne (Subtype.ext (Prod.ext h1 ((show v = e.1.2 from hw).symm.trans h2)))⟩)
  have hAm₀ {v} (hv : v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a}) (A : G.MargFaceType)
      (hw : G.canGraph.graph.Adj (.marg (canInrM A)) (.vis v)) : A = ⟨V_m, hVm⟩ :=
    let hAm := nonemptyMaxFaces_spec A.2; let hSub : A.1 ⊆ V_m := hAncMarg v hv A.1 hAm.1 hw
    Subtype.ext (Set.Subset.antisymm hSub (hAm.2.1.2 (nonemptyMaxFaces_spec hVm).1 hSub))
  let ancVal (xm₀ : P.αM (canInrM ⟨V_m, hVm⟩)) (xe₀ : P.αM (canInlM ⟨(a, b), hSpec⟩)) (v : V) :
      α v := (measure rank).wf.fix (fun v rec ↦
    if hv : v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a} then
      P.visFun v fun ⟨u, hu⟩ ↦ match u, hu with
        | .vis w, hw => .up (rec w (hRankOrd w v
            ((removeEdge_isOrdinaryEdge_iff_of_isSpecialEdge G hSpec w v).mpr hw)))
        | .marg (.inl e), hw =>
            cast (congrArg (fun z ↦ P.αM (canInlM z)) (he₀ hv e hw).symm) xe₀
        | .marg (.inr A), hw =>
            cast (congrArg (fun z ↦ P.αM (canInrM z)) (hAm₀ hv A hw).symm) xm₀
        | .sel _, hw => elimSel_canGraph hw
    else xV0 v) v
  refine rs_fwd_helper G hLift a b hSpec V_m hVm hbVm hLift' P hsel ancVal
    fun xV xM hvEq v hv ↦ (measure rank).wf.induction (C := fun v ↦
      v ∈ (removeEdge G a b).dirGraph.ancestralClosure {a} →
        xV v = ancVal (xM (canInrM ⟨V_m, hVm⟩)) (xM (canInlM ⟨(a, b), hSpec⟩)) v)
      v (fun v ih hv ↦ ?_) hv
  rw [hvEq v hv]; dsimp only [ancVal]; rw [WellFounded.fix_eq]; dsimp only; rw [dite_eq_left hv]
  congr 1; funext ⟨u, hu⟩; rcases u with w | (e | A) | _
  · rw [P.mkAssign_vis]
    have hw' := (removeEdge_isOrdinaryEdge_iff_of_isSpecialEdge G hSpec w v).mpr hu
    exact congrArg ULift.up (ih w (hRankOrd w v hw') (Digraph.isAncestral_ancestralClosure _ _
      ((removeEdge G a b).isOrdinaryEdge_iff.mp hw').1 hv))
  · rw [P.mkAssign_marg _ _ _ (canInlM e)]
    exact (cast_sub_app (fun z ↦ xM (canInlM z)) (he₀ hv e hu).symm).symm
  · rw [P.mkAssign_marg _ _ _ (canInrM A)]
    exact (cast_sub_app (fun z ↦ xM (canInrM z)) (hAm₀ hv A hu).symm).symm
  · exact elimSel_canGraph hu

/-- Sharp repaired Corollary 1 (`prop:self-loop-smo-equivalent`): removing a special self-loop
`a → a` preserves observational equivalence whenever every marginalized face intersecting
`an_{G'}(a)` lies in `V_m` and no vertex of `an_{G'}(a)` has an incoming special edge in
`G' = removeEdge G a a`. -/
theorem obsEquiv_removeSelfLoop_of_ancestors_in_district {V : Type u} [Fintype V]
    (G : SmDG V) (hLift : G.IsLiftable) (a : V) (hSpec : G.IsSpecialEdge a a)
    (V_m : Set V) (hVm : V_m ∈ G.margSys.nonemptyMaxFaces)
    (hAncMarg : ∀ v ∈ (removeEdge G a a).dirGraph.ancestralClosure {a},
      ∀ A ∈ (removeEdge G a a).margSys, v ∈ A → A ⊆ V_m)
    (hAncSpec : ∀ v ∈ (removeEdge G a a).dirGraph.ancestralClosure {a},
      ∀ u, ¬ (removeEdge G a a).IsSpecialEdge u v)
    (α : V → Type v) [∀ x, Fintype (α x)] :
    SmDG.ObsEquiv G (removeEdge G a a) hLift (isLiftable_removeEdge G hLift a a) α :=
  let haVm : a ∈ V_m := Set.singleton_subset_iff.mp <| hAncMarg a
    (Digraph.subset_ancestralClosure _ _ (Set.mem_singleton a)) {a}
    ((G.isSpecialEdge_iff.mp hSpec).2.2) (Set.mem_singleton a)
  obsEquiv_removeSpecialEdge_of_ancestors_in_district G hLift a a hSpec V_m hVm haVm
    hAncMarg hAncSpec α

/-- Non-vacuity witness on `Fin 4` (`0 → 1 → 2 → 3`, `L = cl({0, 1, 2}) ∪ cl({3})`, `S = cl({1})`)
satisfying all hypotheses of `obsEquiv_removeSpecialEdge_of_ancestors_in_district` for removing
special edge `1 → 2` over any finite alphabets `α`. -/
theorem prop8_repaired_fin4_witness :
    ∃ (G : SmDG (Fin 4)) (hLift : G.IsLiftable) (V_m : Set (Fin 4)),
      G.IsSpecialEdge 1 2 ∧ V_m ∈ G.margSys.nonemptyMaxFaces ∧ (1 : Fin 4) ∈ V_m ∧
        (2 : Fin 4) ∈ V_m ∧ (∀ (α : Fin 4 → Type v) [∀ x, Fintype (α x)],
          SmDG.ObsEquiv G (removeEdge G 1 2) hLift (isLiftable_removeEdge G hLift 1 2) α) := by
  let G : SmDG (Fin 4) :=
    ⟨{ Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) },
      IndependenceSystem.ofGenerator {{0, 1, 2}, {3}}, IndependenceSystem.ofGenerator {{1}}⟩
  have hSpec12 : G.IsSpecialEdge 1 2 := G.isSpecialEdge_iff.mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
    by simp [G], IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨{0, 1, 2}, Or.inl rfl,
      by simp⟩)⟩
  have hLift : G.IsLiftable := G.isLiftable_iff_ordinaryDigraph_isAcyclic.mpr <| isAcyclic_of_lt
    fun _ _ huv ↦ by rcases (G.isOrdinaryEdge_iff.mp huv).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> decide
  have hVm : ({0, 1, 2} : Set (Fin 4)) ∈ G.margSys.nonemptyMaxFaces :=
    (mem_nonemptyMaxFaces_ofGenerator_iff {{0, 1, 2}, {3}} (by rintro _ (rfl | rfl) <;> simp)
      (by rintro _ (rfl | rfl) _ (rfl | rfl) h; exacts [rfl, absurd (h (show (0 : Fin 4) ∈ _ by
        simp)) (by simp), absurd (h (show (3 : Fin 4) ∈ _ by simp)) (by simp), rfl])).mpr
      (Or.inl rfl)
  have hAnc {v : Fin 4} (hv : v ∈ (removeEdge G 1 2).dirGraph.ancestralClosure {1}) :
      v = 0 ∨ v = 1 := by
    obtain ⟨s, hs, hrt⟩ := Digraph.mem_ancestralClosure_iff.mp hv
    rw [Set.mem_singleton_iff.mp hs] at hrt
    have go : ∀ {u w : Fin 4}, Relation.ReflTransGen (removeEdge G 1 2).dirGraph.Adj u w →
        (w = 0 ∨ w = 1) → (u = 0 ∨ u = 1) := fun h1 hw ↦ by
      induction h1 with
      | refl => exact hw
      | @tail y z _ hyz ih =>
        rcases hyz with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
        exacts [ih (Or.inl rfl), (hne ⟨rfl, rfl⟩).elim,
          by rcases hw with h | h <;> exact absurd h (by decide)]
    exact go hrt (Or.inr rfl)
  exact ⟨G, hLift, {0, 1, 2}, hSpec12, hVm, by simp, by simp, fun α _ ↦
    obsEquiv_removeSpecialEdge_of_ancestors_in_district G hLift 1 2 hSpec12 {0, 1, 2} hVm (by simp)
      (fun v hv A hA hvA ↦ by
        rcases IndependenceSystem.mem_ofGenerator_iff.mp hA with rfl | ⟨C, rfl | rfl, hAC⟩
        · exact Set.empty_subset _
        · exact hAC
        · exfalso; rcases hAnc hv with rfl | rfl <;>
            have := Set.mem_singleton_iff.mp (hAC hvA) <;> contradiction)
      (fun v hv u hsp ↦ by
        rcases (removeEdge_isSpecialEdge_iff G 1 2 u v).mp hsp with ⟨hGsp, hne⟩
        rcases (G.isSpecialEdge_iff.mp hGsp).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h0 : ({0} : Set (Fin 4)) ∈ G.selSys := (G.isSpecialEdge_iff.mp hGsp).2.1
          simp [G] at h0
        · exact hne ⟨rfl, rfl⟩
        · rcases hAnc hv with h | h <;> exact absurd h (by decide)) α⟩

end Papers.arxiv_2509_20433

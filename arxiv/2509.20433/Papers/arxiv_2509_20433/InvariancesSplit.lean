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

public import Papers.arxiv_2509_20433.CanonicalDefs
import Papers.arxiv_2509_20433.InvariancesSpecial
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Interventional Invariance for Splitting `m → s` Arrows

This module proves Proposition 3 (`prop:splitarrows`) of `arXiv:2509.20433` (Section 4.3 and
Appendix B.3), establishing that splitting non-special `m → s` arrows into special edges
`a → s_{ab} ← m_{ab} → b` over all pairs `(a, b) ∈ visParentsSel(s) × visChildrenMarg(m)` preserves
Observe&Do equivalence and produces a DAG satisfying `CausalGraph.IsSplit`.

## Main declarations

- `Papers.«arxiv-2509.20433».obsAndDoEquiv_splitMtoSAt_core`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_splitMtoSAt`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_splitMtoS`
- `Papers.«arxiv-2509.20433».isSplit_splitMtoS`
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

private abbrev splitInlM {V : Type u} [Fintype V] {D : CausalDAG V} {m : D.M} {s : D.S}
    (m' : D.M) : (splitMtoSAt D m s).M := .inl m'
private abbrev splitInrM {V : Type u} [Fintype V] {D : CausalDAG V} {m : D.M} {s : D.S}
    (p : D.visParentsSel s × D.visChildrenMarg m) : (splitMtoSAt D m s).M := .inr p
private abbrev splitInlS {V : Type u} [Fintype V] {D : CausalDAG V} {m : D.M} {s : D.S}
    (s' : D.S) : (splitMtoSAt D m s).S := .inl s'
private abbrev splitInrS {V : Type u} [Fintype V] {D : CausalDAG V} {m : D.M} {s : D.S}
    (p : D.visParentsSel s × D.visChildrenMarg m) : (splitMtoSAt D m s).S := .inr p

private lemma prod_splitMtoSAt_M {V : Type u} [Fintype V] (D : CausalDAG V) (m : D.M) (s : D.S)
    [instP : Fintype (D.visParentsSel s × D.visChildrenMarg m)] (f : (splitMtoSAt D m s).M → ℝ) :
    (∏ m'' : (splitMtoSAt D m s).M, f m'') =
      (∏ m' : D.M, f (.inl m')) * ∏ p : D.visParentsSel s × D.visChildrenMarg m, f (.inr p) :=
  (congrArg (fun inst ↦ @Finset.prod _ _ _ (@Finset.univ _ inst) f) (Subsingleton.elim
    (splitMtoSAt D m s).instFintypeM (@instFintypeSum D.M _ D.instFintypeM instP))).trans
    (Fintype.prod_sum_type f)

private lemma prod_splitMtoSAt_S {V : Type u} [Fintype V] (D : CausalDAG V) (m : D.M) (s : D.S)
    [instP : Fintype (D.visParentsSel s × D.visChildrenMarg m)] (f : (splitMtoSAt D m s).S → ℝ) :
    (∏ s'' : (splitMtoSAt D m s).S, f s'') =
      (∏ s' : D.S, f (.inl s')) * ∏ p : D.visParentsSel s × D.visChildrenMarg m, f (.inr p) :=
  (congrArg (fun inst ↦ @Finset.prod _ _ _ (@Finset.univ _ inst) f) (Subsingleton.elim
    (splitMtoSAt D m s).instFintypeS (@instFintypeSum D.S _ D.instFintypeS instP))).trans
    (Fintype.prod_sum_type f)

private lemma not_adj_marg_splitMtoSAt {V : Type u} [Fintype V] {D : CausalDAG V}
    {m : D.M} {s : D.S} (u : (splitMtoSAt D m s).Vertex) (m'' : (splitMtoSAt D m s).M) :
    ¬ (splitMtoSAt D m s).graph.Adj u (.marg m'') := by rcases u with _ | (_ | _) | _ <;> exact id

private lemma not_adj_sel_splitMtoSAt {V : Type u} [Fintype V] {D : CausalDAG V}
    {m : D.M} {s : D.S} (s'' : (splitMtoSAt D m s).S) (w : (splitMtoSAt D m s).Vertex) :
    ¬ (splitMtoSAt D m s).graph.Adj (.sel s'') w := by rcases w with _ | _ | (_ | _) <;> exact id

private lemma K_splitM {V : Type u} [Fintype V] {D : CausalDAG V} {m : D.M} {s : D.S}
    {α : V → Type v} [∀ a, Fintype (α a)] (P' : CausalParam (splitMtoSAt D m s).toCausalGraph α)
    (xSharp xFlat : ∀ a, α a) (xM : ∀ m'', P'.αM m'') (m'' : (splitMtoSAt D m s).M)
    (pa : ∀ u : (splitMtoSAt D m s).graph.inNeighborSet (.marg m''), P'.vertexSpace u.1) :
    P'.K (.marg m'') (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1)
      (P'.mkAssign xFlat xM P'.zeroS (.marg m'')) = P'.K (.marg m'') pa (xM m'') := by
  rw [CausalParam.mkAssign_marg]; congr 1; exact funext fun u ↦
    (not_adj_marg_splitMtoSAt u.1 m'' (Digraph.mem_inNeighborSet_iff.mp u.2)).elim

private lemma K_splitS {V : Type u} [Fintype V] {D : CausalDAG V} {m : D.M} {s : D.S}
    {α : V → Type v} [∀ a, Fintype (α a)] (P' : CausalParam (splitMtoSAt D m s).toCausalGraph α)
    (xSharp xFlat : ∀ a, α a) (xM : ∀ m'', P'.αM m'') (s'' : (splitMtoSAt D m s).S) :
    P'.K (.sel s'') (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1)
      (P'.mkAssign xFlat xM P'.zeroS (.sel s'')) =
    P'.K (.sel s'') (fun u ↦ P'.mkAssign xSharp xM P'.zeroS u.1) (P'.zeroS s'') := by
  rw [CausalParam.mkAssign_sel]

/-! ### Atomic `splitMtoSAt` Observe&Do equivalence -/

private lemma dominates_splitMtoSAt_fwd {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) {m : D.M} {s : D.S}
    (hInjM : ∀ m₁ m₂ : D.M,
      D.graph.Adj (.marg m₁) (.sel s) → D.graph.Adj (.marg m₂) (.sel s) → m₁ = m₂)
    (hInjS : ∀ s₁ s₂ : D.S,
      D.graph.Adj (.marg m) (.sel s₁) → D.graph.Adj (.marg m) (.sel s₂) → s₁ = s₂)
    (hm_s : D.graph.Adj (.marg m) (.sel s)) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoDominates D (splitMtoSAt D m s) α := by
  classical
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hET
  refine obsAndDoDominates_of_forall_param fun P hne ↦ ?_
  have hneVis : ∀ a : V, Nonempty (α a) := nonempty_vis_of_smiPairs_nonempty hne
  let _ : ∀ a : V, Nonempty (ULift.{u} (α a)) := fun a ↦ ⟨ULift.up (hneVis a).some⟩
  let Pair := D.visParentsSel s × D.visChildrenMarg m
  let XVs := ∀ a : D.visParentsSel s, α a.1
  let emptyPaM : ∀ m' : D.M, ∀ u : D.graph.inNeighborSet (.marg m'), P.vertexSpace u.1 :=
    fun m' u ↦ (hNoInM u.1 m' (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  let paS : XVs → P.αM m → ∀ u : D.graph.inNeighborSet (.sel s), P.vertexSpace u.1 :=
    fun xVs xm ⟨u, hu⟩ ↦ match u, hu with
      | .vis a, hu => ULift.up (xVs ⟨a, (CausalGraph.mem_visParentsSel_iff
          (G := D.toCausalGraph)).mpr (Digraph.mem_inNeighborSet_iff.mp hu)⟩)
      | .marg m', hu => cast (congrArg P.αM (hInjM m' m
          (Digraph.mem_inNeighborSet_iff.mp hu) hm_s).symm) xm
      | .sel s', hu => (hNoOutS s' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  let wMS (xVs : XVs) (xm : P.αM m) : ℝ :=
    P.K (.marg m) (emptyPaM m) xm * P.K (.sel s) (paS xVs xm) (P.zeroS s)
  have hwMS_nn : ∀ xVs xm, 0 ≤ wMS xVs xm := fun xVs xm ↦ mul_nonneg
    ((P.isCPT (.marg m) (emptyPaM m)).nonneg xm) ((P.isCPT (.sel s) (paS xVs xm)).nonneg _)
  let Z (xVs : XVs) : ℝ := ∑ xm : P.αM m, wMS xVs xm
  have hZ0 : ∀ xVs, 0 ≤ Z xVs := fun xVs ↦ Finset.sum_nonneg fun xm _ ↦ hwMS_nn xVs xm
  have hZ1 : ∀ xVs, Z xVs ≤ 1 := fun xVs ↦ (Finset.sum_le_sum fun xm _ ↦ mul_le_of_le_one_right
    ((P.isCPT (.marg m) (emptyPaM m)).nonneg xm)
    ((P.isCPT (.sel s) (paS xVs xm)).le_one (P.zeroS s))).trans
    (P.isCPT (.marg m) (emptyPaM m)).sum_eq_one.le
  let qMS (xVs : XVs) : P.αM m → ℝ := posteriorDist (wMS xVs)
  have hqMS : ∀ xVs, IsProbDist (qMS xVs) := fun xVs ↦ isProbDist_posteriorDist (hwMS_nn xVs)
  let αM' : (splitMtoSAt D m s).M → Type (max u v)
    | .inl m' => P.αM m' × (XVs → P.αM m) | .inr p => ULift.{u} (α p.1.1)
  let instFinM' : ∀ m'' : (splitMtoSAt D m s).M, Fintype (αM' m'')
    | .inl m' => inferInstanceAs (Fintype (P.αM m' × (XVs → P.αM m)))
    | .inr p => inferInstanceAs (Fintype (ULift.{u} (α p.1.1)))
  let _ : ∀ m'' : D.M ⊕ Pair, Fintype (αM' m'') := instFinM'
  let _ : ∀ m'' : (splitMtoSAt D m s).M, Nonempty (αM' m'')
    | .inl m' => inferInstanceAs (Nonempty (P.αM m' × (XVs → P.αM m)))
    | .inr p => inferInstanceAs (Nonempty (ULift.{u} (α p.1.1)))
  let αS' : (splitMtoSAt D m s).S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let zeroS' : ∀ s' : (splitMtoSAt D m s).S, αS' s' := fun _ ↦ ULift.up 0
  let visF' : ∀ b : V, (∀ u : (splitMtoSAt D m s).graph.inNeighborSet (.vis b),
      causalSpaceFamily α αM' αS' u.1) → α b := fun b pa' ↦
    P.visFun b fun ⟨u, hu⟩ ↦ match u, hu with
      | .vis a, hu =>
        pa' ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu)⟩
      | .marg m', hu =>
        have hIn : (CausalVertex.marg (splitInlM m') : (splitMtoSAt D m s).Vertex) ∈
            (splitMtoSAt D m s).graph.inNeighborSet (.vis b) :=
          Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu)
        if hm' : m' = m then
          have hb : b ∈ D.visChildrenMarg m :=
            (CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mpr
              (hm' ▸ Digraph.mem_inNeighborSet_iff.mp hu)
          cast (congrArg P.αM hm'.symm) ((pa' ⟨.marg (splitInlM m'), hIn⟩).2 fun a ↦
            (pa' ⟨.marg (splitInrM (a, ⟨b, hb⟩)), Digraph.mem_inNeighborSet_iff.mpr rfl⟩).down)
        else (pa' ⟨.marg (splitInlM m'), hIn⟩).1
      | .sel s', hu => (hNoOutS s' (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  let margK' : ∀ m'' : (splitMtoSAt D m s).M,
      (∀ u : (splitMtoSAt D m s).graph.inNeighborSet (.marg m''),
        causalSpaceFamily α αM' αS' u.1) → αM' m'' → ℝ
    | .inl m', _, y =>
      (if m' = m then unifDist (P.αM m') y.1 else P.K (.marg m') (emptyPaM m') y.1) *
        if m' = m then ∏ xVs : XVs, qMS xVs (y.2 xVs) else unifDist (XVs → P.αM m) y.2
    | .inr p, _, z => unifDist (ULift.{u} (α p.1.1)) z
  have hMargK' : ∀ m'' pa', IsProbDist (margK' m'' pa')
    | .inl m', _ => by
      dsimp only [margK', αM']
      refine isProbDist_prod
        (p₁ := fun a ↦ if m' = m then unifDist (P.αM m') a else P.K (.marg m') (emptyPaM m') a)
        (p₂ := fun b ↦
          if m' = m then ∏ xVs : XVs, qMS xVs (b xVs) else unifDist (XVs → P.αM m) b) ?_ ?_ <;>
        · by_cases hm : m' = m <;> simp only [hm, ↓reduceIte]
          · first | exact isProbDist_unifDist (P.αM m') | exact isProbDist_pi (ι := XVs) hqMS
          · first | exact P.isCPT (.marg m') (emptyPaM m') |
              exact isProbDist_unifDist (XVs → P.αM m)
    | .inr p, _ => isProbDist_unifDist (ULift.{u} (α p.1.1))
  let selK' : ∀ s'' : (splitMtoSAt D m s).S,
      (∀ u : (splitMtoSAt D m s).graph.inNeighborSet (.sel s''),
        causalSpaceFamily α αM' αS' u.1) → αS' s'' → ℝ
    | .inl s', pa' =>
      if hs' : s' = s then bernoulliULift (Z fun a ↦ (pa' ⟨.vis a.1,
        Digraph.mem_inNeighborSet_iff.mpr (hs'.symm ▸ (CausalGraph.mem_visParentsSel_iff
          (G := D.toCausalGraph)).mp a.2)⟩).down)
      else bernoulliULift (P.K (.sel s') (fun ⟨u, hu⟩ ↦ match u, hu with
        | .vis a, hu =>
          pa' ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu)⟩
        | .marg m', hu => (pa' ⟨.marg (splitInlM m'), Digraph.mem_inNeighborSet_iff.mpr
            ⟨Digraph.mem_inNeighborSet_iff.mp hu, fun h ↦ hs' h.2⟩⟩).1
        | .sel s₀, hu =>
            (hNoOutS s₀ (.sel s') (Digraph.mem_inNeighborSet_iff.mp hu)).elim) (P.zeroS s'))
    | .inr p, pa' => bernoulliULift (indEq
        (pa' ⟨.vis p.1.1, Digraph.mem_inNeighborSet_iff.mpr rfl⟩).down
        (pa' ⟨.marg (splitInrM p), Digraph.mem_inNeighborSet_iff.mpr rfl⟩).down)
  have hSelK' : ∀ s'' pa', IsProbDist (selK' s'' pa')
    | .inl s', pa' => by
      dsimp only [selK', αS']; split_ifs with hs'
      · exact isProbDist_bernoulliULift
          (hZ0 fun a ↦ (pa' ⟨.vis a.1, Digraph.mem_inNeighborSet_iff.mpr
            (hs'.symm ▸ (CausalGraph.mem_visParentsSel_iff
              (G := D.toCausalGraph)).mp a.2)⟩).down)
          (hZ1 fun a ↦ (pa' ⟨.vis a.1, Digraph.mem_inNeighborSet_iff.mpr
            (hs'.symm ▸ (CausalGraph.mem_visParentsSel_iff
              (G := D.toCausalGraph)).mp a.2)⟩).down)
      · exact isProbDist_bernoulliULift
          ((P.isCPT (.sel s') _).nonneg _) ((P.isCPT (.sel s') _).le_one _)
    | .inr _, _ => by
      dsimp only [selK', αS']; exact isProbDist_bernoulliULift (indEq_nonneg _ _) (indEq_le_one _ _)
  let P' : CausalParam (splitMtoSAt D m s).toCausalGraph α :=
    CausalParam.ofKernels αM' αS' zeroS' visF' margK' selK' hMargK' hSelK'
  let c : ℝ := ∏ p : Pair, (Fintype.card (ULift.{u} (α p.1.1)) : ℝ)⁻¹
  have hcPos : 0 < c := Finset.prod_pos fun _ _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' (inv_pos.mpr hcPos) ?_⟩
  intro Q _ xSharp xFlat
  suffices hEq : smiJointWeight P' Q xSharp xFlat = c * smiJointWeight P Q xSharp xFlat by
    rw [hEq, inv_mul_cancel_left₀ hcPos.ne']
  rw [smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
  simp_rw [smiFullJoint_def, Finset.mul_sum]
  let xVsSharp : XVs := fun a ↦ xSharp a.1
  let xMFrom (xA : ∀ m' : D.M, P.αM m') (xm : P.αM m) : ∀ m' : D.M, P.αM m' :=
    fun m' ↦ if h : m' = m then cast (congrArg P.αM h.symm) xm else xA m'
  let restD (xM : ∀ m' : D.M, P.αM m') : ℝ := Q xSharp *
    ((∏ b : V, P.K (.vis b) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (ULift.up (xFlat b))) *
      (∏ s' ∈ Finset.univ.erase s,
        P.K (.sel s') (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (P.zeroS s')))
  let pA₀ (m' : D.M) (x : P.αM m') : ℝ :=
    if m' = m then unifDist (P.αM m') x else P.K (.marg m') (emptyPaM m') x
  let eSumM : (∀ m'' : (splitMtoSAt D m s).M, P'.αM m'') ≃
      (∀ m' : D.M, P.αM m' × (XVs → P.αM m)) × (∀ p : Pair, ULift.{u} (α p.1.1)) :=
    @Equiv.sumPiEquivProdPi D.M Pair αM'
  rw [← eSumM.symm.sum_comp, Fintype.sum_prod_type]
  have hInnerPair : ∀ yM : (∀ m' : D.M, P.αM m' × (XVs → P.αM m)),
      (∑ z : (∀ p : Pair, ULift.{u} (α p.1.1)), Q xSharp * ∏ w : (splitMtoSAt D m s).Vertex,
        P'.K w (fun u ↦ P'.mkAssign xSharp (eSumM.symm (yM, z)) P'.zeroS u.1)
          (P'.mkAssign xFlat (eSumM.symm (yM, z)) P'.zeroS w)) =
      c * ((∏ m' : D.M, (pA₀ m' (yM m').1 *
          if m' = m then ∏ xVs : XVs, qMS xVs ((yM m').2 xVs)
          else unifDist (XVs → P.αM m) (yM m').2)) *
        (Z xVsSharp * restD (xMFrom (fun m' ↦ (yM m').1) ((yM m).2 xVsSharp)))) := by
    intro yM
    have hterm : ∀ z : (∀ p : Pair, ULift.{u} (α p.1.1)),
        Q xSharp * (∏ w : (splitMtoSAt D m s).Vertex,
          P'.K w (fun u ↦ P'.mkAssign xSharp (eSumM.symm (yM, z)) P'.zeroS u.1)
            (P'.mkAssign xFlat (eSumM.symm (yM, z)) P'.zeroS w)) =
        (∏ p : Pair, unifDist (ULift.{u} (α p.1.1)) (z p)) *
          (∏ p : Pair, indEq (xSharp p.1.1) (z p).down) *
          (Q xSharp * ((∏ m' : D.M, margK' (splitInlM m')
              (fun u ↦ P'.mkAssign xSharp (eSumM.symm (yM, z)) P'.zeroS u.1) (yM m')) *
            ((∏ b : V, indEq (xFlat b) (visF' b
                (fun u ↦ P'.mkAssign xSharp (eSumM.symm (yM, z)) P'.zeroS u.1))) *
              (∏ s' : D.S, selK' (splitInlS s')
                (fun u ↦ P'.mkAssign xSharp (eSumM.symm (yM, z)) P'.zeroS u.1)
                (ULift.up 0))))) := fun z ↦ by
      rw [prod_causalVertex, prod_splitMtoSAt_M, prod_splitMtoSAt_S]
      let xM' := eSumM.symm (yM, z)
      have hMinl : (∏ m' : D.M, P'.K (.marg (.inl m')) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
            (P'.mkAssign xFlat xM' P'.zeroS (.marg (.inl m')))) = ∏ m' : D.M, margK' (splitInlM m')
              (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1) (yM m') := Finset.prod_congr rfl fun
        m' _ ↦ by
        rw [K_splitM P' xSharp xFlat xM' (splitInlM m')
          (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)]
        dsimp only [P']; rw [CausalParam.ofKernelsK_marg]; rfl
      have hMinr : (∏ p : Pair, P'.K (.marg (.inr p)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
            (P'.mkAssign xFlat xM' P'.zeroS (.marg (.inr p)))) =
          ∏ p : Pair, unifDist (ULift.{u} (α p.1.1)) (z p) := Finset.prod_congr rfl fun p _ ↦ by
        rw [K_splitM P' xSharp xFlat xM' (splitInrM p)
          (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)]
        dsimp only [P']; rw [CausalParam.ofKernelsK_marg]; rfl
      have hSinl : (∏ s' : D.S, P'.K (.sel (.inl s')) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
            (P'.mkAssign xFlat xM' P'.zeroS (.sel (.inl s')))) = ∏ s' : D.S, selK' (splitInlS s')
              (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1) (ULift.up 0) := Finset.prod_congr rfl
        fun s' _ ↦ by
        rw [K_splitS P' xSharp xFlat xM' (splitInlS s')]; dsimp only [P', zeroS']
        rw [CausalParam.ofKernelsK_sel]
      have hSinr : (∏ p : Pair, P'.K (.sel (.inr p)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
            (P'.mkAssign xFlat xM' P'.zeroS (.sel (.inr p)))) =
          ∏ p : Pair, indEq (xSharp p.1.1) (z p).down := Finset.prod_congr rfl fun p _ ↦ by
        rw [K_splitS P' xSharp xFlat xM' (splitInrS p)]; dsimp only [P', zeroS']
        rw [CausalParam.ofKernelsK_sel]
        dsimp only [selK']; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_marg,
          bernoulliULift_zero]; rfl
      rw [hMinl, hMinr, hSinl, hSinr]
      dsimp only [P']; simp_rw [CausalParam.ofKernelsK_vis, CausalParam.mkAssign_vis]; ring
    simp_rw [hterm]; rw [sum_pi_unif_indEq (fun p : Pair ↦ xSharp p.1.1)]; congr 1
    let z₀ : ∀ p : Pair, ULift.{u} (α p.1.1) := fun p ↦ ULift.up (xSharp p.1.1)
    have hinl₀ : ∀ m' : D.M,
        P'.mkAssign xSharp (eSumM.symm (yM, z₀)) P'.zeroS (.marg (splitInlM m')) = yM m' :=
      fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
    have hinr₀ : ∀ p : Pair,
        P'.mkAssign xSharp (eSumM.symm (yM, z₀)) P'.zeroS (.marg (splitInrM p)) = z₀ p :=
      fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
    have hVis : (∏ b : V, indEq (xFlat b) (visF' b
          (fun u ↦ P'.mkAssign xSharp (eSumM.symm (yM, z₀)) P'.zeroS u.1))) =
        ∏ b : V, P.K (.vis b) (fun u ↦ P.mkAssign xSharp
          (xMFrom (fun m' ↦ (yM m').1) ((yM m).2 xVsSharp)) P.zeroS u.1)
          (ULift.up (xFlat b)) := Finset.prod_congr rfl fun b _ ↦ by
      rw [P.K_vis_apply]; dsimp only [visF']; congr 2; funext ⟨u, hu⟩; rcases u with _ | m' | s'
      · dsimp only; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      · dsimp only [xMFrom]; rw [P.mkAssign_marg]; split_ifs with hm'
        · cases hm'; rw [hinl₀ m]; exact congrArg ((yM m).2 ·)
            (funext fun a ↦ congrArg ULift.down (hinr₀ (a, ⟨b, _⟩)))
        · rw [hinl₀ m']
      · exact (hNoOutS s' (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
    have hSel : (∏ s' : D.S, selK' (splitInlS s')
          (fun u ↦ P'.mkAssign xSharp (eSumM.symm (yM, z₀)) P'.zeroS u.1) (ULift.up 0)) =
        Z xVsSharp * ∏ s' ∈ Finset.univ.erase s, P.K (.sel s') (fun u ↦ P.mkAssign xSharp
            (xMFrom (fun m' ↦ (yM m').1) ((yM m).2 xVsSharp)) P.zeroS u.1) (P.zeroS s') := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun s' hs' ↦ ?_)
      · dsimp only [selK', splitInlS]; split_ifs with hs <;> [skip; exact (hs rfl).elim]
        rw [bernoulliULift_zero, show (fun a : D.visParentsSel s ↦
            (P'.mkAssign xSharp (eSumM.symm (yM, z₀)) P'.zeroS (.vis a.1)).down) = xVsSharp from
          funext fun a ↦ by rw [CausalParam.mkAssign_vis]]
      · have hne_s : s' ≠ s := (Finset.mem_erase.mp hs').1
        dsimp only [selK', splitInlS]; split_ifs with hs <;> [exact (hne_s hs).elim; skip]
        rw [bernoulliULift_zero]; congr 2; funext ⟨u, hu⟩; rcases u with _ | m' | s₀
        · dsimp only; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
        · have hm' : m' ≠ m := fun h ↦
            hne_s (hInjS s' s (h ▸ Digraph.mem_inNeighborSet_iff.mp hu) hm_s)
          dsimp only [xMFrom]; rw [hinl₀ m', P.mkAssign_marg]
          split_ifs with h <;> [exact (hm' h).elim; rfl]
        · exact (hNoOutS s₀ (.sel s') (Digraph.mem_inNeighborSet_iff.mp hu)).elim
    rw [hVis, hSel]; dsimp only [margK', splitInlM, pA₀, restD]; ring
  simp_rw [hInnerPair, ← Finset.mul_sum]; congr 1
  rw [sum_pi_prod_aux (A := P.αM) (B₀ := XVs → P.αM m) m pA₀
    (fun f ↦ ∏ xVs : XVs, qMS xVs (f xVs))
    (fun xA f ↦ Z xVsSharp * restD (xMFrom xA (f xVsSharp)))]
  have hCollapseF : ∀ xA : (∀ m' : D.M, P.αM m'),
      (∑ f : XVs → P.αM m, (∏ m', pA₀ m' (xA m')) * (∏ xVs, qMS xVs (f xVs)) *
        (Z xVsSharp * restD (xMFrom xA (f xVsSharp)))) = (∏ m', pA₀ m' (xA m')) *
        ∑ xm : P.αM m, wMS xVsSharp xm * restD (xMFrom xA xm) := fun xA ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    rw [split_pi_point_sum qMS xVsSharp (fun y _ ↦ hqMS y)
      (fun xm ↦ Z xVsSharp * restD (xMFrom xA xm))]
    simp_rw [show ∀ xm, qMS xVsSharp xm * (Z xVsSharp * restD (xMFrom xA xm)) =
      (qMS xVsSharp xm * Z xVsSharp) * restD (xMFrom xA xm) from fun _ ↦ by ring]
    exact sum_posteriorDist_mul (hwMS_nn xVsSharp) _
  simp_rw [hCollapseF]; let eM := splitPiEquiv P.αM m
  rw [← eM.sum_comp, Fintype.sum_prod_type]
  have hxMFrom : ∀ x0 xm g, xMFrom (eM (x0, g)) xm = eM (xm, g) := fun x0 xm g ↦ by
    funext m'; dsimp only [xMFrom]; split_ifs with h
    · cases h; exact (splitPiEquiv_self P.αM m xm g).symm
    · rw [splitPiEquiv_ne P.αM m x0 g h, splitPiEquiv_ne P.αM m xm g h]
  have hProdA : ∀ x0 g, (∏ m' : D.M, pA₀ m' (eM (x0, g) m')) = unifDist (P.αM m) x0 *
      ∏ j : {j : D.M // j ≠ m}, P.K (.marg j.1) (emptyPaM j.1) (g j) := fun x0 g ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), prod_erase_eq_subtype]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_) <;> dsimp only [pA₀]
    · split_ifs with h <;> [exact congrArg _ (splitPiEquiv_self P.αM m x0 g); exact (h rfl).elim]
    · split_ifs with h <;> [exact (j.2 h).elim; exact congrArg _ (splitPiEquiv_ne P.αM m x0 g j.2)]
  simp_rw [hxMFrom, hProdA, mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, (isProbDist_unifDist (P.αM m)).sum_eq_one, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type',
    Fintype.sum_equiv eM _ (fun xM ↦ Q xSharp * ∏ w : D.Vertex,
      P.K w (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (P.mkAssign xFlat xM P.zeroS w))]
  intro ⟨xm, g⟩; rw [prod_causalVertex]
  have hMprod : (∏ m' : D.M, P.K (.marg m') (fun u ↦ P.mkAssign xSharp (eM (xm, g)) P.zeroS u.1)
        (P.mkAssign xFlat (eM (xm, g)) P.zeroS (.marg m'))) = P.K (.marg m) (emptyPaM m) xm *
      ∏ j : {j : D.M // j ≠ m}, P.K (.marg j.1) (emptyPaM j.1) (g j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), prod_erase_eq_subtype]
    have hpa : ∀ m' : D.M, (fun u : D.graph.inNeighborSet (.marg m') ↦
        P.mkAssign xSharp (eM (xm, g)) P.zeroS u.1) = emptyPaM m' := fun m' ↦
      funext fun u ↦ (hNoInM u.1 m' (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
    simp_rw [hpa, CausalParam.mkAssign_marg]
    exact congrArg₂ (· * ·) (congrArg _ (splitPiEquiv_self P.αM m xm g))
      (Finset.prod_congr rfl fun j _ ↦ congrArg _ (splitPiEquiv_ne P.αM m xm g j.2))
  have hSprod : (∏ s' : D.S, P.K (.sel s') (fun u ↦ P.mkAssign xSharp (eM (xm, g)) P.zeroS u.1)
        (P.mkAssign xFlat (eM (xm, g)) P.zeroS (.sel s'))) = P.K (.sel s) (paS xVsSharp xm)
      (P.zeroS s) * ∏ s' ∈ Finset.univ.erase s, P.K (.sel s')
          (fun u ↦ P.mkAssign xSharp (eM (xm, g)) P.zeroS u.1) (P.zeroS s') := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    simp_rw [CausalParam.mkAssign_sel]; refine congrArg (· * _) (congrArg₂ (P.K (.sel s)) ?_ rfl)
    funext ⟨u, hu⟩; rcases u with _ | m' | s'
    · dsimp only [paS, xVsSharp]; rw [CausalParam.mkAssign_vis]
    · cases hInjM m' m (Digraph.mem_inNeighborSet_iff.mp hu) hm_s
      dsimp only [paS]; rw [CausalParam.mkAssign_marg]; exact splitPiEquiv_self P.αM m xm g
    · exact (hNoOutS s' (.sel s) (Digraph.mem_inNeighborSet_iff.mp hu)).elim
  rw [hMprod, hSprod]; simp_rw [CausalParam.mkAssign_vis]; dsimp only [wMS, restD]; ring

private lemma dominates_splitMtoSAt_bwd {V : Type u} [Fintype V] {D : CausalDAG V}
    {m : D.M} {s : D.S} (hm_s : D.graph.Adj (.marg m) (.sel s))
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoDominates (splitMtoSAt D m s) D α := by
  classical
  let Pair := D.visParentsSel s × D.visChildrenMarg m
  refine obsAndDoDominates_of_forall_param fun P' _ ↦ ?_
  let _ : ∀ m'' : D.M ⊕ Pair, Fintype (P'.αM m'') := P'.instFintypeαM
  let _ : ∀ m'' : D.M ⊕ Pair, Nonempty (P'.αM m'') := P'.instNonemptyαM
  let _ : ∀ s'' : D.S ⊕ Pair, Fintype (P'.αS s'') := P'.instFintypeαS
  let emptyPaM : ∀ m'' : (splitMtoSAt D m s).M,
      ∀ u : (splitMtoSAt D m s).graph.inNeighborSet (.marg m''), P'.vertexSpace u.1 :=
    fun m'' u ↦ (not_adj_marg_splitMtoSAt u.1 m'' (Digraph.mem_inNeighborSet_iff.mp u.2)).elim
  let αM : D.M → Type (max u v) := fun m' ↦ P'.αM (splitInlM m') × (∀ p : Pair, P'.αM (splitInrM p))
  let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let zeroS : ∀ s' : D.S, αS s' := fun _ ↦ ULift.up 0
  let visF : ∀ b : V, (∀ u : D.graph.inNeighborSet (.vis b), causalSpaceFamily α αM αS u.1) →
      α b := fun b pa ↦ P'.visFun b fun ⟨u', hu'⟩ ↦ match u', hu' with
    | .vis a, hu' =>
      pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu')⟩
    | .marg (.inl m'), hu' => (pa ⟨.marg m',
        Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu')⟩).1
    | .marg (.inr p), hu' => (pa ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr
        ((Digraph.mem_inNeighborSet_iff.mp hu' : b = p.2.1) ▸
          (CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mp p.2.2)⟩).2 p
    | .sel s'', hu' =>
        (not_adj_sel_splitMtoSAt s'' (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu')).elim
  let margK : ∀ m' : D.M, (∀ u : D.graph.inNeighborSet (.marg m'),
      causalSpaceFamily α αM αS u.1) → αM m' → ℝ := fun m' _ y ↦ P'.K (.marg (splitInlM m'))
    (emptyPaM (splitInlM m')) y.1 * if m' = m then
      ∏ p : Pair, P'.K (.marg (splitInrM p)) (emptyPaM (splitInrM p)) (y.2 p)
    else unifDist (∀ p : Pair, P'.αM (splitInrM p)) y.2
  have hMargK : ∀ m' pa, IsProbDist (margK m' pa) := fun m' _ ↦ by
    dsimp only [margK, αM]
    refine isProbDist_prod (p₁ := P'.K (.marg (splitInlM m')) (emptyPaM (splitInlM m')))
      (p₂ := fun b ↦
        if m' = m then ∏ p : Pair, P'.K (.marg (splitInrM p)) (emptyPaM (splitInrM p)) (b p)
        else unifDist (∀ p : Pair, P'.αM (splitInrM p)) b)
      (P'.isCPT (.marg (splitInlM m')) (emptyPaM (splitInlM m'))) ?_
    by_cases hm : m' = m <;> simp only [hm, ↓reduceIte]
    · exact isProbDist_pi fun p ↦ P'.isCPT (.marg (splitInrM p)) (emptyPaM (splitInrM p))
    · exact isProbDist_unifDist (∀ p : Pair, P'.αM (splitInrM p))
  let paInlMap (s' : D.S)
      (pa : ∀ u : D.graph.inNeighborSet (.sel s'), causalSpaceFamily α αM αS u.1) :
      ∀ u' : (splitMtoSAt D m s).graph.inNeighborSet (.sel (splitInlS s')),
        P'.vertexSpace u'.1 := fun ⟨u', hu'⟩ ↦ match u', hu' with
    | .vis a, hu' =>
      pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu')⟩
    | .marg (.inl m'), hu' =>
      (pa ⟨.marg m', Digraph.mem_inNeighborSet_iff.mpr (Digraph.mem_inNeighborSet_iff.mp hu').1⟩).1
    | .marg (.inr _), hu' => False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
    | .sel s'', hu' => (not_adj_sel_splitMtoSAt s'' (.sel (splitInlS s'))
        (Digraph.mem_inNeighborSet_iff.mp hu')).elim
  let selK : ∀ s' : D.S, (∀ u : D.graph.inNeighborSet (.sel s'), causalSpaceFamily α αM αS u.1) →
      αS s' → ℝ := fun s' pa ↦ if hs' : s' = s then bernoulliULift (P'.K (.sel (splitInlS s'))
        (paInlMap s' pa) (P'.zeroS (splitInlS s')) * ∏ p : Pair, P'.K (.sel (splitInrS p))
          (fun ⟨u', hu'⟩ ↦ match u', hu' with
            | .vis a, hu' => pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr (hs'.symm ▸
                (Digraph.mem_inNeighborSet_iff.mp hu' : a = p.1.1) ▸
                (CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).mp p.1.2)⟩
            | .marg (.inl _), hu' => False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
            | .marg (.inr p'), hu' => cast (congrArg (P'.αM ∘ splitInrM)
                (Digraph.mem_inNeighborSet_iff.mp hu' : p' = p).symm)
                ((pa ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr (hs'.symm ▸ hm_s)⟩).2 p)
            | .sel s'', hu' => (not_adj_sel_splitMtoSAt s'' (.sel (splitInrS p))
                (Digraph.mem_inNeighborSet_iff.mp hu')).elim) (P'.zeroS (splitInrS p)))
    else bernoulliULift (P'.K (.sel (splitInlS s')) (paInlMap s' pa) (P'.zeroS (splitInlS s')))
  have hSelK : ∀ s' pa, IsProbDist (selK s' pa) := fun s' _ ↦ by
    dsimp only [selK, αS]; split_ifs
    · exact isProbDist_bernoulli_mul ((P'.isCPT _ _).nonneg _) ((P'.isCPT _ _).le_one _)
        (Finset.prod_nonneg fun p _ ↦ (P'.isCPT _ _).nonneg _)
        (prod_le_one_of_nonneg Finset.univ (fun p _ ↦ (P'.isCPT _ _).nonneg _)
          (fun p _ ↦ (P'.isCPT _ _).le_one _))
    · exact isProbDist_bernoulliULift ((P'.isCPT _ _).nonneg _) ((P'.isCPT _ _).le_one _)
  let P : CausalParam D.toCausalGraph α :=
    CausalParam.ofKernels αM αS zeroS visF margK selK hMargK hSelK
  refine ⟨P, smiPairs_eq_of_smiJointWeight_smul P' P zero_lt_one ?_⟩
  intro Q _ xSharp xFlat
  rw [one_mul, smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
  simp_rw [smiFullJoint_def]; symm
  let eSum' : (∀ m'' : (splitMtoSAt D m s).M, P'.αM m'') ≃
      (∀ m' : D.M, P'.αM (splitInlM m')) × (∀ p : Pair, P'.αM (splitInrM p)) :=
    @Equiv.sumPiEquivProdPi D.M Pair P'.αM
  let restD' (xM' : ∀ m'' : (splitMtoSAt D m s).M, P'.αM m'') : ℝ := Q xSharp *
    ((∏ b : V, P'.K (.vis b) (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1) (ULift.up (xFlat b))) *
      ((∏ s' : D.S, P'.K (.sel (splitInlS s')) (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1)
          (P'.zeroS (splitInlS s'))) * (∏ p : Pair, P'.K (.sel (splitInrS p))
          (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1) (P'.zeroS (splitInrS p)))))
  have hRhsTerm : ∀ y : (∀ m' : D.M, αM m'), Q xSharp * (∏ w : D.Vertex,
        P.K w (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (P.mkAssign xFlat y P.zeroS w)) =
      (∏ m' : D.M, (P'.K (.marg (splitInlM m')) (emptyPaM (splitInlM m')) (y m').1 *
          if m' = m then
            ∏ p : Pair, P'.K (.marg (splitInrM p)) (emptyPaM (splitInrM p)) ((y m').2 p)
          else unifDist (∀ p : Pair, P'.αM (splitInrM p)) (y m').2)) *
        restD' (eSum'.symm (fun m' ↦ (y m').1, (y m).2)) := fun y ↦ by
    let xM'y : ∀ m'' : (splitMtoSAt D m s).M, P'.αM m'' :=
      eSum'.symm (fun m' ↦ (y m').1, (y m).2)
    have hinl : ∀ m' : D.M, P'.mkAssign xSharp xM'y P'.zeroS (.marg (splitInlM m')) = (y m').1 :=
      fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
    have hinr : ∀ p : Pair, P'.mkAssign xSharp xM'y P'.zeroS (.marg (splitInrM p)) = (y m).2 p :=
      fun _ ↦ by rw [CausalParam.mkAssign_marg]; rfl
    have hPaInl : ∀ s' : D.S, paInlMap s' (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) =
        fun u' : (splitMtoSAt D m s).graph.inNeighborSet (.sel (splitInlS s')) ↦
          P'.mkAssign xSharp xM'y P'.zeroS u'.1 := fun s' ↦ by
      funext ⟨u', hu'⟩; rcases u' with _ | (m' | _) | s''
      · dsimp only [paInlMap]; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      · dsimp only [paInlMap]; rw [CausalParam.mkAssign_marg]; exact (hinl m').symm
      · exact False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
      · exact (not_adj_sel_splitMtoSAt s'' _ (Digraph.mem_inNeighborSet_iff.mp hu')).elim
    rw [prod_causalVertex]; dsimp only [P, zeroS]
    simp only [CausalParam.ofKernelsK_vis, CausalParam.ofKernelsK_marg,
      CausalParam.ofKernelsK_sel, CausalParam.mkAssign_vis, CausalParam.mkAssign_marg,
      CausalParam.mkAssign_sel]
    have hVis : (∏ b : V, indEq (xFlat b) (visF b (fun u ↦ P.mkAssign xSharp y P.zeroS u.1))) =
        ∏ b : V, P'.K (.vis b) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
          (ULift.up (xFlat b)) := Finset.prod_congr rfl fun b _ ↦ by
      rw [P'.K_vis_apply]; dsimp only [visF]; congr 2; funext ⟨u', hu'⟩
      rcases u' with _ | (m' | p) | s''
      · dsimp only; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
      · dsimp only; rw [CausalParam.mkAssign_marg]; exact (hinl m').symm
      · dsimp only; rw [CausalParam.mkAssign_marg]; exact (hinr p).symm
      · exact (not_adj_sel_splitMtoSAt s'' (.vis b) (Digraph.mem_inNeighborSet_iff.mp hu')).elim
    have hSel : (∏ s' : D.S, selK s' (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (ULift.up 0)) =
        (∏ s' : D.S, P'.K (.sel (splitInlS s')) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
            (P'.zeroS (splitInlS s'))) *
          (∏ p : Pair, P'.K (.sel (splitInrS p)) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
            (P'.zeroS (splitInrS p))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ (fun s' : D.S ↦ P'.K (.sel (splitInlS s'))
            (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
            (P'.zeroS (splitInlS s'))) (Finset.mem_univ s)]
      have hAtS : selK s (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (ULift.up 0) =
          P'.K (.sel (splitInlS s)) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
            (P'.zeroS (splitInlS s)) *
          ∏ p : Pair, P'.K (.sel (splitInrS p)) (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1)
            (P'.zeroS (splitInrS p)) := by
        dsimp only [selK]; split_ifs with hs <;> [skip; exact (hs rfl).elim]
        rw [bernoulliULift_zero, hPaInl s]; congr 1
        refine Finset.prod_congr rfl fun p _ ↦ congrArg (P'.K (.sel (splitInrS p)) · _) ?_
        funext ⟨u', hu'⟩; rcases u' with _ | (_ | p') | s''
        · dsimp only; rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
        · exact False.elim (Digraph.mem_inNeighborSet_iff.mp hu')
        · cases (Digraph.mem_inNeighborSet_iff.mp hu' : p' = p)
          dsimp only; rw [CausalParam.mkAssign_marg]; exact (hinr p).symm
        · exact (not_adj_sel_splitMtoSAt s'' _ (Digraph.mem_inNeighborSet_iff.mp hu')).elim
      have hOtherS : (∏ s' ∈ Finset.univ.erase s,
            selK s' (fun u ↦ P.mkAssign xSharp y P.zeroS u.1) (ULift.up 0)) =
          ∏ s' ∈ Finset.univ.erase s, P'.K (.sel (splitInlS s'))
            (fun u' ↦ P'.mkAssign xSharp xM'y P'.zeroS u'.1) (P'.zeroS (splitInlS s')) :=
        Finset.prod_congr rfl fun s' hs' ↦ by
          have hne_s : s' ≠ s := (Finset.mem_erase.mp hs').1
          dsimp only [selK]; split_ifs with hs <;> [exact (hne_s hs).elim; skip]
          rw [bernoulliULift_zero, hPaInl s']
      rw [hAtS, hOtherS]; ring
    rw [hVis, hSel]; dsimp only [margK, restD', xM'y]; ring
  simp_rw [hRhsTerm]
  rw [sum_pi_prod_aux (A := fun m' ↦ P'.αM (splitInlM m')) (B₀ := ∀ p : Pair, P'.αM (splitInrM p)) m
    (fun m' x ↦ P'.K (.marg (splitInlM m')) (emptyPaM (splitInlM m')) x)
    (fun g ↦ ∏ p : Pair, P'.K (.marg (splitInrM p)) (emptyPaM (splitInrM p)) (g p))
    (fun xA g ↦ restD' (eSum'.symm (xA, g)))]
  symm; rw [← eSum'.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xA _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  let xM' := eSum'.symm (xA, g)
  dsimp only [restD']; rw [prod_causalVertex, prod_splitMtoSAt_M, prod_splitMtoSAt_S]
  have hVisEq : (∏ a : V, P'.K (.vis a) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.vis a))) = ∏ b : V, P'.K (.vis b)
          (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1) (ULift.up (xFlat b)) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [CausalParam.mkAssign_vis]
  have hSinlEq : (∏ s' : D.S, P'.K (.sel (.inl s')) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.sel (.inl s')))) = ∏ s' : D.S, P'.K (.sel (splitInlS s'))
          (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1) (P'.zeroS (splitInlS s')) :=
    Finset.prod_congr rfl fun s' _ ↦ K_splitS P' xSharp xFlat xM' (splitInlS s')
  have hSinrEq : (∏ p : Pair, P'.K (.sel (.inr p)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.sel (.inr p)))) = ∏ p : Pair, P'.K (.sel (splitInrS p))
          (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1) (P'.zeroS (splitInrS p)) :=
    Finset.prod_congr rfl fun p _ ↦ K_splitS P' xSharp xFlat xM' (splitInrS p)
  have hMinl : (∏ m' : D.M, P'.K (.marg (.inl m')) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.marg (.inl m')))) =
      ∏ m' : D.M, P'.K (.marg (splitInlM m')) (emptyPaM (splitInlM m')) (xA m') :=
    Finset.prod_congr rfl fun m' _ ↦ K_splitM P' xSharp xFlat xM' (splitInlM m') _
  have hMinr : (∏ p : Pair, P'.K (.marg (.inr p)) (fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.marg (.inr p)))) =
      ∏ p : Pair, P'.K (.marg (splitInrM p)) (emptyPaM (splitInrM p)) (g p) :=
    Finset.prod_congr rfl fun p _ ↦ K_splitM P' xSharp xFlat xM' (splitInrM p) _
  rw [hVisEq, hSinlEq, hSinrEq, hMinl, hMinr]; ring

/-- Core Observe&Do equivalence for splitting a single `m → s` edge (`prop:splitarrows`). -/
theorem obsAndDoEquiv_splitMtoSAt_core {V : Type u} [Fintype V] {D : CausalDAG V}
    (hET : D.toCausalGraph.IsExogTerm) {m : D.M} {s : D.S}
    (hInjM : ∀ m₁ m₂ : D.M,
      D.graph.Adj (.marg m₁) (.sel s) → D.graph.Adj (.marg m₂) (.sel s) → m₁ = m₂)
    (hInjS : ∀ s₁ s₂ : D.S,
      D.graph.Adj (.marg m) (.sel s₁) → D.graph.Adj (.marg m) (.sel s₂) → s₁ = s₂)
    (hm_s : D.graph.Adj (.marg m) (.sel s)) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (splitMtoSAt D m s) α :=
  obsAndDoEquiv_iff.mpr (Set.Subset.antisymm
    (obsAndDoDominates_iff.mp (dominates_splitMtoSAt_fwd hET hInjM hInjS hm_s α))
    (obsAndDoDominates_iff.mp (dominates_splitMtoSAt_bwd hm_s α)))

/-- Splitting a single `m → s` edge in a Stage-2 (`IsMerged`) DAG preserves Observe&Do
equivalence (`prop:splitarrows`). -/
theorem obsAndDoEquiv_splitMtoSAt {V : Type u} [Fintype V] {D : CausalDAG V}
    (hM : D.toCausalGraph.IsMerged) {m : D.M} {s : D.S}
    (hm_s : D.graph.Adj (.marg m) (.sel s)) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (splitMtoSAt D m s) α :=
  obsAndDoEquiv_splitMtoSAt_core hM.1 (fun m₁ m₂ h₁ h₂ ↦ hM.2.1 m₁ m₂ ⟨s, h₁, h₂⟩)
    (fun s₁ s₂ h₁ h₂ ↦ hM.2.2 s₁ s₂ ⟨m, h₁, h₂⟩) hm_s α

/-! ### Global `splitMtoS` Observe&Do equivalence and `IsSplit` postcondition -/

private noncomputable def splitMtoSFinset {V : Type u} [Fintype V] (D : CausalDAG V)
    (F : Finset D.toCausalGraph.NonSpecialMS) : CausalDAG V :=
  let _ := Classical.propDecidable
  let TF := Σ p : {p : D.toCausalGraph.NonSpecialMS // p ∈ F},
    D.visParentsSel p.1.1.2 × D.visChildrenMarg p.1.1.1
  let g : Digraph (CausalVertex V (D.M ⊕ TF) (D.S ⊕ TF)) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b)
        | .vis a, .sel (.inl s') => D.graph.Adj (.vis a) (.sel s')
        | .marg (.inl m'), .vis b => D.graph.Adj (.marg m') (.vis b)
        | .marg (.inl m'), .sel (.inl s') => D.graph.Adj (.marg m') (.sel s') ∧
            ¬ ∃ hp : D.graph.Adj (.marg m') (.sel s') ∧ ¬ D.toCausalGraph.IsSpecialPair m' s',
              (⟨(m', s'), hp⟩ : D.toCausalGraph.NonSpecialMS) ∈ F
        | .vis a, .sel (.inr t) => a = t.2.1.1
        | .marg (.inr t), .sel (.inr t') => t = t'
        | .marg (.inr t), .vis b => b = t.2.2.1
        | _, _ => False }
  { M := D.M ⊕ TF, S := D.S ⊕ TF, graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id)
      (fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id)
      D.visDigraph_isAcyclic (fun _ _ h ↦ h) }

private noncomputable def nonVisIso_splitMtoSFinset_empty {V : Type u} [Fintype V]
    {D : CausalDAG V} (hET : D.toCausalGraph.IsExogTerm) :
    (splitMtoSFinset D ∅).toCausalGraph.NonVisIso D.toCausalGraph := by
  have ⟨hNoInM, hNoOutS⟩ := (CausalGraph.isExogTerm_def D.toCausalGraph).mp hET
  let TF := Σ p : {p : D.toCausalGraph.NonSpecialMS // p ∈ (∅ : Finset _)},
    D.visParentsSel p.1.1.2 × D.visChildrenMarg p.1.1.1
  have _ : IsEmpty TF := ⟨fun t ↦ Finset.notMem_empty _ t.1.2⟩
  refine { equivM := Equiv.sumEmpty D.M TF, equivS := Equiv.sumEmpty D.S TF, adj_iff := ?_ }
  rintro (a | (m | t) | (s | t)) w
  · rcases w with b | (m' | t') | (s' | t') <;> first | exact isEmptyElim t' |
      exact ⟨fun h ↦ (hNoInM _ m' h).elim, False.elim⟩ | rfl
  · rcases w with b | (m' | t') | (s' | t') <;> first | exact isEmptyElim t' |
      exact ⟨fun h ↦ (hNoInM _ m' h).elim, False.elim⟩ |
      exact ⟨fun h ↦ ⟨h, fun ⟨_, hp⟩ ↦ Finset.notMem_empty _ hp⟩, fun h ↦ h.1⟩ | rfl
  · exact isEmptyElim t
  · exact ⟨fun h ↦ (hNoOutS s _ h).elim, False.elim⟩
  · exact isEmptyElim t

private noncomputable def nonVisIso_splitMtoSFinset_univ {V : Type u} [Fintype V]
    (D : CausalDAG V) [Fintype D.toCausalGraph.NonSpecialMS] :
    (splitMtoSFinset D Finset.univ).toCausalGraph.NonVisIso (splitMtoS D).toCausalGraph := by
  let eT : (Σ p : {p : D.toCausalGraph.NonSpecialMS // p ∈ Finset.univ},
      D.visParentsSel p.1.1.2 × D.visChildrenMarg p.1.1.1) ≃ D.toCausalGraph.SplitTriple :=
    { toFun := fun ⟨⟨p, _⟩, ab⟩ ↦ ⟨p, ab⟩, invFun := fun ⟨p, ab⟩ ↦ ⟨⟨p, Finset.mem_univ p⟩, ab⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine { equivM := Equiv.sumCongr (Equiv.refl D.M) eT
           equivS := Equiv.sumCongr (Equiv.refl D.S) eT, adj_iff := ?_ }
  rintro (a | (m | t) | s) w
  · rcases w with b | _ | (s | t) <;> rfl
  · rcases w with b | _ | (s | t')
    · rfl
    · exact Iff.rfl
    · change D.toCausalGraph.IsSpecialPair m s ↔ D.graph.Adj (.marg m) (.sel s) ∧
          ¬ ∃ hp : D.graph.Adj (.marg m) (.sel s) ∧ ¬ D.toCausalGraph.IsSpecialPair m s,
            (⟨(m, s), hp⟩ : D.toCausalGraph.NonSpecialMS) ∈ Finset.univ
      exact ⟨fun h ↦ ⟨h.1, fun ⟨hp, _⟩ ↦ hp.2 h⟩, fun ⟨ha, hn⟩ ↦ by
        by_contra hns; exact hn ⟨⟨ha, hns⟩, Finset.mem_univ _⟩⟩
    · exact Iff.rfl
  · rcases w with _ | _ | (_ | t') <;> first | rfl | exact eT.apply_eq_iff_eq
  · exact Iff.rfl

private noncomputable def nonVisIso_splitMtoSFinset_insert {V : Type u} [Fintype V]
    (D : CausalDAG V) [DecidableEq D.toCausalGraph.NonSpecialMS]
    {F : Finset D.toCausalGraph.NonSpecialMS} {p₀ : D.toCausalGraph.NonSpecialMS} (hp₀ : p₀ ∉ F) :
    (splitMtoSAt (splitMtoSFinset D F) (.inl p₀.1.1) (.inl p₀.1.2)).toCausalGraph.NonVisIso
      (splitMtoSFinset D (insert p₀ F)).toCausalGraph := by
  let TF := Σ p : {p : D.toCausalGraph.NonSpecialMS // p ∈ F},
    D.visParentsSel p.1.1.2 × D.visChildrenMarg p.1.1.1
  let TIns := Σ p : {p : D.toCausalGraph.NonSpecialMS // p ∈ insert p₀ F},
    D.visParentsSel p.1.1.2 × D.visChildrenMarg p.1.1.1
  let Pair₀ := (splitMtoSFinset D F).visParentsSel (.inl p₀.1.2) ×
    (splitMtoSFinset D F).visChildrenMarg (.inl p₀.1.1)
  have hVP : ∀ a, a ∈ (splitMtoSFinset D F).visParentsSel (.inl p₀.1.2) ↔
      a ∈ D.visParentsSel p₀.1.2 := fun a ↦
    (CausalGraph.mem_visParentsSel_iff (G := (splitMtoSFinset D F).toCausalGraph)).trans
      (CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).symm
  have hCM : ∀ b, b ∈ (splitMtoSFinset D F).visChildrenMarg (.inl p₀.1.1) ↔
      b ∈ D.visChildrenMarg p₀.1.1 := fun b ↦
    (CausalGraph.mem_visChildrenMarg_iff (G := (splitMtoSFinset D F).toCausalGraph)).trans
      (CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).symm
  let eTF : TF ⊕ Pair₀ ≃ TIns :=
    { toFun
        | .inl ⟨⟨p, hp⟩, ab⟩ => ⟨⟨p, Finset.mem_insert_of_mem hp⟩, ab⟩
        | .inr ab => ⟨⟨p₀, Finset.mem_insert_self p₀ F⟩,
            (⟨ab.1.1, (hVP ab.1.1).mp ab.1.2⟩, ⟨ab.2.1, (hCM ab.2.1).mp ab.2.2⟩)⟩
      invFun := fun ⟨⟨p, hp⟩, ab⟩ ↦ if h : p = p₀ then .inr
          (⟨ab.1.1, (hVP ab.1.1).mpr (by subst h; exact ab.1.2)⟩,
           ⟨ab.2.1, (hCM ab.2.1).mpr (by subst h; exact ab.2.2)⟩)
        else .inl ⟨⟨p, Finset.mem_of_mem_insert_of_ne hp h⟩, ab⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟨p, hp⟩, ab⟩ | ab
        · have hne : p ≠ p₀ := fun h ↦ hp₀ (h ▸ hp)
          dsimp only; split_ifs with h <;> [exact (hne h).elim; rfl]
        · dsimp only; split_ifs with h <;> [rfl; exact (h rfl).elim]
      right_inv := fun ⟨⟨p, _⟩, _⟩ ↦ by dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl }
  refine { equivM := (Equiv.sumAssoc D.M TF Pair₀).trans (Equiv.sumCongr (Equiv.refl D.M) eTF)
           equivS := (Equiv.sumAssoc D.S TF Pair₀).trans (Equiv.sumCongr (Equiv.refl D.S) eTF)
           adj_iff := ?_ }
  rintro (a | ((m | t) | ab) | s) w
  · rcases w with b | _ | ((s | t) | ab) <;> rfl
  · rcases w with b | _ | ((s | t') | ab')
    · rfl
    · exact Iff.rfl
    · change (D.graph.Adj (.marg m) (.sel s) ∧
            ¬ ∃ hp : D.graph.Adj (.marg m) (.sel s) ∧ ¬ D.toCausalGraph.IsSpecialPair m s,
              (⟨(m, s), hp⟩ : D.toCausalGraph.NonSpecialMS) ∈ insert p₀ F) ↔
          (D.graph.Adj (.marg m) (.sel s) ∧
            ¬ ∃ hp : D.graph.Adj (.marg m) (.sel s) ∧ ¬ D.toCausalGraph.IsSpecialPair m s,
              (⟨(m, s), hp⟩ : D.toCausalGraph.NonSpecialMS) ∈ F) ∧
            ¬ ((Sum.inl m : (splitMtoSFinset D F).M) = .inl p₀.1.1 ∧
              (Sum.inl s : (splitMtoSFinset D F).S) = .inl p₀.1.2)
      simp only [Finset.mem_insert, Sum.inl.injEq]
      refine ⟨fun ⟨hadj, hnot⟩ ↦ ⟨⟨hadj, fun ⟨hp, hmem⟩ ↦ hnot ⟨hp, Or.inr hmem⟩⟩, ?_⟩,
        fun ⟨⟨hadj, hnot⟩, hne⟩ ↦ ⟨hadj, ?_⟩⟩
      · rintro ⟨rfl, rfl⟩; exact hnot ⟨p₀.2, Or.inl (Subtype.ext (Prod.ext rfl rfl))⟩
      · rintro ⟨hp, heq | hmem⟩
        · have hms : (m, s) = p₀.1 := congrArg Subtype.val heq
          exact hne ⟨congrArg Prod.fst hms, congrArg Prod.snd hms⟩
        · exact hnot ⟨hp, hmem⟩
    · exact ⟨False.elim, fun h ↦ h.1⟩
    · exact Iff.rfl
  · rcases w with b | _ | ((s | t') | ab')
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨False.elim, fun h ↦ h.1⟩
    · exact ⟨fun h ↦ ⟨Sum.inl.inj (eTF.injective h), by rintro ⟨h1, _⟩; cases h1⟩,
        fun ⟨h, _⟩ ↦ congrArg (fun x ↦ eTF (.inl x)) h⟩
    · exact ⟨fun h ↦ (by have h' := eTF.injective h; cases h'), False.elim⟩
  · rcases w with b | _ | ((s | t') | ab')
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact ⟨fun h ↦ (by have h' := eTF.injective h; cases h'), False.elim⟩
    · exact eTF.apply_eq_iff_eq.trans Sum.inr.inj_iff
  · exact Iff.rfl

/-- Global `SplitM->S` preserves Observe&Do equivalence on any Stage-2 (`IsMerged`) DAG
(`prop:splitarrows`). -/
theorem obsAndDoEquiv_splitMtoS {V : Type u} [Fintype V] {D : CausalDAG V}
    (hM : D.toCausalGraph.IsMerged) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (splitMtoS D) α := by
  classical
  have hFin : ∀ F : Finset D.toCausalGraph.NonSpecialMS,
      ObsAndDoEquiv D (splitMtoSFinset D F) α := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => exact obsAndDoEquiv_of_nonVisIso (nonVisIso_splitMtoSFinset_empty hM.1).symm α
    | @insert p₀ F hp₀ ih =>
      have hET_F : (splitMtoSFinset D F).toCausalGraph.IsExogTerm :=
        (CausalGraph.isExogTerm_def _).mpr ⟨fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id,
          fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id⟩
      have hadj : (splitMtoSFinset D F).graph.Adj (.marg (.inl p₀.1.1)) (.sel (.inl p₀.1.2)) :=
        ⟨p₀.2.1, fun ⟨_, hmem⟩ ↦ hp₀ (by convert hmem)⟩
      have hStep := obsAndDoEquiv_splitMtoSAt_core (D := splitMtoSFinset D F) hET_F
        (m := .inl p₀.1.1) (s := .inl p₀.1.2)
        (fun m₁ m₂ h₁ h₂ ↦ by
          rcases m₁ with m₁ | _ <;> [skip; exact False.elim h₁]
          rcases m₂ with m₂ | _ <;> [skip; exact False.elim h₂]
          exact congrArg Sum.inl (hM.2.1 m₁ m₂ ⟨p₀.1.2, h₁.1, h₂.1⟩))
        (fun s₁ s₂ h₁ h₂ ↦ by
          rcases s₁ with s₁ | _ <;> [skip; exact False.elim h₁]
          rcases s₂ with s₂ | _ <;> [skip; exact False.elim h₂]
          exact congrArg Sum.inl (hM.2.2 s₁ s₂ ⟨p₀.1.1, h₁.1, h₂.1⟩))
        hadj α
      have hIso := obsAndDoEquiv_of_nonVisIso (nonVisIso_splitMtoSFinset_insert D hp₀) α
      rw [obsAndDoEquiv_iff] at ih hStep hIso ⊢; exact ih.trans (hStep.trans hIso)
  have hUniv := hFin Finset.univ
  have hIsoU := obsAndDoEquiv_of_nonVisIso (nonVisIso_splitMtoSFinset_univ D) α
  rw [obsAndDoEquiv_iff] at hUniv hIsoU ⊢; exact hUniv.trans hIsoU

/-- Applying `splitMtoS` to a Stage-2 (`IsMerged`) DAG establishes the Stage-3 (`IsSplit`)
invariant (`prop:splitarrows`). -/
theorem isSplit_splitMtoS {V : Type u} [Fintype V] {D : CausalDAG V}
    (hM : D.toCausalGraph.IsMerged) : (splitMtoS D).toCausalGraph.IsSplit := by
  have hET : (splitMtoS D).toCausalGraph.IsExogTerm := (CausalGraph.isExogTerm_def _).mpr
    ⟨fun u _ ↦ by rcases u with _ | (_ | _) | _ <;> exact id,
     fun _ w ↦ by rcases w with _ | _ | (_ | _) <;> exact id⟩
  refine ⟨⟨hET, ?_, ?_⟩, ?_⟩
  · rintro (m₁ | t₁) (m₂ | t₂) ⟨s₀ | t₀, h₁, h₂⟩ <;>
      first | exact False.elim h₁ | exact False.elim h₂ |
        exact congrArg Sum.inl (hM.2.1 m₁ m₂ ⟨s₀, h₁.1, h₂.1⟩) |
        exact congrArg Sum.inr (Eq.trans (h₁ : t₁ = t₀) (h₂ : t₂ = t₀).symm)
  · rintro (s₁ | t₁) (s₂ | t₂) ⟨m₀ | t₀, h₁, h₂⟩ <;>
      first | exact False.elim h₁ | exact False.elim h₂ |
        exact congrArg Sum.inl (hM.2.2 s₁ s₂ ⟨m₀, h₁.1, h₂.1⟩) |
        exact congrArg Sum.inr (Eq.trans (h₁ : t₀ = t₁).symm (h₂ : t₀ = t₂))
  · rintro (m | t) (s | t') h
    · obtain ⟨hadj', ⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ := (h : D.toCausalGraph.IsSpecialPair m s)
      refine ⟨⟨hadj', ⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩, ⟨a, CausalGraph.mem_visParentsSel_iff.mpr
          ((CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).mp ha),
        fun y hy ↦ hua y ((CausalGraph.mem_visParentsSel_iff (G := D.toCausalGraph)).mpr
          ((CausalGraph.mem_visParentsSel_iff (G := (splitMtoS D).toCausalGraph)).mp hy))⟩,
        ⟨b, CausalGraph.mem_visChildrenMarg_iff.mpr
          ((CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mp hb),
        fun y hy ↦ hub y ((CausalGraph.mem_visChildrenMarg_iff (G := D.toCausalGraph)).mpr
          ((CausalGraph.mem_visChildrenMarg_iff (G := (splitMtoS D).toCausalGraph)).mp hy))⟩⟩
    · exact False.elim h
    · exact False.elim h
    · cases (h : t = t'); exact ⟨rfl, ⟨t.2.1.1, CausalGraph.mem_visParentsSel_iff.mpr rfl,
          fun _ hy ↦ CausalGraph.mem_visParentsSel_iff.mp hy⟩,
        ⟨t.2.2.1, CausalGraph.mem_visChildrenMarg_iff.mpr rfl,
          fun _ hy ↦ CausalGraph.mem_visChildrenMarg_iff.mp hy⟩⟩
end Papers.arxiv_2509_20433

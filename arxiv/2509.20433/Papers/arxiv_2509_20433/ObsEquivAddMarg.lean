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
import Papers.arxiv_2509_20433.InvariancesSpecial
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-!
# Canonical-Graph Factorization Helpers and Marginalized-Face Addition

Shared probability/factorization and finite-order acyclicity (`isAcyclic_of_lt`) utilities for
`G.canGraph` together with `addMargFace`, liftability preservation
(`isLiftable_addMargFace_of_selectedToMarginal`), and the forward direction of Proposition 8
(`prop:selected-to-marginal`) of `arXiv:2509.20433v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».isAcyclic_of_lt`
- `Papers.«arxiv-2509.20433».addMargFace`
- `Papers.«arxiv-2509.20433».isLiftable_addMargFace_of_selectedToMarginal`
- `Papers.«arxiv-2509.20433».selectedToMarginal_fwd_helper`

## Source correspondence

- `arXiv:2509.20433v2`, `smdag_arXiv.tex`, Section `sec_added_marg_node`; `supp_arXiv.tex`,
  Appendix `app_selected_to_marginal`.

## Formalization notes

- None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

/-! ### Shared probability and causal-graph utilities -/

section CanGraphHelpers
variable {V : Type u} [Fintype V] {α : V → Type v} [∀ a, Fintype (α a)]

/-- Embed a special edge `e : G.SpecialEdgeType` as a marginalized vertex in `G.canGraph`. -/
abbrev canInlM {G : SmDG V} (e : G.SpecialEdgeType) : G.canGraph.M := .inl e
/-- Embed a marginalized face `A : G.MargFaceType` as a marginalized vertex in `G.canGraph`. -/
abbrev canInrM {G : SmDG V} (A : G.MargFaceType) : G.canGraph.M := .inr A
/-- Embed a special edge `e : G.SpecialEdgeType` as a selected vertex in `G.canGraph`. -/
abbrev canInlS {G : SmDG V} (e : G.SpecialEdgeType) : G.canGraph.S := .inl e
/-- Embed a selected face `B : G.SelFaceType` as a selected vertex in `G.canGraph`. -/
abbrev canInrS {G : SmDG V} (B : G.SelFaceType) : G.canGraph.S := .inr B

private lemma prod_nonneg' {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ∏ i, f i := Finset.prod_nonneg fun i _ ↦ hf i

lemma isProbDist_pi_prod {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [inst : Fintype (∀ i, κ i)] (k : ∀ i, κ i → ℝ) (hk : ∀ i, IsProbDist (k i)) :
    IsProbDist (fun f : ∀ i, κ i ↦ ∏ i, k i (f i)) := by classical
  refine isProbDist_iff.mpr ⟨fun _ ↦ prod_nonneg' fun i ↦ (hk i).nonneg _, ?_⟩
  rw [Subsingleton.elim inst Pi.instFintype, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hk i).sum_eq_one

lemma isProbDist_indEq {β : Type*} [Fintype β] (t₀ : β) :
    IsProbDist (fun y : β ↦ indEq y t₀) := by classical
  exact isProbDist_iff.mpr ⟨fun y ↦ indEq_nonneg y t₀, by simp_rw [indEq_eq_ite]; simp⟩

lemma isProbDist_mul_inv {β : Type*} [Fintype β] {w : β → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hpos : 0 < ∑ x, w x) : IsProbDist (fun x ↦ (∑ y, w y)⁻¹ * w x) :=
  isProbDist_iff.mpr ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hw x),
    by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']⟩

lemma isProbDist_dite_prop {p : Prop} [Decidable p] {β : Type*} [Fintype β]
    [Fintype (p → β)] {k : p → β → ℝ} (hk : ∀ h, IsProbDist (k h)) :
    IsProbDist (fun f : p → β ↦ if h : p then k h (f h) else 1) := by
  by_cases hp : p
  · simp_rw [dite_eq_left hp]
    exact (hk hp).comp_equiv ⟨fun f ↦ f hp, fun b _ ↦ b, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · simp_rw [dite_eq_right hp]
    have : Unique (p → β) := ⟨⟨fun h ↦ (hp h).elim⟩, fun _ ↦ funext fun h ↦ (hp h).elim⟩
    exact isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩

private lemma pos_of_prod_pos {ι : Type*} [Fintype ι] {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (hpos : 0 < ∏ i, f i) (i : ι) : 0 < f i := by_contra fun h ↦ hpos.ne' <|
  Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (not_lt.mp h) (h0 i))

private lemma inNeighborSet_marg_false {G : SmDG V} (m : G.canGraph.M)
    (u : G.canGraph.graph.inNeighborSet (.marg m)) : False :=
  ((CausalGraph.isExogTerm_def G.canGraph).mp G.canGraph_isToSpecial.1.1.1).1 u.1 m
    (Digraph.mem_inNeighborSet_iff.mp u.2)

/-- Vacuous parent-assignment tuple for any marginalized vertex `m` of `G.canGraph`. -/
@[expose] def emptyMargPa_canGraph {G : SmDG V} {F : G.canGraph.Vertex → Type*}
    (m : G.canGraph.M) : ∀ u : G.canGraph.graph.inNeighborSet (.marg m), F u.1 :=
  fun u ↦ (((CausalGraph.isExogTerm_def G.canGraph).mp G.canGraph_isToSpecial.1.1.1).1 u.1 m
    (Digraph.mem_inNeighborSet_iff.mp u.2)).elim

/-- Ex falso elimination for impossible incoming edges from a selected vertex of `G.canGraph`. -/
@[expose] def elimSel_canGraph {G : SmDG V} {s : G.canGraph.S} {w : G.canGraph.Vertex}
    (hu : CausalVertex.sel s ∈ G.canGraph.graph.inNeighborSet w) {X : Sort*} : X :=
  (((CausalGraph.isExogTerm_def G.canGraph).mp G.canGraph_isToSpecial.1.1.1).2 s w
    (Digraph.mem_inNeighborSet_iff.mp hu)).elim

lemma not_inNeighborSet_selInr_marg {G : SmDG V} (B : G.SelFaceType) (m : G.canGraph.M)
    (h : CausalVertex.marg m ∈ G.canGraph.graph.inNeighborSet (.sel (canInrS B))) : False := by
  cases m <;> exact Digraph.mem_inNeighborSet_iff.mp h

lemma not_inNeighborSet_selInl_margInr {G : SmDG V} (e : G.SpecialEdgeType)
    (A : G.MargFaceType)
    (h : CausalVertex.marg (canInrM A) ∈ G.canGraph.graph.inNeighborSet (.sel (canInlS e))) :
    False := Digraph.mem_inNeighborSet_iff.mp h

/-- Pull back a parent assignment at `.sel (canInrS B)` across smDGs sharing `selSys`. -/
@[expose] def pullSelInr {G₁ G₂ : SmDG V} (hs : G₁.selSys = G₂.selSys) {αM₁ αS₁ αM₂ αS₂}
    (B : G₁.SelFaceType) (pa₂ : ∀ u₂ : G₂.canGraph.graph.inNeighborSet (.sel (canInrS
      (⟨B.1, hs ▸ B.2⟩ : G₂.SelFaceType))), causalSpaceFamily α αM₂ αS₂ u₂.1) :
    ∀ u₁ : G₁.canGraph.graph.inNeighborSet (.sel (canInrS B)), causalSpaceFamily α αM₁ αS₁ u₁.1
  | ⟨.vis a, hu⟩ => pa₂ ⟨.vis a, hu⟩
  | ⟨.marg m, hu⟩ => (not_inNeighborSet_selInr_marg _ m hu).elim
  | ⟨.sel _, hu⟩ => elimSel_canGraph hu

lemma pullSelInr_mkAssign {G₁ G₂ : SmDG V} (hs : G₁.selSys = G₂.selSys)
    (P₁ : CausalParam G₁.canGraph α) (P₂ : CausalParam G₂.canGraph α) (B : G₁.SelFaceType)
    (xV : ∀ a, α a) (xM₁ xS₁ xM₂ xS₂) :
    pullSelInr hs (αM₁ := P₁.αM) (αS₁ := P₁.αS) (αM₂ := P₂.αM) (αS₂ := P₂.αS) B
      (fun w₂ ↦ P₂.mkAssign xV xM₂ xS₂ w₂.1) = (fun w₁ ↦ P₁.mkAssign xV xM₁ xS₁ w₁.1 :
        ∀ w₁ : G₁.canGraph.graph.inNeighborSet (.sel (canInrS B)), P₁.vertexSpace w₁.1) := by
  funext ⟨w, hw⟩; rcases w with a | m | _
  exacts [(P₂.mkAssign_vis ..).trans (P₁.mkAssign_vis ..).symm,
    (not_inNeighborSet_selInr_marg _ m hw).elim, elimSel_canGraph hw]

/-- Pull back a parent assignment at a special-edge selected vertex `.sel (canInlS e')`. -/
@[expose] def pullSelInlSpec {G₁ G₂ : SmDG V} (ofSpec : G₂.SpecialEdgeType → G₁.SpecialEdgeType)
    (hof : ∀ e', (ofSpec e').1 = e'.1) {αM₁ αS₁ αM₂ αS₂}
    (hM : ∀ e', αM₂ (canInlM e') → αM₁ (canInlM (ofSpec e'))) (e' : G₂.SpecialEdgeType)
    (pa₂ : ∀ u₂ : G₂.canGraph.graph.inNeighborSet (.sel (canInlS e')),
      causalSpaceFamily α αM₂ αS₂ u₂.1) :
    ∀ u₁ : G₁.canGraph.graph.inNeighborSet (.sel (canInlS (ofSpec e'))),
      causalSpaceFamily α αM₁ αS₁ u₁.1
  | ⟨.vis a, hu⟩ =>
      pa₂ ⟨.vis a, (Digraph.mem_inNeighborSet_iff.mp hu).trans (congrArg Prod.fst (hof e'))⟩
  | ⟨.marg (.inl _), hu⟩ => cast (congrArg (fun z ↦ αM₁ (canInlM z))
      (Digraph.mem_inNeighborSet_iff.mp hu).symm)
      (hM e' (pa₂ ⟨.marg (canInlM e'), Digraph.mem_inNeighborSet_iff.mpr rfl⟩))
  | ⟨.marg (.inr A), hu⟩ => (not_inNeighborSet_selInl_margInr (ofSpec e') A hu).elim
  | ⟨.sel _, hu⟩ => elimSel_canGraph hu

lemma pullSelInlSpec_mkAssign {G₁ G₂ : SmDG V}
    (ofSpec : G₂.SpecialEdgeType → G₁.SpecialEdgeType) (hof : ∀ e', (ofSpec e').1 = e'.1)
    (P₁ : CausalParam G₁.canGraph α) (P₂ : CausalParam G₂.canGraph α)
    (hM : ∀ e', P₂.αM (canInlM e') → P₁.αM (canInlM (ofSpec e'))) (e' : G₂.SpecialEdgeType)
    (xV : ∀ a, α a) (xM₁ xS₁ xM₂ xS₂) (hMeq : hM e' (xM₂ _) = xM₁ _) :
    pullSelInlSpec ofSpec hof hM e' (fun w₂ ↦ P₂.mkAssign xV xM₂ xS₂ w₂.1) =
      (fun w₁ ↦ P₁.mkAssign xV xM₁ xS₁ w₁.1 :
        ∀ w₁ : G₁.canGraph.graph.inNeighborSet (.sel (canInlS (ofSpec e'))),
          P₁.vertexSpace w₁.1) := by
  funext ⟨u, hu⟩; rcases u with a | (e₂ | A) | _
  · dsimp only [pullSelInlSpec]; rw [P₂.mkAssign_vis, P₁.mkAssign_vis]
  · obtain rfl : e₂ = ofSpec e' := Digraph.mem_inNeighborSet_iff.mp hu
    dsimp only [pullSelInlSpec]; rw [P₂.mkAssign_marg _ _ _ (canInlM e'), cast_eq, hMeq,
      P₁.mkAssign_marg _ _ _ (canInlM (ofSpec e'))]
  exacts [(not_inNeighborSet_selInl_margInr _ A hu).elim, elimSel_canGraph hu]

lemma obsDominates_of_forall_param {D D' : CausalDAG V}
    (h : ∀ P : CausalParam D.toCausalGraph α, 0 < smoSelProb P →
      ∃ P' : CausalParam D'.toCausalGraph α, 0 < smoSelProb P' ∧ smoDist P = smoDist P') :
    ObsDominates D D' α := by
  rw [obsDominates_iff]; intro p hp; obtain ⟨P, hpos, rfl⟩ := mem_smoModel_iff.mp hp
  exact mem_smoModel_iff.mpr (h P hpos)

lemma nonemptyMaxFaces_spec {V : Type u} {B : IndependenceSystem V} {A : Set V}
    (h : A ∈ B.nonemptyMaxFaces) : A ∈ B ∧ Maximal (· ∈ B) A ∧ A.Nonempty :=
  let h1 := IndependenceSystem.mem_nonemptyMaxFaces_iff.mp h
  let h2 := IndependenceSystem.mem_maximalFaces_iff.mp h1.1; ⟨h2.prop, h2, h1.2⟩

lemma sum_pi_unif_indEq_one {ι : Type u} [Fintype ι] {γ : ι → Type v} [∀ i, Fintype (γ i)]
    [inst : Fintype (∀ i, ULift.{u} (γ i))] (target : ∀ i, γ i) :
    (∑ z : (∀ i, ULift.{u} (γ i)),
      (∏ i, unifDist (ULift.{u} (γ i)) (z i)) * (∏ i, indEq (target i) (z i).down)) =
      ∏ i, (Fintype.card (ULift.{u} (γ i)) : ℝ)⁻¹ := by classical
  let z₀ : ∀ i, ULift.{u} (γ i) := fun i ↦ ULift.up (target i)
  rw [Finset.sum_eq_single z₀ (fun z _ hne ↦ by
      obtain ⟨i, hi⟩ : ∃ i, (z i).down ≠ target i := by
        by_contra hall; push Not at hall; exact hne (funext fun i ↦ ULift.ext (hall i))
      rw [Finset.prod_eq_zero (f := fun j ↦ indEq (target j) (z j).down)
        (Finset.mem_univ i) (indEq_of_ne hi.symm), mul_zero])
    fun h ↦ (h (Finset.mem_univ z₀)).elim]
  simp_rw [unifDist_apply, z₀, indEq_self, Finset.prod_const_one, mul_one]

lemma bayesianJointDist_canGraph (G : SmDG V) [Fintype G.SpecialEdgeType]
    [Fintype G.MargFaceType] [Fintype G.SelFaceType] (P : CausalParam G.canGraph α)
    (xV : ∀ a, α a) (xM : ∀ m, P.αM m) :
    bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV xM P.zeroS) =
      (∏ b : V, indEq (xV b) (P.visFun b (fun w ↦ P.mkAssign xV xM P.zeroS w.1))) *
        ((∏ e : G.SpecialEdgeType, P.K (.marg (canInlM e)) (emptyMargPa_canGraph _)
            (xM (canInlM e))) * (∏ A : G.MargFaceType, P.K (.marg (canInrM A))
            (emptyMargPa_canGraph _) (xM (canInrM A)))) *
        ((∏ e : G.SpecialEdgeType, P.K (.sel (canInlS e))
            (fun w ↦ P.mkAssign xV xM P.zeroS w.1) (P.zeroS (canInlS e))) *
          (∏ B : G.SelFaceType, P.K (.sel (canInrS B))
            (fun w ↦ P.mkAssign xV xM P.zeroS w.1) (P.zeroS (canInrS B)))) := by
  let e := causalVertexEquivSum V G.canGraph.M G.canGraph.S
  let f (w : G.canGraph.Vertex) : ℝ :=
    P.K w (fun u ↦ P.mkAssign xV xM P.zeroS u.1) (P.mkAssign xV xM P.zeroS w)
  change (∏ w, f w) = _
  rw [Fintype.prod_equiv e f (fun x ↦ f (e.symm x)) fun _ ↦ by rw [e.symm_apply_apply],
    Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
  have hv (a : V) : f (e.symm (.inl a)) = f (.vis a) := by
    rw [e.symm_apply_eq.mpr (causalVertexEquivSum_vis a).symm]
  have hm (m : G.canGraph.M) : f (e.symm (.inr (.inl m))) = f (.marg m) := by
    rw [e.symm_apply_eq.mpr (causalVertexEquivSum_marg m).symm]
  have hs (s : G.canGraph.S) : f (e.symm (.inr (.inr s))) = f (.sel s) := by
    rw [e.symm_apply_eq.mpr (causalVertexEquivSum_sel s).symm]
  simp_rw [hv, hm, hs]; dsimp only [f]
  have hM m : P.K (.marg m) (fun w ↦ P.mkAssign xV xM P.zeroS w.1)
      (P.mkAssign xV xM P.zeroS (.marg m)) = P.K (.marg m) (emptyMargPa_canGraph m) (xM m) := by
    rw [P.mkAssign_marg]; congr 1; exact funext fun u ↦ (inNeighborSet_marg_false _ u).elim
  simp_rw [P.mkAssign_sel, hM]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun b _ ↦ by rw [P.mkAssign_vis, P.K_vis_apply])
    ((Fintype.prod_equiv (ι := G.canGraph.M) (κ := G.SpecialEdgeType ⊕ G.MargFaceType)
      (Equiv.refl _) _ _ fun _ ↦ rfl).trans (Fintype.prod_sum_type _)))
    ((Fintype.prod_equiv (ι := G.canGraph.S) (κ := G.SpecialEdgeType ⊕ G.SelFaceType)
      (Equiv.refl _) _ _ fun _ ↦ rfl).trans (Fintype.prod_sum_type _))

lemma bayesian_nonneg (G : SmDG V) (P : CausalParam G.canGraph α) (xV xM) :
    0 ≤ bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV xM P.zeroS) :=
  @bayesianJointDist_nonneg _ _ _ (fun v ↦ @instFintypeCausalSpaceFamily _ _ _ _ _ _ _
    P.instFintypeαM P.instFintypeαS v) G.canGraph.graph P.K P.isCPT _

omit [Fintype V] in
lemma ofKernels_visFun {G : CausalGraph V} (αM) [∀ m, Fintype (αM m)]
    [∀ m, Nonempty (αM m)] (αS) [∀ s, Fintype (αS s)] (zeroS visF margK selK hMarg hSel)
    (a : V) (pa) : (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg
      hSel).visFun a pa = visF a pa := by
  have h := (CausalParam.ofKernels αM αS zeroS visF margK selK hMarg hSel).K_vis_apply a pa
    (ULift.up (visF a pa))
  change CausalParam.ofKernelsK visF margK selK (.vis a) pa (ULift.up (visF a pa)) = _ at h
  rw [CausalParam.ofKernelsK_vis, indEq_self] at h
  by_contra hne; rw [indEq_of_ne (Ne.symm hne)] at h; exact one_ne_zero h

lemma prod_split_pred {ι : Type u} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) :
    (∏ i : ι, f i) = (∏ i : {i : ι // p i}, f i.1) * (∏ i : {i : ι // ¬ p i}, f i.1) := by
  let e : ({i : ι // p i} ⊕ {i : ι // ¬ p i}) ≃ ι :=
    ⟨Sum.elim Subtype.val Subtype.val, fun i ↦ if h : p i then .inl ⟨i, h⟩ else .inr ⟨i, h⟩,
      fun | .inl ⟨_, h⟩ => by simp [h] | .inr ⟨_, h⟩ => by simp [h],
      fun i ↦ by by_cases h : p i <;> simp [h]⟩
  rw [← Fintype.prod_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.prod_sum_type]; rfl

lemma sum_split_2 {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (e : X ≃ A × B) (f : X → ℝ) (g : A → B → ℝ) (hfg : ∀ a b, f (e.symm (a, b)) = g a b) :
    (∑ x : X, f x) = ∑ b : B, ∑ a : A, g a b := by
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hfg a b

private lemma transGen_lt_of_adj_lt {n : ℕ} {D : Digraph (Fin n)} (h : ∀ u v, D.Adj u v → u < v)
    {u v : Fin n} (hp : Relation.TransGen D.Adj u v) : u < v :=
  hp.rec (fun h1 ↦ h _ _ h1) fun _ h2 ih ↦ lt_trans ih (h _ _ h2)

lemma isAcyclic_of_lt {n : ℕ} {D : Digraph (Fin n)} (h : ∀ u v, D.Adj u v → u < v) :
    D.IsAcyclic := Digraph.isAcyclic_iff.mpr fun _ hv ↦
  lt_irrefl _ (transGen_lt_of_adj_lt h hv)

lemma mem_nonemptyMaxFaces_ofGenerator_iff {V : Type u} (gen : Set (Set V))
    (hne : ∀ A ∈ gen, A.Nonempty) (hmax : ∀ A ∈ gen, ∀ B ∈ gen, A ⊆ B → A = B) {C : Set V} :
    C ∈ (IndependenceSystem.ofGenerator gen).nonemptyMaxFaces ↔ C ∈ gen := by
  simp only [IndependenceSystem.mem_nonemptyMaxFaces_iff, IndependenceSystem.mem_maximalFaces_iff,
    IndependenceSystem.mem_ofGenerator_iff]
  refine ⟨fun ⟨⟨h0, hM⟩, hne'⟩ ↦ ?_, fun hC ↦ ⟨⟨Or.inr ⟨C, hC, Set.Subset.rfl⟩,
    fun B hB hCB ↦ ?_⟩, hne C hC⟩⟩
  · rcases h0 with rfl | ⟨A, hA, hCA⟩
    exacts [(Set.not_nonempty_empty hne').elim,
      (Set.Subset.antisymm hCA (hM (Or.inr ⟨A, hA, Set.Subset.rfl⟩) hCA)) ▸ hA]
  · rcases hB with rfl | ⟨A, hA, hBA⟩
    exacts [(Set.not_nonempty_empty ((hne C hC).mono hCB)).elim,
      hBA.trans (hmax C hC A hA (hCB.trans hBA)).symm.subset]

lemma extract_of_bayesian_pos (G : SmDG V) (P : CausalParam G.canGraph α)
    {xV : ∀ a, α a} {xM : ∀ m, P.αM m}
    (hpos : 0 < bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV xM P.zeroS)) :
    (∀ b : V, xV b = P.visFun b fun w ↦ P.mkAssign xV xM P.zeroS w.1) ∧
    (∀ e : G.SpecialEdgeType, 0 < P.K (.marg (canInlM e)) (emptyMargPa_canGraph _)
      (xM (canInlM e))) ∧ (∀ A : G.MargFaceType, 0 < P.K (.marg (canInrM A))
      (emptyMargPa_canGraph _) (xM (canInrM A))) ∧ (∀ e : G.SpecialEdgeType,
      0 < P.K (.sel (canInlS e)) (fun w ↦ P.mkAssign xV xM P.zeroS w.1) (P.zeroS (canInlS e))) ∧
    (∀ B : G.SelFaceType, 0 < P.K (.sel (canInrS B))
      (fun w ↦ P.mkAssign xV xM P.zeroS w.1) (P.zeroS (canInrS B))) := by classical
  rw [bayesianJointDist_canGraph G P xV xM] at hpos; have hK := P.isCPT.nonneg
  have hp1 := pos_of_mul_pos_left hpos (mul_nonneg (prod_nonneg' fun _ ↦ hK _ _ _)
    (prod_nonneg' fun _ ↦ hK _ _ _))
  have hp2 := pos_of_mul_pos_right hpos (mul_nonneg (prod_nonneg' fun _ ↦ indEq_nonneg _ _)
    (mul_nonneg (prod_nonneg' fun _ ↦ hK _ _ _) (prod_nonneg' fun _ ↦ hK _ _ _)))
  have hm := pos_of_mul_pos_right hp1 (prod_nonneg' fun _ ↦ indEq_nonneg _ _)
  have hv := pos_of_mul_pos_left hp1 (mul_nonneg (prod_nonneg' fun _ ↦ hK _ _ _)
    (prod_nonneg' fun _ ↦ hK _ _ _))
  exact ⟨fun b ↦ by_contra fun hne ↦ (pos_of_prod_pos (fun _ ↦ indEq_nonneg _ _) hv b).ne'
    (indEq_of_ne hne), pos_of_prod_pos (fun _ ↦ hK _ _ _) (pos_of_mul_pos_left hm
    (prod_nonneg' fun _ ↦ hK _ _ _)), pos_of_prod_pos (fun _ ↦ hK _ _ _) (pos_of_mul_pos_right hm
    (prod_nonneg' fun _ ↦ hK _ _ _)), pos_of_prod_pos (fun _ ↦ hK _ _ _) (pos_of_mul_pos_left hp2
    (prod_nonneg' fun _ ↦ hK _ _ _)), pos_of_prod_pos (fun _ ↦ hK _ _ _) (pos_of_mul_pos_right hp2
    (prod_nonneg' fun _ ↦ hK _ _ _))⟩

private lemma pos_of_smoJointWeight_pos (G : SmDG V) (P : CausalParam G.canGraph α) {xV : ∀ a, α a}
    (hjw : 0 < smoJointWeight P xV) : ∃ xM : ∀ m, P.αM m,
      0 < bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV xM P.zeroS) := by classical
  rw [smoJointWeight_def, tsum_fintype] at hjw
  obtain ⟨xM, _, hxM⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjw.ne'
  exact ⟨xM, lt_of_le_of_ne (bayesian_nonneg G P xV xM) hxM.symm⟩

lemma pos_of_smoSelProb_pos (G : SmDG V) (P : CausalParam G.canGraph α)
    (hsel : 0 < smoSelProb P) : ∃ (xV : ∀ a, α a) (xM : ∀ m, P.αM m),
      0 < bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV xM P.zeroS) := by classical
  rw [smoSelProb_def, tsum_fintype] at hsel
  obtain ⟨xV, _, hxV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsel.ne'
  exact ⟨xV, pos_of_smoJointWeight_pos G P (lt_of_le_of_ne (smoJointWeight_nonneg P xV) hxV.symm)⟩

lemma pos_of_smoDist_pos (G : SmDG V) (P : CausalParam G.canGraph α) {xV : ∀ a, α a}
    (hpos : 0 < smoDist P xV) : ∃ xM : ∀ m, P.αM m,
      0 < bayesianJointDist G.canGraph.graph P.K (P.mkAssign xV xM P.zeroS) := by classical
  have hsel : 0 < smoSelProb P := lt_of_le_of_ne (by
      rw [smoSelProb_def, tsum_fintype]
      exact Finset.sum_nonneg fun y _ ↦ smoJointWeight_nonneg P y)
    fun h ↦ by rw [smoDist_apply, ← h, div_zero] at hpos; exact lt_irrefl _ hpos
  exact pos_of_smoJointWeight_pos G P (by rwa [smoDist_apply, lt_div_iff₀ hsel, zero_mul] at hpos)

lemma smoDist_pos_of_witness {G : SmDG V} (P : CausalParam G.canGraph α) (xV : ∀ a, α a)
    (xM : ∀ m, P.αM m) (hpos : 0 < bayesianJointDist G.canGraph.graph P.K
      (P.mkAssign xV xM P.zeroS)) : 0 < smoSelProb P ∧ 0 < smoDist P xV := by classical
  have hjw : 0 < smoJointWeight P xV := by
    rw [smoJointWeight_def, tsum_fintype]; exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun y _ ↦ bayesian_nonneg G P xV y) (Finset.mem_univ xM))
  have hsel : 0 < smoSelProb P := by
    rw [smoSelProb_def, tsum_fintype]; exact lt_of_lt_of_le hjw (Finset.single_le_sum
      (fun y _ ↦ smoJointWeight_nonneg P y) (Finset.mem_univ xV))
  exact ⟨hsel, by rw [smoDist_apply]; exact div_pos hjw hsel⟩

end CanGraphHelpers

/-! ### `addMargFace`, liftability, and forward simulation for Proposition 7.1 -/

/-- Add `cl(V_s)` to the marginalized independence system of `G`. -/
@[expose] def addMargFace {V : Type u} (G : SmDG V) (V_s : Set V) : SmDG V where
  dirGraph := G.dirGraph
  margSys := IndependenceSystem.ofGenerator (insert V_s G.margSys.faces)
  selSys := G.selSys

lemma addMargFace_def {V : Type u} (G : SmDG V) (V_s : Set V) : addMargFace G V_s =
    ⟨G.dirGraph, IndependenceSystem.ofGenerator (insert V_s G.margSys.faces), G.selSys⟩ := rfl
@[simp] lemma addMargFace_dirGraph {V : Type u} (G : SmDG V) (V_s : Set V) :
    (addMargFace G V_s).dirGraph = G.dirGraph := rfl
@[simp] lemma addMargFace_margSys {V : Type u} (G : SmDG V) (V_s : Set V) :
    (addMargFace G V_s).margSys = IndependenceSystem.ofGenerator (insert V_s G.margSys.faces) :=
  rfl
@[simp] lemma addMargFace_selSys {V : Type u} (G : SmDG V) (V_s : Set V) :
    (addMargFace G V_s).selSys = G.selSys := rfl

lemma addMarg_edges_iff {V : Type u} (G : SmDG V) {V_s : Set V}
    (hMargCov : ∀ v ∈ V_s, {v} ∈ G.margSys) :
    (∀ a b, G.IsSpecialEdge a b ↔ (addMargFace G V_s).IsSpecialEdge a b) ∧
      (∀ a b, G.IsOrdinaryEdge a b ↔ (addMargFace G V_s).IsOrdinaryEdge a b) := by
  have h1 v : {v} ∈ (addMargFace G V_s).margSys ↔ {v} ∈ G.margSys := by
    rw [addMargFace_margSys, IndependenceSystem.mem_ofGenerator_iff]
    refine ⟨?_, fun hv ↦ Or.inr ⟨{v}, Or.inr hv, Set.Subset.rfl⟩⟩
    rintro (h0 | ⟨C, rfl | hC, hvC⟩)
    exacts [absurd (Set.mem_singleton v) (h0 ▸ Set.notMem_empty v),
      hMargCov v (hvC (Set.mem_singleton v)), G.margSys.subset_mem hC hvC]
  exact ⟨fun _ _ ↦ by simp only [SmDG.isSpecialEdge_iff, addMargFace_dirGraph, addMargFace_selSys,
      h1], fun _ _ ↦ by simp only [SmDG.isOrdinaryEdge_iff, addMargFace_dirGraph,
      addMargFace_selSys, h1]⟩

/-- Adding `cl(V_s)` to `G.margSys` preserves liftability whenever every `v ∈ V_s` already
belongs to some marginalized face of `G`. -/
theorem isLiftable_addMargFace_of_selectedToMarginal {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) (V_s : Set V) (hMargCov : ∀ v ∈ V_s, {v} ∈ G.margSys) :
    (addMargFace G V_s).IsLiftable :=
  (SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic _).mpr <|
    ((SmDG.isLiftable_iff_ordinaryDigraph_isAcyclic G).mp hLift).anti fun a b hab ↦
      ((addMarg_edges_iff G hMargCov).2 a b).mpr hab

lemma addMargFace_margMax_mem_or_eq {V : Type u} (G : SmDG V) {V_s : Set V}
    (hVs_ne : V_s.Nonempty) (hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s) :
    V_s ∈ (addMargFace G V_s).margSys.nonemptyMaxFaces ∧
      (∀ A ∈ (addMargFace G V_s).margSys.nonemptyMaxFaces,
        A ≠ V_s → A ∈ G.margSys.nonemptyMaxFaces ∧ Disjoint V_s A) ∧
      (∀ A ∈ G.margSys.nonemptyMaxFaces,
        A ⊆ V_s ∨ (Disjoint V_s A ∧ A ∈ (addMargFace G V_s).margSys.nonemptyMaxFaces)) := by
  have hVs_mem : V_s ∈ (addMargFace G V_s).margSys :=
    IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨V_s, Or.inl rfl, Set.Subset.rfl⟩)
  have mkM {B : IndependenceSystem V} A hA hmax hne : A ∈ B.nonemptyMaxFaces :=
    IndependenceSystem.mem_nonemptyMaxFaces_iff.mpr
      ⟨IndependenceSystem.mem_maximalFaces_iff.mpr ⟨hA, hmax⟩, hne⟩
  refine ⟨mkM V_s hVs_mem (fun B hB hVsB ↦ ?_) hVs_ne, fun A hA hAne ↦ ?_, fun A hA ↦ ?_⟩
  · rcases IndependenceSystem.mem_ofGenerator_iff.mp hB with rfl | ⟨C, rfl | hC, hBC⟩
    exacts [(Set.not_nonempty_empty (hVs_ne.mono hVsB)).elim, hBC,
      hBC.trans (hDisj C hC ⟨hVs_ne.some, hVs_ne.some_mem, hBC (hVsB hVs_ne.some_mem)⟩)]
  · obtain ⟨hAmem, hAmax, hAne'⟩ := nonemptyMaxFaces_spec hA
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hAmem with h0 | ⟨C, rfl | hC, hAC⟩
    · exact (Set.not_nonempty_empty (h0 ▸ hAne')).elim
    · exact (hAne (Set.Subset.antisymm hAC (hAmax.2 hVs_mem hAC))).elim
    · have hDC : Disjoint V_s C := Set.disjoint_left.mpr fun v hvVs hvC ↦ hAne <|
        let hs := hAC.trans (hDisj C hC ⟨v, hvVs, hvC⟩)
        Set.Subset.antisymm hs (hAmax.2 hVs_mem hs)
      exact ⟨mkM A (G.margSys.subset_mem hC hAC) (fun B hB ↦ hAmax.2
        (IndependenceSystem.mem_ofGenerator_iff.mpr (Or.inr ⟨B, Or.inr hB, Set.Subset.rfl⟩)))
        hAne', hDC.mono_right hAC⟩
  · obtain ⟨hAmem, hAmax, hAne'⟩ := nonemptyMaxFaces_spec hA
    by_cases hsub : A ⊆ V_s; · exact Or.inl hsub
    have hDA : Disjoint V_s A :=
      Set.disjoint_left.mpr fun v hvVs hvA ↦ hsub (hDisj A hAmem ⟨v, hvVs, hvA⟩)
    refine Or.inr ⟨hDA, mkM A (IndependenceSystem.mem_ofGenerator_iff.mpr
      (Or.inr ⟨A, Or.inr hAmem, Set.Subset.rfl⟩)) (fun B hB hAB ↦ ?_) hAne'⟩
    rcases IndependenceSystem.mem_ofGenerator_iff.mp hB with rfl | ⟨C, rfl | hC, hBC⟩
    exacts [(Set.not_nonempty_empty (hAne'.mono hAB)).elim,
      (Set.disjoint_left.mp hDA (hBC (hAB hAne'.some_mem)) hAne'.some_mem).elim,
      hAmax.2 (G.margSys.subset_mem hC hBC) hAB]

/-- Map a nonempty maximal marginalized face of `G` into one of `addMargFace G V_s`. -/
noncomputable def addMargMapFace {V : Type u} (G : SmDG V) {V_s : Set V}
    (hVs_ne : V_s.Nonempty) (hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s)
    (A : G.MargFaceType) : (addMargFace G V_s).MargFaceType := by classical
  have h := addMargFace_margMax_mem_or_eq G hVs_ne hDisj
  exact if hsub : A.1 ⊆ V_s then ⟨V_s, h.1⟩ else ⟨A.1, ((h.2.2 A A.2).resolve_left hsub).2⟩

lemma addMargMapFace_spec {V : Type u} (G : SmDG V) {V_s : Set V}
    (hVs_ne : V_s.Nonempty) (hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s)
    (A : G.MargFaceType) : (¬ A.1 ⊆ V_s → (addMargMapFace G hVs_ne hDisj A).1 = A.1) ∧
      A.1 ⊆ (addMargMapFace G hVs_ne hDisj A).1 := by classical
  dsimp only [addMargMapFace]; split_ifs with hsub
  exacts [⟨fun hn ↦ (hn hsub).elim, hsub⟩, ⟨fun _ ↦ rfl, Set.Subset.rfl⟩]

lemma selectedToMarginal_fwd_helper {V : Type u} [Fintype V] (G : SmDG V)
    (hLift : G.IsLiftable) (V_s : Set V) (hVs_ne : V_s.Nonempty)
    (hMargCov : ∀ v ∈ V_s, {v} ∈ G.margSys)
    (hDisj : ∀ V_m ∈ G.margSys, (V_s ∩ V_m).Nonempty → V_m ⊆ V_s)
    (hLift' : (addMargFace G V_s).IsLiftable) (α : V → Type v) [∀ a, Fintype (α a)]
    (P : CausalParam (G.canDAG hLift).toCausalGraph α) (hsel : 0 < smoSelProb P) :
    ∃ P' : CausalParam ((addMargFace G V_s).canDAG hLift').toCausalGraph α,
      0 < smoSelProb P' ∧ smoDist P = smoDist P' := by classical
  let G' := addMargFace G V_s; let P0 : CausalParam G.canGraph α := P
  obtain ⟨hSpec, hOrd⟩ := addMarg_edges_iff G hMargCov
  let mapFace := addMargMapFace G hVs_ne hDisj
  let toSpec (e : G.SpecialEdgeType) : G'.SpecialEdgeType := ⟨e.1, (hSpec _ _).mp e.2⟩
  let ofSpec (e' : G'.SpecialEdgeType) : G.SpecialEdgeType := ⟨e'.1, (hSpec _ _).mpr e'.2⟩
  let eSpec : G'.SpecialEdgeType ≃ G.SpecialEdgeType := ⟨ofSpec, toSpec, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let αM' : G'.canGraph.M → Type (max u v)
    | .inl e' => P0.αM (canInlM (ofSpec e'))
    | .inr A' => ∀ A : {A : G.MargFaceType // mapFace A = A'}, P0.αM (canInrM A.1)
  let αS' : G'.canGraph.S → Type (max u v)
    | .inl e' => P0.αS (canInlS (ofSpec e')) | .inr B' => P0.αS (canInrS B')
  let pullVis b (pa' : ∀ u' : G'.canGraph.graph.inNeighborSet (.vis b),
      causalSpaceFamily α αM' αS' u'.1) : ∀ u : G.canGraph.graph.inNeighborSet (.vis b),
      P0.vertexSpace u.1
    | ⟨.vis a, hu⟩ => pa' ⟨.vis a, (hOrd a b).mp hu⟩
    | ⟨.marg (.inl e), hu⟩ => pa' ⟨.marg (canInlM (toSpec e)), hu⟩
    | ⟨.marg (.inr A), hu⟩ =>
        pa' ⟨.marg (canInrM (mapFace A)), (addMargMapFace_spec G hVs_ne hDisj A).2 hu⟩ ⟨A, rfl⟩
    | ⟨.sel _, hu⟩ => elimSel_canGraph hu
  let margK' : ∀ m' : G'.canGraph.M, (∀ u' : G'.canGraph.graph.inNeighborSet (.marg m'),
      causalSpaceFamily α αM' αS' u'.1) → αM' m' → ℝ
    | .inl e', _, x => P0.K (.marg (canInlM (ofSpec e'))) (emptyMargPa_canGraph _) x
    | .inr _, _, x => ∏ A, P0.K (.marg (canInrM A.1)) (emptyMargPa_canGraph _) (x A)
  let selK' : ∀ s' : G'.canGraph.S, (∀ u' : G'.canGraph.graph.inNeighborSet (.sel s'),
      causalSpaceFamily α αM' αS' u'.1) → αS' s' → ℝ
    | .inl e', pa', y => P0.K (.sel (canInlS (ofSpec e')))
        (pullSelInlSpec ofSpec (fun _ ↦ rfl) (fun _ x ↦ x) e' pa') y
    | .inr B', pa', y => P0.K (.sel (canInrS B')) (pullSelInr (G₁ := G) (G₂ := G') rfl B' pa') y
  let P' : CausalParam G'.canGraph α := @CausalParam.ofKernels V G'.canGraph α _ αM'
    (fun | .inl _ => P0.instFintypeαM _ | .inr _ => Pi.instFintype)
    (fun | .inl _ => P0.instNonemptyαM _ | .inr _ => ⟨fun _ ↦ (P0.instNonemptyαM _).some⟩)
    αS' (fun | .inl _ => P0.instFintypeαS _ | .inr B' => P0.instFintypeαS (canInrS B'))
    (fun | .inl e' => P0.zeroS (canInlS (ofSpec e')) | .inr B' => P0.zeroS (canInrS B'))
    (fun b pa' ↦ P0.visFun b (pullVis b pa')) margK' selK'
    (fun | .inl e', _ => P0.isCPT (.marg (canInlM (ofSpec e'))) (emptyMargPa_canGraph _)
         | .inr _, _ => isProbDist_pi_prod _ fun _ ↦ P0.isCPT _ _)
    (fun | .inl e', pa' => P0.isCPT (.sel (canInlS (ofSpec e')))
             (pullSelInlSpec ofSpec (fun _ ↦ rfl) (fun _ x ↦ x) e' pa')
         | .inr B', pa' => P0.isCPT (.sel (canInrS B'))
             (pullSelInr (G₁ := G) (G₂ := G') rfl B' pa'))
  let eM : (∀ m' : G'.canGraph.M, P'.αM m') ≃ (∀ m : G.canGraph.M, P0.αM m) :=
    { toFun := fun y m ↦ match m with
        | .inl e => y (canInlM (toSpec e)) | .inr A => y (canInrM (mapFace A)) ⟨A, rfl⟩
      invFun := fun x m' ↦ match m' with
        | .inl e' => x (canInlM (ofSpec e')) | .inr _ => fun A ↦ x (canInrM A.1)
      left_inv := fun _ ↦ funext fun m' ↦ match m' with
        | .inl _ => rfl | .inr _ => funext fun ⟨_, h⟩ ↦ by cases h; rfl
      right_inv := fun _ ↦ funext fun m ↦ match m with | .inl _ => rfl | .inr _ => rfl }
  have hW (xV : ∀ a, α a) : smoJointWeight P' xV = smoJointWeight P0 xV := by
    have : ∀ m', Fintype (P'.αM m') := P'.instFintypeαM
    rw [smoJointWeight_def, smoJointWeight_def, tsum_fintype, tsum_fintype]
    refine Fintype.sum_equiv eM _ _ fun y ↦ (bayesianJointDist_canGraph G' P' xV y).trans
      (Eq.trans ?_ (bayesianJointDist_canGraph G P0 xV (eM y)).symm)
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun b _ ↦ congrArg (indEq (xV b)) ?_) (congrArg₂ (· * ·)
        (Fintype.prod_equiv eSpec _ _ fun _ ↦ CausalParam.ofKernelsK_marg ..) ?_))
      (congrArg₂ (· * ·) (Fintype.prod_equiv eSpec _ _ fun e' ↦
        (CausalParam.ofKernelsK_sel (G := G'.canGraph) _ margK' selK' (canInlS e') _ _).trans
          (congrArg (fun pa ↦ P0.K _ pa _) (pullSelInlSpec_mkAssign ofSpec (fun _ ↦ rfl) P0 P'
            (fun _ x ↦ x) e' xV _ _ _ _ rfl)))
        (Finset.prod_congr rfl fun B _ ↦
          (CausalParam.ofKernelsK_sel (G := G'.canGraph) _ margK' selK' (canInrS B) _ _).trans
            (congrArg (fun pa ↦ P0.K _ pa _)
              (pullSelInr_mkAssign (G₁ := G) (G₂ := G') rfl P0 P' B xV _ _ _ _))))
    · rw [ofKernels_visFun]; congr 1; funext ⟨u, hu⟩; rcases u with a | (e | A) | _
      exacts [(P'.mkAssign_vis ..).trans (P0.mkAssign_vis ..).symm,
        (P'.mkAssign_marg _ _ _ (canInlM (toSpec e))).trans
          (P0.mkAssign_marg xV (eM y) P0.zeroS (canInlM e)).symm,
        (congrFun (P'.mkAssign_marg _ _ _ (canInrM (mapFace A))) ⟨A, rfl⟩).trans
          (P0.mkAssign_marg xV (eM y) P0.zeroS (canInrM A)).symm, elimSel_canGraph hu]
    · rw [← (Equiv.sigmaFiberEquiv mapFace).prod_comp (fun A ↦ P0.K (.marg (canInrM A))
          (emptyMargPa_canGraph _) (eM y (canInrM A))), Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun A' _ ↦ (CausalParam.ofKernelsK_marg (G := G'.canGraph) _
        margK' selK' (canInrM A') _ _).trans <| Finset.prod_congr rfl fun ⟨A, hA⟩ _ ↦ by
        cases hA; rfl
  have hDist := smoDist_eq_of_smoJointWeight_smul P' P0 zero_lt_one fun xV ↦ by
    rw [one_mul, hW xV]
  exact ⟨P', hDist.1.mpr hsel, hDist.2.symm⟩

end Papers.arxiv_2509_20433

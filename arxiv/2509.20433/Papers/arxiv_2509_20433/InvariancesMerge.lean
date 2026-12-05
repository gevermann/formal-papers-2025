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

public import Papers.arxiv_2509_20433.InvariancesExogMerge
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Observe&Do Invariances: Merging Marginalized and Selected Vertices

This module proves Proposition 2 (`prop_merging`) of `arXiv:2509.20433`, showing that in any
`IsExogTerm` causal DAG:
1. Merging marginalized vertices sharing a selected child (`mergeMAt`, `mergeM`) preserves
   `ObsAndDoEquiv`.
2. Merging selected vertices sharing a marginalized parent (`mergeSAt`, `mergeS`) preserves
   `ObsAndDoEquiv`.
3. `mergeS (mergeM D)` preserves `ObsAndDoEquiv` and satisfies `CausalGraph.IsMerged`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».obsAndDoEquiv_mergeMAt`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_mergeM`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_mergeSAt`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_mergeS`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_mergeS_mergeM`
- `Papers.«arxiv-2509.20433».isMerged_mergeS_mergeM`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec:invariances`: Proposition `prop_merging`
  (`le:merging-endovars-projection`, `le:merging-selected-projection`).
- `arXiv:2509.20433`, `supp_arXiv.tex`, Subsection `app:smm-invariances-e`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

private lemma isProbDist_bernoulli_cpt {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (s : G.S) (pa) :
    IsProbDist (bernoulliULift.{w} (P.K (.sel s) pa (P.zeroS s))) :=
  let h := P.isCPT (.sel s) pa; isProbDist_bernoulliULift (h.nonneg _)
    (h.sum_eq_one ▸ Finset.single_le_sum (fun y _ ↦ h.nonneg y) (Finset.mem_univ _))

private lemma isProbDist_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (k : ∀ i, κ i → ℝ) (hk : ∀ i, IsProbDist (k i)) :
    IsProbDist (fun f : ∀ i, κ i ↦ ∏ i, k i (f i)) :=
  isProbDist_iff.mpr ⟨fun f ↦ Finset.prod_nonneg fun i _ ↦ (hk i).nonneg (f i),
    by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ (hk i).sum_eq_one⟩

private lemma isProbDist_prod {X Y : Type*} [Fintype X] [Fintype Y] {p₁ : X → ℝ} {p₂ : Y → ℝ}
    (h₁ : IsProbDist p₁) (h₂ : IsProbDist p₂) : IsProbDist (fun z : X × Y ↦ p₁ z.1 * p₂ z.2) :=
  isProbDist_iff.mpr ⟨fun z ↦ mul_nonneg (h₁.nonneg z.1) (h₂.nonneg z.2),
    by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h₁.sum_eq_one, h₂.sum_eq_one, mul_one]⟩

private lemma smiFullJoint_smul_of_factors {V : Type u} [Fintype V] {G G' : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α) (P' : CausalParam G' α)
    (Q : (∀ a, α a) → ℝ) (xSharp xFlat : ∀ a, α a) (xM : ∀ m, P.αM m) (xM' : ∀ m', P'.αM m')
    (c : ℝ) (hV : (∏ a : V, P.K (.vis a) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
        (P.mkAssign xFlat xM P.zeroS (.vis a))) =
      ∏ a : V, P'.K (.vis a) (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.vis a)))
    (hM : (∏ m : G.M, P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
        (P.mkAssign xFlat xM P.zeroS (.marg m))) =
      c * ∏ m' : G'.M, P'.K (.marg m') (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.marg m')))
    (hS : (∏ s : G.S, P.K (.sel s) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
        (P.mkAssign xFlat xM P.zeroS (.sel s))) =
      ∏ s' : G'.S, P'.K (.sel s') (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1)
        (P'.mkAssign xFlat xM' P'.zeroS (.sel s'))) :
    smiFullJoint P Q xSharp xFlat xM P.zeroS = c * smiFullJoint P' Q xSharp xFlat xM' P'.zeroS := by
  have prodCV : ∀ {M S : Type u} [Fintype M] [Fintype S] (f : CausalVertex V M S → ℝ),
      (∏ w, f w) = (∏ a, f (.vis a)) * (∏ m, f (.marg m)) * (∏ s, f (.sel s)) :=
    fun {M S} _ _ f ↦ by
      let g : V ⊕ M ⊕ S → ℝ
        | .inl a => f (.vis a) | .inr (.inl m) => f (.marg m) | .inr (.inr s) => f (.sel s)
      have hfg : (∏ w, f w) = ∏ w, g (causalVertexEquivSum V M S w) :=
        Finset.prod_congr rfl fun w _ ↦ by cases w <;> simp [g]
      rw [hfg, (causalVertexEquivSum V M S).prod_comp]
      simp only [Fintype.prod_sum_type, mul_assoc]; rfl
  rw [smiFullJoint_def, smiFullJoint_def, prodCV, prodCV, hV, hM, hS]; ring

private lemma smiFullJoint_eq_zero_of_factor {V : Type u} [Fintype V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (xSharp xFlat : ∀ a, α a) (xM : ∀ m, P.αM m) (w : G.Vertex)
    (hw : P.K w (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (P.mkAssign xFlat xM P.zeroS w) = 0) :
    smiFullJoint P Q xSharp xFlat xM P.zeroS = 0 := by
  classical rw [smiFullJoint_def, Finset.prod_eq_zero (Finset.mem_univ w) hw, mul_zero]

private def emptyMargPa {V : Type u} {G : CausalGraph V} (hET : G.IsExogTerm)
    {F : G.Vertex → Type*} (m : G.M) : ∀ u : G.graph.inNeighborSet (.marg m), F u.1 :=
  fun u ↦ ((CausalGraph.isExogTerm_def G ▸ hET).1 u.1 m (Digraph.mem_inNeighborSet_iff.mp u.2)).elim

private lemma emptyMargPa_eq {V : Type u} {G : CausalGraph V} (hET : G.IsExogTerm)
    {F : G.Vertex → Type*} (m : G.M) (pa₁ pa₂ : ∀ u : G.graph.inNeighborSet (.marg m), F u.1) :
    pa₁ = pa₂ := funext fun u ↦
  ((CausalGraph.isExogTerm_def G ▸ hET).1 u.1 m (Digraph.mem_inNeighborSet_iff.mp u.2)).elim

private def elimSelIn {V : Type u} {G : CausalGraph V} (hET : G.IsExogTerm) {s : G.S}
    {w : G.Vertex} (hu : CausalVertex.sel s ∈ G.graph.inNeighborSet w) {X : Sort*} : X :=
  ((CausalGraph.isExogTerm_def G ▸ hET).2 s w (Digraph.mem_inNeighborSet_iff.mp hu)).elim

/-! ### Pair-quotient equivalence characterization and cardinality reduction -/

private abbrev pairRel {X : Type*} (x₁ x₂ : X) : X → X → Prop := fun a b ↦ a = x₁ ∧ b = x₂

private lemma quot_mk_pairRel_eq_iff {X : Type*} {x₁ x₂ a b : X} :
    Quot.mk (pairRel x₁ x₂) a = Quot.mk (pairRel x₁ x₂) b ↔
      a = b ∨ (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁) := by
  let P (u v : X) := u = v ∨ (u = x₁ ∧ v = x₂) ∨ (u = x₂ ∧ v = x₁)
  have htr : ∀ {u v w}, P u v → P v w → P u w := by
    rintro u v w (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩) <;> simp_all [P]
  refine ⟨fun h ↦ Eq.mp (congrArg (Quot.lift (P a) fun _ _ hy ↦
    propext ⟨fun h₁ ↦ htr h₁ (Or.inr (Or.inl hy)),
      fun h₂ ↦ htr h₂ (Or.inr (Or.inr hy.symm))⟩) h) (Or.inl rfl), ?_⟩
  rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [rfl, Quot.sound ⟨rfl, rfl⟩, (Quot.sound ⟨rfl, rfl⟩).symm]

private noncomputable def pairQuotEquivNeFirst {X : Type*} {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    {x : X // x ≠ x₁} ≃ Quot (pairRel x₁ x₂) :=
  Equiv.ofBijective (fun x ↦ Quot.mk (pairRel x₁ x₂) x.1) ⟨fun a b hab ↦ by
    rcases quot_mk_pairRel_eq_iff.mp hab with h | ⟨h1, _⟩ | ⟨_, h2⟩
    exacts [Subtype.ext h, (a.2 h1).elim, (b.2 h2).elim], fun q ↦ by
      obtain ⟨x, rfl⟩ := Quot.exists_rep q; by_cases hx : x = x₁
      · subst hx; exact ⟨⟨x₂, hne.symm⟩, (Quot.sound ⟨rfl, rfl⟩).symm⟩
      · exact ⟨⟨x, hx⟩, rfl⟩⟩

private lemma card_pairQuot_lt {X : Type*} [Fintype X] {x₁ x₂ : X}
    [instQ : Fintype (Quot (pairRel x₁ x₂))] (hne : x₁ ≠ x₂) :
    @Fintype.card (Quot (pairRel x₁ x₂)) instQ < Fintype.card X := by
  classical
  have h : Fintype.card {x : X // x ≠ x₁} = @Fintype.card (Quot (pairRel x₁ x₂)) instQ :=
    @Fintype.card_congr _ _ _ instQ (pairQuotEquivNeFirst hne)
  rw [← h]; exact Fintype.card_subtype_lt (p := fun x ↦ x ≠ x₁) fun h ↦ h rfl

/-! ### Quotient DAG structural and dominance helpers -/

private lemma isExogTerm_quotMargDAG {V : Type u} (D : CausalDAG V) (rM : D.M → D.M → Prop) :
    (quotMargDAG D rM).toCausalGraph.IsExogTerm := (CausalGraph.isExogTerm_def _).mpr
  ⟨fun u _ ↦ by cases u <;> exact False.elim, fun _ w ↦ by cases w <;> exact False.elim⟩

private lemma isExogTerm_quotSelDAG {V : Type u} (D : CausalDAG V) (rS : D.S → D.S → Prop) :
    (quotSelDAG D rS).toCausalGraph.IsExogTerm := (CausalGraph.isExogTerm_def _).mpr
  ⟨fun u _ ↦ by cases u <;> exact False.elim, fun _ w ↦ by cases w <;> exact False.elim⟩

private def nonVisIso_quotMargDAG_of_sub_eq {V : Type u} (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) (rM : D.M → D.M → Prop) (hEq : ∀ a b, rM a b → a = b) :
    D.toCausalGraph.NonVisIso (quotMargDAG D rM).toCausalGraph :=
  let eM : D.M ≃ (quotMargDAG D rM).M :=
    ⟨Quot.mk rM, Quot.lift id hEq, fun _ ↦ rfl, Quot.ind fun _ ↦ rfl⟩
  { equivM := eM, equivS := Equiv.refl D.S
    adj_iff := fun u w ↦ by
      have hET' := CausalGraph.isExogTerm_def _ ▸ hET
      cases u <;> cases w <;> first | exact Iff.rfl | exact ⟨False.elim, hET'.1 _ _⟩ |
        exact ⟨False.elim, hET'.2 _ _⟩ |
        exact ⟨fun ⟨_, hm', h⟩ ↦ eM.injective hm' ▸ h, fun h ↦ ⟨_, rfl, h⟩⟩ }

private def nonVisIso_quotSelDAG_of_sub_eq {V : Type u} (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) (rS : D.S → D.S → Prop) (hEq : ∀ a b, rS a b → a = b) :
    D.toCausalGraph.NonVisIso (quotSelDAG D rS).toCausalGraph :=
  let eS : D.S ≃ (quotSelDAG D rS).S :=
    ⟨Quot.mk rS, Quot.lift id hEq, fun _ ↦ rfl, Quot.ind fun _ ↦ rfl⟩
  { equivM := Equiv.refl D.M, equivS := eS
    adj_iff := fun u w ↦ by
      have hET' := CausalGraph.isExogTerm_def _ ▸ hET
      cases u <;> cases w <;> first | exact Iff.rfl | exact ⟨False.elim, hET'.1 _ _⟩ |
        exact ⟨False.elim, hET'.2 _ _⟩ |
        exact ⟨fun ⟨_, hs', h⟩ ↦ eS.injective hs' ▸ h, fun h ↦ ⟨_, rfl, h⟩⟩ }

private theorem obsAndDoDominates_quotMargDAG {V : Type u} [Fintype V] (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) (rM : D.M → D.M → Prop)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoDominates D (quotMargDAG D rM) α := by
  classical
  let G' := (quotMargDAG D rM).toCausalGraph; let π : D.M → G'.M := Quot.mk rM
  refine obsAndDoDominates_of_forall_param fun P _ ↦ ?_
  let αM' : G'.M → Type (max u v) := fun q ↦ ∀ m : {m : D.M // π m = q}, P.αM m.1
  let αS' : G'.S → Type (max u v) := fun s ↦ P.αS s
  let instNM' : ∀ q, Nonempty (αM' q) := fun _ ↦ ⟨fun m ↦ Classical.arbitrary (P.αM m.1)⟩
  let toD : V ⊕ D.S → D.Vertex | .inl a => .vis a | .inr s => .sel s
  let toG' : V ⊕ D.S → G'.Vertex | .inl a => .vis a | .inr s => .sel s
  let pullPa (z : V ⊕ D.S)
      (pa' : ∀ u' : G'.graph.inNeighborSet (toG' z), causalSpaceFamily α αM' αS' u'.1) :
      ∀ u : D.graph.inNeighborSet (toD z), P.vertexSpace u.1
    | ⟨.vis b, hu⟩ => pa' ⟨.vis b, Digraph.mem_inNeighborSet_iff.mpr
        (by cases z <;> exact Digraph.mem_inNeighborSet_iff.mp hu)⟩
    | ⟨.marg m, hu⟩ => pa' ⟨.marg (π m), Digraph.mem_inNeighborSet_iff.mpr
        (by cases z <;> exact ⟨m, rfl, Digraph.mem_inNeighborSet_iff.mp hu⟩)⟩ ⟨m, rfl⟩
    | ⟨.sel _, hu⟩ => elimSelIn hET hu
  let margK' (q : G'.M) (_ : ∀ u' : G'.graph.inNeighborSet (.marg q),
      causalSpaceFamily α αM' αS' u'.1) (x : αM' q) : ℝ :=
    ∏ m : {m : D.M // π m = q}, P.K (.marg m.1) (emptyMargPa hET m.1) (x m)
  let selK' : ∀ s : G'.S, (∀ u' : G'.graph.inNeighborSet (.sel s),
      causalSpaceFamily α αM' αS' u'.1) → αS' s → ℝ :=
    fun s pa' ↦ P.K (.sel s) (pullPa (.inr s) pa')
  let P' : CausalParam G' α := @CausalParam.ofKernels V G' α _ αM' (fun _ ↦ inferInstance)
    instNM' αS' P.instFintypeαS P.zeroS (fun a pa' ↦ P.visFun a (pullPa (.inl a) pa')) margK'
    selK' (fun q _ ↦ isProbDist_pi_prod (fun m : {m : D.M // π m = q} ↦ P.K (.marg m.1) _)
      (fun m : {m : D.M // π m = q} ↦ P.isCPT (.marg m.1) _))
    (fun s pa' ↦ P.isCPT (.sel (s : D.S)) (pullPa (.inr (s : D.S)) pa'))
  refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' zero_lt_one fun Q _ xSharp xFlat ↦ ?_⟩
  rw [one_mul, smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
  let eM : (∀ q : G'.M, P'.αM q) ≃ (∀ m : D.M, P.αM m) :=
    { toFun := fun y m ↦ y (π m) ⟨m, rfl⟩, invFun := fun x _ m ↦ x m.1
      left_inv := fun y ↦ by funext q ⟨m, hm⟩; subst hm; rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv eM (fun yM ↦ smiFullJoint P Q xSharp xFlat (eM yM) P.zeroS)
    (fun xM ↦ smiFullJoint P Q xSharp xFlat xM P.zeroS) fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun yM _ ↦ ?_
  have hpull (z : V ⊕ D.S) : pullPa z (fun u' ↦ P'.mkAssign xSharp yM P'.zeroS u'.1) =
      fun u : D.graph.inNeighborSet (toD z) ↦ P.mkAssign xSharp (eM yM) P.zeroS u.1 := by
    funext ⟨u, hu⟩; cases u with
    | vis _ => dsimp only [pullPa]; rw [P'.mkAssign_vis, P.mkAssign_vis]
    | marg _ => dsimp only [pullPa]; rw [P'.mkAssign_marg, P.mkAssign_marg]; rfl
    | sel _ => exact elimSelIn hET hu
  refine (smiFullJoint_smul_of_factors P P' Q xSharp xFlat (eM yM) yM 1 ?_ ?_ ?_).trans (one_mul _)
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [P.mkAssign_vis, P'.mkAssign_vis, P.K_vis_apply]
    change indEq _ _ = CausalParam.ofKernelsK _ _ _ (.vis a) _ _
    rw [CausalParam.ofKernelsK_vis, hpull (.inl a)]
  · rw [one_mul]
    have hRHS : (∏ q : G'.M, P'.K (.marg q) (fun u' ↦ P'.mkAssign xSharp yM P'.zeroS u'.1)
          (P'.mkAssign xFlat yM P'.zeroS (.marg q))) =
        ∏ p : (Σ q : G'.M, {m : D.M // π m = q}),
          P.K (.marg p.2.1) (emptyMargPa hET p.2.1) (yM p.1 p.2) := by
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [P'.mkAssign_marg]; exact CausalParam.ofKernelsK_marg _ _ _ q _ (yM q)
    rw [hRHS]; symm; refine Fintype.prod_equiv (Equiv.sigmaFiberEquiv π) _ _ fun ⟨q, ⟨m, hm⟩⟩ ↦ ?_
    subst hm; rw [P.mkAssign_marg]; exact congrArg (P.K (.marg m) · _) (emptyMargPa_eq hET m _ _)
  · refine Fintype.prod_equiv (Equiv.refl D.S) _ _ fun s ↦ ?_
    let s' : G'.S := s
    change P.K (.sel s) _ (P.mkAssign xFlat (eM yM) P.zeroS (.sel s)) =
      P'.K (.sel s') _ (P'.mkAssign xFlat yM P'.zeroS (.sel s'))
    rw [P.mkAssign_sel, P'.mkAssign_sel]
    exact (congrArg (P.K (.sel s) · (P.zeroS s)) (hpull (.inr s)).symm).trans
      (CausalParam.ofKernelsK_sel (fun a pa' ↦ P.visFun a (pullPa (.inl a) pa'))
        margK' selK' s' (fun u' ↦ P'.mkAssign xSharp yM P'.zeroS u'.1) (P'.zeroS s')).symm

private theorem obsAndDoDominates_quotSelDAG {V : Type u} [Fintype V] (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) (rS : D.S → D.S → Prop)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoDominates D (quotSelDAG D rS) α := by
  classical
  let G' := (quotSelDAG D rS).toCausalGraph; let π : D.S → G'.S := Quot.mk rS
  refine obsAndDoDominates_of_forall_param fun P _ ↦ ?_
  let αM' : G'.M → Type (max u v) := fun m ↦ P.αM m
  let αS' : G'.S → Type (max u v) := fun q ↦ ∀ s : {s : D.S // π s = q}, P.αS s.1
  let zeroS' : ∀ q : G'.S, αS' q := fun _ s ↦ P.zeroS s.1
  let pullVisPa : ∀ (a : V) (pa' : ∀ u' : G'.graph.inNeighborSet (.vis a),
      causalSpaceFamily α αM' αS' u'.1) (u : D.graph.inNeighborSet (.vis a)), P.vertexSpace u.1
    | _, pa', ⟨.vis b, hu⟩ => pa' ⟨.vis b, hu⟩ | _, pa', ⟨.marg m, hu⟩ => pa' ⟨.marg m, hu⟩
    | _, _, ⟨.sel _, hu⟩ => elimSelIn hET hu
  let pullSelPa : ∀ {q : G'.S} (s : {s : D.S // π s = q}) (pa' : ∀ u' : G'.graph.inNeighborSet
      (.sel q), causalSpaceFamily α αM' αS' u'.1) (u : D.graph.inNeighborSet (.sel s.1)),
      P.vertexSpace u.1
    | _, s, pa', ⟨.vis b, hu⟩ => pa' ⟨.vis b,
        Digraph.mem_inNeighborSet_iff.mpr ⟨s.1, s.2, Digraph.mem_inNeighborSet_iff.mp hu⟩⟩
    | _, s, pa', ⟨.marg m, hu⟩ => pa' ⟨.marg m,
        Digraph.mem_inNeighborSet_iff.mpr ⟨s.1, s.2, Digraph.mem_inNeighborSet_iff.mp hu⟩⟩
    | _, _, _, ⟨.sel _, hu⟩ => elimSelIn hET hu
  let margK' (m : G'.M) (_ : ∀ u' : G'.graph.inNeighborSet (.marg m),
      causalSpaceFamily α αM' αS' u'.1) : αM' m → ℝ := P.K (.marg m) (emptyMargPa hET m)
  let selK' (q : G'.S) (pa' : ∀ u' : G'.graph.inNeighborSet (.sel q),
      causalSpaceFamily α αM' αS' u'.1) (x : αS' q) : ℝ :=
    ∏ s : {s : D.S // π s = q}, P.K (.sel s.1) (pullSelPa s pa') (x s)
  let P' : CausalParam G' α := @CausalParam.ofKernels V G' α _ αM' P.instFintypeαM P.instNonemptyαM
    αS' (fun _ ↦ inferInstance) zeroS' (fun a pa' ↦ P.visFun a (pullVisPa a pa')) margK' selK'
    (fun m _ ↦ P.isCPT (.marg m) (emptyMargPa hET m)) (fun q pa' ↦ isProbDist_pi_prod
      (fun s : {s : D.S // π s = q} ↦ P.K (.sel s.1) (pullSelPa s pa'))
      (fun s : {s : D.S // π s = q} ↦ P.isCPT (.sel s.1) (pullSelPa s pa')))
  refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' zero_lt_one fun Q _ xSharp xFlat ↦ ?_⟩
  rw [one_mul, smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
  let eM : (∀ m : G'.M, P'.αM m) ≃ (∀ m : D.M, P.αM m) :=
    { toFun := fun x m ↦ x m, invFun := fun x m ↦ x m
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv eM (fun xM ↦ smiFullJoint P Q xSharp xFlat (eM xM) P.zeroS)
    (fun xM ↦ smiFullJoint P Q xSharp xFlat xM P.zeroS) fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun xM _ ↦ ?_
  have hmEq (m : D.M) : P.mkAssign xSharp (eM xM) P.zeroS (.marg m) =
      P'.mkAssign xSharp xM P'.zeroS (.marg (m : G'.M)) := by
    let m' : G'.M := m
    change P.mkAssign xSharp (eM xM) P.zeroS (.marg m) = P'.mkAssign xSharp xM P'.zeroS (.marg m')
    rw [P.mkAssign_marg, P'.mkAssign_marg]; rfl
  refine (smiFullJoint_smul_of_factors P P' Q xSharp xFlat (eM xM) xM 1 ?_ ?_ ?_).trans (one_mul _)
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [P.mkAssign_vis, P'.mkAssign_vis, P.K_vis_apply]
    change indEq _ _ = CausalParam.ofKernelsK _ _ _ (.vis a) _ _
    rw [CausalParam.ofKernelsK_vis]; congr 2; funext ⟨u, hu⟩; cases u with
    | vis _ => dsimp only [pullVisPa]; rw [P.mkAssign_vis, P'.mkAssign_vis]
    | marg m => exact hmEq m | sel _ => exact elimSelIn hET hu
  · rw [one_mul]; refine Fintype.prod_equiv (Equiv.refl D.M) _ _ fun m ↦ ?_
    let m' : G'.M := m
    change P.K (.marg m) _ (P.mkAssign xFlat (eM xM) P.zeroS (.marg m)) =
      P'.K (.marg m') _ (P'.mkAssign xFlat xM P'.zeroS (.marg m'))
    rw [P.mkAssign_marg, P'.mkAssign_marg]
    exact (congrArg (P.K (.marg m) · (xM m')) (emptyMargPa_eq hET m _ _)).trans
      (CausalParam.ofKernelsK_marg (fun a pa' ↦ P.visFun a (pullVisPa a pa'))
        margK' selK' m' _ (xM m')).symm
  · have hRHS : (∏ q : G'.S, P'.K (.sel q) (fun u' ↦ P'.mkAssign xSharp xM P'.zeroS u'.1)
          (P'.mkAssign xFlat xM P'.zeroS (.sel q))) =
        ∏ p : (Σ q : G'.S, {s : D.S // π s = q}),
          P.K (.sel p.2.1) (pullSelPa p.2 (fun u' ↦ P'.mkAssign xSharp xM P'.zeroS u'.1))
            (P.zeroS p.2.1) := by
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [P'.mkAssign_sel]; exact CausalParam.ofKernelsK_sel _ _ _ q _ _
    rw [hRHS]; symm; refine Fintype.prod_equiv (Equiv.sigmaFiberEquiv π) _ _ fun ⟨q, ⟨m, hm⟩⟩ ↦ ?_
    subst hm; rw [P.mkAssign_sel]; congr 1; funext ⟨u, hu⟩; cases u with
    | vis _ => dsimp only [pullSelPa]; rw [P.mkAssign_vis, P'.mkAssign_vis]
    | marg k => exact (hmEq k).symm | sel _ => exact elimSelIn hET hu

/-! ### Section 4.2, Part (a): Merging marginalized vertices (`mergeMAt` and `mergeM`) -/

/-- Merging two marginalized vertices `m₁, m₂` sharing a common selected child (`SharesSelChild`)
in an `IsExogTerm` causal DAG preserves Observe&Do interventional equivalence
(`prop_merging`a, `le:merging-endovars-projection`). -/
theorem obsAndDoEquiv_mergeMAt {V : Type u} [Fintype V] (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) {m₁ m₂ : D.M} (hShare : D.toCausalGraph.SharesSelChild m₁ m₂)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (mergeMAt D m₁ m₂) α := by
  by_cases hm₁₂ : m₁ = m₂
  · subst hm₁₂; exact obsAndDoEquiv_of_nonVisIso
      (nonVisIso_quotMargDAG_of_sub_eq D hET _ fun _ _ h ↦ h.1.trans h.2.symm) α
  classical
  obtain ⟨s₀, hm₁s₀, hm₂s₀⟩ := hShare
  let rM := pairRel m₁ m₂; let G' := (mergeMAt D m₁ m₂).toCausalGraph
  have hET' : G'.IsExogTerm := isExogTerm_quotMargDAG D rM
  let π : D.M → G'.M := Quot.mk rM; let q₀ : G'.M := π m₁
  have hq₂ : π m₂ = q₀ := (Quot.sound ⟨rfl, rfl⟩).symm
  refine obsAndDoEquiv_of_dominates (obsAndDoDominates_quotMargDAG D hET rM α) ?_
  refine obsAndDoDominates_of_forall_param fun P' _ ↦ ?_
  let αM : D.M → Type (max u v) := fun m ↦ P'.αM (π m)
  let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let zeroS : ∀ s : D.S, αS s := fun _ ↦ ULift.up 0
  let instFM : ∀ m, Fintype (αM m) := fun m ↦ P'.instFintypeαM (π m)
  have instNM : ∀ m, Nonempty (αM m) := fun m ↦ P'.instNonemptyαM (π m)
  let toD : V ⊕ D.S → D.Vertex | .inl a => .vis a | .inr s => .sel s
  let toG' : V ⊕ D.S → G'.Vertex | .inl a => .vis a | .inr s => .sel s
  let pushPa (z : V ⊕ D.S)
      (pa : ∀ u : D.graph.inNeighborSet (toD z), causalSpaceFamily α αM αS u.1) :
      ∀ u' : G'.graph.inNeighborSet (toG' z), P'.vertexSpace u'.1
    | ⟨.vis b, hu'⟩ => pa ⟨.vis b, Digraph.mem_inNeighborSet_iff.mpr
        (by cases z <;> exact Digraph.mem_inNeighborSet_iff.mp hu')⟩
    | ⟨.marg _, hu'⟩ =>
        let hex : ∃ m : D.M, π m = _ ∧ D.graph.Adj (.marg m) (toD z) := by
          cases z <;> exact Digraph.mem_inNeighborSet_iff.mp hu'
        Equiv.cast (congrArg P'.αM hex.choose_spec.1)
          (pa ⟨.marg hex.choose, Digraph.mem_inNeighborSet_iff.mpr hex.choose_spec.2⟩)
    | ⟨.sel _, hu'⟩ => elimSelIn hET' hu'
  let margK (m : D.M) (_ : ∀ u : D.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1)
      (x : αM m) : ℝ :=
    if m = m₁ then @unifDist (αM m) (instFM m) x else P'.K (.marg (π m)) (emptyMargPa hET' (π m)) x
  let eqFactorS0 (pa0 : ∀ u : D.graph.inNeighborSet (.sel s₀), causalSpaceFamily α αM αS u.1) :
      ℝ := indEq (pa0 ⟨.marg m₁, Digraph.mem_inNeighborSet_iff.mpr hm₁s₀⟩)
    (Equiv.cast (congrArg P'.αM hq₂) (pa0 ⟨.marg m₂, Digraph.mem_inNeighborSet_iff.mpr hm₂s₀⟩))
  let selK (s : D.S)
      (pa : ∀ u : D.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) : αS s → ℝ :=
    let s' : G'.S := s; let baseP := P'.K (.sel s') (pushPa (.inr s) pa) (P'.zeroS s')
    if hs : s = s₀ then bernoulliULift (baseP * eqFactorS0 (hs ▸ pa)) else bernoulliULift baseP
  let P : CausalParam D.toCausalGraph α := @CausalParam.ofKernels V D.toCausalGraph α _
    αM instFM instNM αS (fun _ ↦ inferInstance) zeroS
    (fun a pa ↦ P'.visFun a (pushPa (.inl a) pa)) margK selK
    (fun m _ ↦ by
      dsimp only [margK]; split_ifs
      · exact @isProbDist_unifDist (αM m) (instFM m) (instNM m)
      · exact P'.isCPT (.marg (π m)) (emptyMargPa hET' (π m)))
    (fun s pa ↦ by
      dsimp only [selK]; split_ifs with hs
      · let s' : G'.S := s; have hpt := P'.isCPT (.sel s') (pushPa (.inr s) pa)
        have h1 : eqFactorS0 (hs ▸ pa) ≤ 1 := by
          dsimp only [eqFactorS0]; rw [indEq_eq_ite]; split_ifs <;> norm_num
        have hle : P'.K (.sel s') (pushPa (.inr s) pa) (P'.zeroS s') ≤ 1 := hpt.sum_eq_one ▸
          Finset.single_le_sum (fun y _ ↦ hpt.nonneg y) (Finset.mem_univ _)
        exact isProbDist_bernoulliULift (mul_nonneg (hpt.nonneg _) (indEq_nonneg _ _))
          ((mul_le_of_le_one_right (hpt.nonneg _) h1).trans hle)
      · exact isProbDist_bernoulli_cpt P' (s : G'.S) _)
  refine ⟨P, (smiPairs_eq_of_smiJointWeight_smul P P'
    (inv_pos.mpr (Nat.cast_pos.mpr (@Fintype.card_pos (P'.αM q₀) _ _)))
    fun Q _ xSharp xFlat ↦ ?_).symm⟩
  rw [smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype, Finset.mul_sum]
  let eQ : {m : D.M // m ≠ m₁} ≃ G'.M := pairQuotEquivNeFirst hm₁₂
  let eRest : (∀ q : G'.M, P'.αM q) ≃ (∀ m : {m : D.M // m ≠ m₁}, αM m.1) :=
    (Equiv.piCongrLeft P'.αM eQ).symm
  let eM : (∀ q : G'.M, P'.αM q) × P'.αM q₀ ≃ (∀ m : D.M, P.αM m) :=
    ((Equiv.prodCongr eRest (Equiv.refl (αM m₁))).trans (Equiv.prodComm _ _)).trans
      (Equiv.piSplitAt m₁ αM).symm
  have heM_m₁ (xM' : ∀ q : G'.M, P'.αM q) (xm₁ : P'.αM q₀) : eM (xM', xm₁) m₁ = xm₁ := by
    dsimp [eM, Equiv.piSplitAt]; simp
  have heM_ne (xM' : ∀ q : G'.M, P'.αM q) (xm₁ : P'.αM q₀) {m : D.M} (hm : m ≠ m₁) :
      eM (xM', xm₁) m = xM' (π m) := by
    dsimp only [eM, Equiv.piSplitAt]
    have hs : (Equiv.piSplitAt m₁ αM).symm (xm₁, eRest xM') m = eRest xM' ⟨m, hm⟩ := by
      simp [Equiv.piSplitAt, hm]
    exact hs.trans (Equiv.piCongrLeft_symm_apply _ eQ xM' ⟨m, hm⟩)
  have heM_diag (xM' : ∀ q : G'.M, P'.αM q) (m : D.M) : eM (xM', xM' q₀) m = xM' (π m) :=
    if hm : m = m₁ then by subst hm; exact heM_m₁ xM' (xM' q₀) else heM_ne xM' (xM' q₀) hm
  have hKs {xM : ∀ m, P.αM m} {s : D.S} :
      P.K (.sel s) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
          (P.mkAssign xFlat xM P.zeroS (.sel s)) =
        selK s (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (ULift.up 0) := by
    rw [P.mkAssign_sel, CausalParam.ofKernels_zeroS]
    change CausalParam.ofKernelsK _ _ _ (.sel s) _ _ = _; exact CausalParam.ofKernelsK_sel ..
  have hKm {xM : ∀ m, P.αM m} {m : D.M} :
      P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
          (P.mkAssign xFlat xM P.zeroS (.marg m)) =
        margK m (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (xM m) := by
    rw [P.mkAssign_marg]; change CausalParam.ofKernelsK _ _ _ (.marg m) _ _ = _
    exact CausalParam.ofKernelsK_marg ..
  rw [← Fintype.sum_equiv eM (fun p ↦ smiFullJoint P Q xSharp xFlat (eM p) P.zeroS)
    (fun xM ↦ smiFullJoint P Q xSharp xFlat xM P.zeroS) fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xM' _ ↦ ?_
  have hcast : ∀ {a b : G'.M} (h : a = b) (x : P'.αM a),
      x = xM' a → Equiv.cast (congrArg P'.αM h) x = xM' b := by rintro a _ rfl _ rfl; rfl
  have hm2Cast (xm₁ : P'.αM q₀) : Equiv.cast (congrArg P'.αM hq₂)
      (P.mkAssign xSharp (eM (xM', xm₁)) P.zeroS (.marg m₂)) = xM' q₀ :=
    hcast hq₂ _ ((P.mkAssign_marg xSharp _ P.zeroS m₂).trans (heM_ne xM' xm₁ (Ne.symm hm₁₂)))
  rw [Finset.sum_eq_single (xM' q₀)]
  · let xM₀ := eM (xM', xM' q₀)
    have hpush (z : V ⊕ D.S) : pushPa z (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1) =
        fun u' : G'.graph.inNeighborSet (toG' z) ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1 := by
      funext ⟨u', hu'⟩; cases u' with
      | vis _ => dsimp only [pushPa]; rw [P.mkAssign_vis, P'.mkAssign_vis]
      | marg q =>
        dsimp only [pushPa]
        let hex : ∃ m : D.M, π m = q ∧ D.graph.Adj (.marg m) (toD z) := by
          cases z <;> exact Digraph.mem_inNeighborSet_iff.mp hu'
        have h1 := (P.mkAssign_marg xSharp xM₀ P.zeroS _).trans (heM_diag xM' hex.choose)
        exact (hcast hex.choose_spec.1 _ h1).trans (P'.mkAssign_marg xSharp xM' P'.zeroS q).symm
      | sel _ => exact elimSelIn hET' hu'
    refine smiFullJoint_smul_of_factors P P' Q xSharp xFlat xM₀ xM' _ ?_ ?_ ?_
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [P.mkAssign_vis, P'.mkAssign_vis, P'.K_vis_apply]
      change CausalParam.ofKernelsK _ _ _ (.vis a) _ _ = _
      rw [CausalParam.ofKernelsK_vis, hpush (.inl a)]
    · rw [Fintype.prod_eq_mul_prod_subtype_ne _ m₁]; refine congrArg₂ (· * ·) ?_ ?_
      · rw [hKm]; dsimp only [margK]; simp only [↓reduceIte, unifDist_apply]; rfl
      · refine Fintype.prod_equiv eQ _ _ fun ⟨m, hm⟩ ↦ ?_
        rw [hKm, P'.mkAssign_marg]; dsimp only [margK, eQ, pairQuotEquivNeFirst, xM₀]
        simp only [hm, ↓reduceIte, heM_diag]
        exact congrArg (P'.K (.marg (π m)) · _) (emptyMargPa_eq hET' (π m) _ _)
    · refine Fintype.prod_equiv (Equiv.refl D.S) _ _ fun s ↦ ?_
      let s' : G'.S := s
      change P.K (.sel s) _ (P.mkAssign xFlat xM₀ P.zeroS (.sel s)) =
        P'.K (.sel s') _ (P'.mkAssign xFlat xM' P'.zeroS (.sel s'))
      rw [hKs, P'.mkAssign_sel]; dsimp only [selK]; split_ifs with hs
      · subst hs; rw [bernoulliULift_zero, hpush (.inr s)]; dsimp only [eqFactorS0]
        rw [hm2Cast (xM' q₀), P.mkAssign_marg, show xM₀ m₁ = xM' q₀ from heM_m₁ xM' (xM' q₀),
          indEq_self, mul_one]; rfl
      · rw [bernoulliULift_zero, hpush (.inr s)]; rfl
  · intro xm₁ _ hne_xm
    refine smiFullJoint_eq_zero_of_factor P Q xSharp xFlat _ (.sel s₀) ?_
    rw [hKs]; dsimp only [selK, eqFactorS0]; simp only [↓reduceDIte, bernoulliULift_zero]
    rw [hm2Cast xm₁, P.mkAssign_marg, heM_m₁, indEq_of_ne hne_xm, mul_zero]
  · exact fun habs ↦ (habs (Finset.mem_univ (xM' q₀))).elim

private noncomputable def nonVisIso_mergeM_mergeMAt {V : Type u} (D : CausalDAG V) {m₁ m₂ : D.M}
    (hShare : D.toCausalGraph.SharesSelChild m₁ m₂) :
    (mergeM (mergeMAt D m₁ m₂)).toCausalGraph.NonVisIso (mergeM D).toCausalGraph :=
  let D₁ := mergeMAt D m₁ m₂; let π₁ : D.M → D₁.M := Quot.mk (pairRel m₁ m₂)
  let πD : D.M → (mergeM D).M := Quot.mk D.toCausalGraph.SharesSelChild
  let π₂ : D₁.M → (mergeM D₁).M := Quot.mk D₁.toCausalGraph.SharesSelChild
  let eM : (mergeM D₁).M ≃ (mergeM D).M :=
    { toFun := Quot.lift (Quot.lift πD fun a b ⟨ha, hb⟩ ↦ ha ▸ hb ▸ Quot.sound hShare)
        fun _ _ ⟨s, ⟨a, haq, has⟩, ⟨b, hbq, hbs⟩⟩ ↦ by
          subst haq; subst hbq; exact Quot.sound ⟨s, has, hbs⟩
      invFun := Quot.lift (fun m ↦ π₂ (π₁ m)) fun a b ⟨s, has, hbs⟩ ↦
        Quot.sound ⟨s, ⟨a, rfl, has⟩, ⟨b, rfl, hbs⟩⟩
      left_inv := Quot.ind (Quot.ind fun _ ↦ rfl), right_inv := Quot.ind fun _ ↦ rfl }
  { equivM := eM, equivS := Equiv.refl D.S
    adj_iff := fun u w ↦ by
      cases u <;> cases w <;> first | exact Iff.rfl |
        exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨π₁ m, eM.injective hm, m, rfl, h⟩,
          fun ⟨_, hq, m, hmq, h⟩ ↦ ⟨m, by subst hmq; exact congrArg eM hq, h⟩⟩ }

/-- Global `mergeM` transformation preserves Observe&Do interventional equivalence on any
`IsExogTerm` causal DAG (`prop_merging`a). -/
theorem obsAndDoEquiv_mergeM {V : Type u} [Fintype V] (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (mergeM D) α := by
  classical
  suffices ∀ n : ℕ, ∀ E : CausalDAG V, E.toCausalGraph.IsExogTerm → Fintype.card E.M = n →
      ObsAndDoEquiv E (mergeM E) α from this (Fintype.card D.M) D hET rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro E hETE hcard
  by_cases hex : ∃ m₁ m₂ : E.M, m₁ ≠ m₂ ∧ E.toCausalGraph.SharesSelChild m₁ m₂
  · obtain ⟨m₁, m₂, hm₁₂, hShare⟩ := hex
    exact ((obsAndDoEquiv_mergeMAt E hETE hShare α).trans
      (ih _ (hcard ▸ @card_pairQuot_lt E.M E.instFintypeM _ _ (mergeMAt E m₁ m₂).instFintypeM hm₁₂)
        (mergeMAt E m₁ m₂) (isExogTerm_quotMargDAG E _) rfl)).trans
      (obsAndDoEquiv_of_nonVisIso (nonVisIso_mergeM_mergeMAt E hShare) α)
  · push Not at hex; exact obsAndDoEquiv_of_nonVisIso (nonVisIso_quotMargDAG_of_sub_eq E hETE _
      fun m₁ m₂ hS ↦ by_contra fun hne ↦ hex m₁ m₂ hne hS) α

/-! ### Section 4.2, Part (b): Merging selected vertices (`mergeSAt` and `mergeS`) -/

/-- Merging two selected vertices `s₁, s₂` sharing a common marginalized parent (`SharesMargParent`)
in an `IsExogTerm` causal DAG preserves Observe&Do interventional equivalence
(`prop_merging`b, `le:merging-selected-projection`). -/
theorem obsAndDoEquiv_mergeSAt {V : Type u} [Fintype V] (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) {s₁ s₂ : D.S}
    (hShare : D.toCausalGraph.SharesMargParent s₁ s₂) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (mergeSAt D s₁ s₂) α := by
  by_cases hs₁₂ : s₁ = s₂
  · subst hs₁₂; exact obsAndDoEquiv_of_nonVisIso
      (nonVisIso_quotSelDAG_of_sub_eq D hET _ fun _ _ h ↦ h.1.trans h.2.symm) α
  classical
  obtain ⟨m₀, hm₀s₁, hm₀s₂⟩ := hShare
  let rS := pairRel s₁ s₂; let G' := (mergeSAt D s₁ s₂).toCausalGraph
  have hET' : G'.IsExogTerm := isExogTerm_quotSelDAG D rS
  let π : D.S → G'.S := Quot.mk rS; let q₀ : G'.S := π s₁
  have hq₂ : π s₂ = q₀ := (Quot.sound ⟨rfl, rfl⟩).symm
  refine obsAndDoEquiv_of_dominates (obsAndDoDominates_quotSelDAG D hET rS α) ?_
  refine obsAndDoDominates_of_forall_param fun P' hne ↦ ?_
  have hneVis : ∀ a : V, Nonempty (α a) := by
    obtain ⟨⟨Q, _⟩, hQ⟩ := hne
    exact fun a ↦ ⟨(isProbMass_iff_isProbDist.mp (mem_smiPairs_iff.mp hQ).1).nonempty.some a⟩
  let baseSpace : D.Vertex → Type (max u v)
    | .vis a => ULift.{u} (α a) | .marg m => P'.αM m | .sel _ => PUnit.{max u v + 1}
  let instFB : ∀ z : D.Vertex, Fintype (baseSpace z)
    | .vis a => inferInstanceAs (Fintype (ULift.{u} (α a)))
    | .marg m => P'.instFintypeαM m | .sel _ => inferInstanceAs (Fintype PUnit)
  have instNB : ∀ z : D.Vertex, Nonempty (baseSpace z) := fun z ↦ by
    cases z with
    | vis a => exact ⟨⟨(hneVis a).some⟩⟩
    | marg m => exact P'.instNonemptyαM m | sel _ => exact ⟨PUnit.unit⟩
  let Pa1 : Type (max u v) := ∀ u : D.graph.inNeighborSet (.sel s₁), baseSpace u.1
  let instFPa1 : Fintype Pa1 := @Pi.instFintype _ _ _ _ fun u ↦ instFB u.1
  have instNPa1 : Nonempty Pa1 := ⟨fun u ↦ (instNB u.1).some⟩
  let d₀ : Pa1 := instNPa1.some
  let αM : D.M → Type (max u v) := fun m ↦ P'.αM m × Pa1
  let αS : D.S → Type (max u v) := fun _ ↦ ULift.{max u v} (Fin 2)
  let zeroS : ∀ s : D.S, αS s := fun _ ↦ ULift.up 0
  let instFM : ∀ m, Fintype (αM m) := fun m ↦ @instFintypeProd _ _ (P'.instFintypeαM m) instFPa1
  have instNM : ∀ m, Nonempty (αM m) := fun m ↦ @instNonemptyProd _ _ (P'.instNonemptyαM m) instNPa1
  let projBase : ∀ z : D.Vertex, causalSpaceFamily α αM αS z → baseSpace z
    | .vis _, x => x | .marg _, x => x.1 | .sel _, _ => PUnit.unit
  let pushVisPa : ∀ (a : V) (pa : ∀ u : D.graph.inNeighborSet (.vis a),
      causalSpaceFamily α αM αS u.1) (u' : G'.graph.inNeighborSet (.vis a)), P'.vertexSpace u'.1
    | _, pa, ⟨.vis b, hu'⟩ => pa ⟨.vis b, hu'⟩ | _, pa, ⟨.marg m, hu'⟩ => (pa ⟨.marg m, hu'⟩).1
    | _, _, ⟨.sel _, hu'⟩ => elimSelIn hET' hu'
  let selProb1 (pa1 : ∀ u : D.graph.inNeighborSet (.sel s₁), causalSpaceFamily α αM αS u.1) : ℝ :=
    indEq (pa1 ⟨.marg m₀, Digraph.mem_inNeighborSet_iff.mpr hm₀s₁⟩).2 (fun u ↦ projBase u.1 (pa1 u))
  have adj_s1 {z : D.Vertex} (hex : ∃ s', π s' = q₀ ∧ D.graph.Adj z (.sel s'))
      (hnot2 : ¬ D.graph.Adj z (.sel s₂)) : D.graph.Adj z (.sel s₁) := by
    obtain ⟨s', hs', hadj⟩ := hex
    rcases quot_mk_pairRel_eq_iff.mp hs' with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [hadj, hadj, (hnot2 hadj).elim]
  have adj_other {s : D.S} (hs₁ : s ≠ s₁) (hs₂ : s ≠ s₂) {z : D.Vertex}
      (hex : ∃ s', π s' = π s ∧ D.graph.Adj z (.sel s')) : D.graph.Adj z (.sel s) := by
    obtain ⟨_, hs', hadj⟩ := hex
    rcases quot_mk_pairRel_eq_iff.mp hs' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [hadj, (hs₂ rfl).elim, (hs₁ rfl).elim]
  let pushPaQ0 (pa2 : ∀ u : D.graph.inNeighborSet (.sel s₂), causalSpaceFamily α αM αS u.1) :
      ∀ u' : G'.graph.inNeighborSet (.sel q₀), P'.vertexSpace u'.1 := fun ⟨u', hu'⟩ ↦
    let g₁ : Pa1 := (pa2 ⟨.marg m₀, Digraph.mem_inNeighborSet_iff.mpr hm₀s₂⟩).2
    match u', hu' with
    | .vis a, hu' => if ha₂ : D.graph.Adj (.vis a) (.sel s₂) then
        pa2 ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr ha₂⟩
      else g₁ ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr
        (adj_s1 (Digraph.mem_inNeighborSet_iff.mp hu') ha₂)⟩
    | .marg m, hu' => if hm₂ : D.graph.Adj (.marg m) (.sel s₂) then
        (pa2 ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr hm₂⟩).1
      else g₁ ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr
        (adj_s1 (Digraph.mem_inNeighborSet_iff.mp hu') hm₂)⟩
    | .sel _, hu' => elimSelIn hET' hu'
  let pushPaOther {s : D.S} (hs₁ : s ≠ s₁) (hs₂ : s ≠ s₂)
      (pa : ∀ u : D.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) :
      ∀ u' : G'.graph.inNeighborSet (.sel (π s)), P'.vertexSpace u'.1
    | ⟨.vis a, hu'⟩ => pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr
        (adj_other hs₁ hs₂ (Digraph.mem_inNeighborSet_iff.mp hu'))⟩
    | ⟨.marg m, hu'⟩ => (pa ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr
        (adj_other hs₁ hs₂ (Digraph.mem_inNeighborSet_iff.mp hu'))⟩).1
    | ⟨.sel _, hu'⟩ => elimSelIn hET' hu'
  let margK (m : D.M) (_ : ∀ u : D.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1)
      (x : αM m) : ℝ :=
    P'.K (.marg (m : G'.M)) (emptyMargPa hET' m) x.1 *
      if m = m₀ then @unifDist Pa1 instFPa1 x.2 else indEq x.2 d₀
  let selK (s : D.S)
      (pa : ∀ u : D.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) : αS s → ℝ :=
    if hs₁ : s = s₁ then bernoulliULift (selProb1 (hs₁ ▸ pa))
    else if hs₂ : s = s₂ then bernoulliULift (P'.K (.sel q₀) (pushPaQ0 (hs₂ ▸ pa)) (P'.zeroS q₀))
    else bernoulliULift (P'.K (.sel (π s)) (pushPaOther hs₁ hs₂ pa) (P'.zeroS (π s)))
  let P : CausalParam D.toCausalGraph α := @CausalParam.ofKernels V D.toCausalGraph α _
    αM instFM instNM αS (fun _ ↦ inferInstance) zeroS
    (fun a pa ↦ P'.visFun a (pushVisPa a pa)) margK selK
    (fun m _ ↦ by
      let _ : Fintype (P'.αM m) := P'.instFintypeαM m; let _ : Fintype Pa1 := instFPa1
      dsimp only [margK]; split_ifs
      · exact @isProbDist_prod (P'.αM m) Pa1 _ _ _ _
          (P'.isCPT (.marg (m : G'.M)) _) (@isProbDist_unifDist Pa1 instFPa1 instNPa1)
      · simp only [indEq_eq_ite]; exact @isProbDist_prod (P'.αM m) Pa1 _ _ _ _
          (P'.isCPT (.marg (m : G'.M)) _) (@isProbDist_ite_eq Pa1 instFPa1 _ d₀))
    (fun s pa ↦ by
      dsimp only [selK]; split_ifs with hs₁ hs₂
      · have h1 : selProb1 (hs₁ ▸ pa) ≤ 1 := by
          dsimp only [selProb1]; rw [indEq_eq_ite]; split_ifs <;> norm_num
        exact isProbDist_bernoulliULift (indEq_nonneg _ _) h1
      · exact isProbDist_bernoulli_cpt P' q₀ _
      · exact isProbDist_bernoulli_cpt P' (π s) _)
  refine ⟨P, (smiPairs_eq_of_smiJointWeight_smul P P'
    (inv_pos.mpr (Nat.cast_pos.mpr (@Fintype.card_pos Pa1 instFPa1 instNPa1)))
    fun Q _ xSharp xFlat ↦ ?_).symm⟩
  rw [smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype, Finset.mul_sum]
  let instFPiG : Fintype (D.M → Pa1) := @Pi.instFintype _ _ _ _ fun _ ↦ instFPa1
  let ePair : ((∀ m : G'.M, P'.αM m) × (D.M → Pa1)) ≃ (∀ m : D.M, P.αM m) :=
    { toFun := fun p m ↦ (p.1 m, p.2 m), invFun := fun y ↦ (fun m ↦ (y m).1, fun m ↦ (y m).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv ePair (fun p ↦ smiFullJoint P Q xSharp xFlat (ePair p) P.zeroS)
    (fun xM ↦ smiFullJoint P Q xSharp xFlat xM P.zeroS) fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xM' _ ↦ ?_
  let act₁ : Pa1 := fun ⟨u, _⟩ ↦ match u with
    | .vis a => ULift.up (xSharp a) | .marg m => xM' m | .sel _ => PUnit.unit
  let g₀ : D.M → Pa1 := fun m ↦ if m = m₀ then act₁ else d₀
  have hprojAct (g : D.M → Pa1) : (fun u : D.graph.inNeighborSet (.sel s₁) ↦
      projBase u.1 (P.mkAssign xSharp (ePair (xM', g)) P.zeroS u.1)) = act₁ := by
    funext ⟨u, _⟩; cases u with
    | vis _ => dsimp only [projBase, act₁]; rw [P.mkAssign_vis]
    | marg _ => dsimp only [projBase, act₁]; rw [P.mkAssign_marg]; rfl
    | sel _ => rfl
  have hKs {xM : ∀ m, P.αM m} {s : D.S} :
      P.K (.sel s) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
          (P.mkAssign xFlat xM P.zeroS (.sel s)) =
        selK s (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (ULift.up 0) := by
    rw [P.mkAssign_sel, CausalParam.ofKernels_zeroS]
    change CausalParam.ofKernelsK _ _ _ (.sel s) _ _ = _; exact CausalParam.ofKernelsK_sel ..
  have hKm {xM : ∀ m, P.αM m} {m : D.M} :
      P.K (.marg m) (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1)
          (P.mkAssign xFlat xM P.zeroS (.marg m)) =
        margK m (fun u ↦ P.mkAssign xSharp xM P.zeroS u.1) (xM m) := by
    rw [P.mkAssign_marg]; change CausalParam.ofKernelsK _ _ _ (.marg m) _ _ = _
    exact CausalParam.ofKernelsK_marg ..
  rw [Finset.sum_eq_single g₀]
  · let xM₀ := ePair (xM', g₀)
    have hm_fst (m : D.M) : (P.mkAssign xSharp xM₀ P.zeroS (.marg m)).1 =
        P'.mkAssign xSharp xM' P'.zeroS (.marg (m : G'.M)) := by
      let m' : G'.M := m; change (P.mkAssign xSharp xM₀ P.zeroS (.marg m)).1 =
        P'.mkAssign xSharp xM' P'.zeroS (.marg m')
      rw [P.mkAssign_marg, P'.mkAssign_marg]; rfl
    refine smiFullJoint_smul_of_factors P P' Q xSharp xFlat xM₀ xM' _ ?_ ?_ ?_
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [P.mkAssign_vis, P'.mkAssign_vis, P'.K_vis_apply]
      change CausalParam.ofKernelsK _ _ _ (.vis a) _ _ = _
      rw [CausalParam.ofKernelsK_vis]; congr 2; funext ⟨u', hu'⟩; cases u' with
      | vis _ => dsimp only [pushVisPa]; rw [P.mkAssign_vis, P'.mkAssign_vis]
      | marg m => exact hm_fst m | sel _ => exact elimSelIn hET' hu'
    · rw [Fintype.prod_eq_mul_prod_subtype_ne _ m₀,
        Fintype.prod_eq_mul_prod_subtype_ne (fun m : G'.M ↦ P'.K (.marg m)
          (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1)
          (P'.mkAssign xFlat xM' P'.zeroS (.marg m))) m₀, ← mul_assoc]
      refine congrArg₂ (· * ·) ?_ ?_
      · let m₀' : G'.M := m₀
        change P.K (.marg m₀) _ (P.mkAssign xFlat xM₀ P.zeroS (.marg m₀)) =
          (@Fintype.card Pa1 instFPa1 : ℝ)⁻¹ *
            P'.K (.marg m₀') _ (P'.mkAssign xFlat xM' P'.zeroS (.marg m₀'))
        rw [hKm, P'.mkAssign_marg]; have hx : xM₀ m₀ = (xM' m₀', g₀ m₀) := rfl
        rw [hx]; dsimp only [margK, g₀]; simp only [↓reduceIte, unifDist_apply]
        rw [mul_comm]; exact congrArg (_ * P'.K (.marg m₀') · _) (emptyMargPa_eq hET' m₀' _ _)
      · refine Fintype.prod_equiv (Equiv.refl _) _ _ fun ⟨m, hm⟩ ↦ ?_
        let m' : G'.M := m
        change P.K (.marg m) _ (P.mkAssign xFlat xM₀ P.zeroS (.marg m)) =
          P'.K (.marg m') _ (P'.mkAssign xFlat xM' P'.zeroS (.marg m'))
        rw [hKm, P'.mkAssign_marg]; have hx : xM₀ m = (xM' m', g₀ m) := rfl
        rw [hx]; dsimp only [margK, g₀]; simp only [hm, ↓reduceIte, indEq_self, mul_one]
        exact congrArg (P'.K (.marg m') · _) (emptyMargPa_eq hET' m' _ _)
    · rw [Fintype.prod_eq_mul_prod_subtype_ne _ s₁]
      have hAtS₁ : P.K (.sel s₁) (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1)
            (P.mkAssign xFlat xM₀ P.zeroS (.sel s₁)) = 1 := by
        rw [hKs]; dsimp only [selK, selProb1]; simp only [↓reduceDIte, bernoulliULift_zero]
        rw [hprojAct g₀, P.mkAssign_marg]; change indEq (g₀ m₀) act₁ = 1; simp [g₀]
      rw [hAtS₁, one_mul]
      let _ : Fintype G'.S := (mergeSAt D s₁ s₂).instFintypeS
      let eQ : {s : D.S // s ≠ s₁} ≃ G'.S := pairQuotEquivNeFirst hs₁₂
      refine Fintype.prod_equiv eQ _ _ fun ⟨s, hs₁⟩ ↦ ?_
      rw [hKs, P'.mkAssign_sel]; dsimp only [selK, eQ, pairQuotEquivNeFirst]
      simp only [hs₁, ↓reduceDIte]; split_ifs with hs₂
      · subst hs₂; rw [bernoulliULift_zero]
        have hpushQ0 : pushPaQ0 (fun u ↦ P.mkAssign xSharp xM₀ P.zeroS u.1) =
            fun u' : G'.graph.inNeighborSet (.sel q₀) ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1 := by
          funext ⟨u', hu'⟩; cases u' with
          | vis _ =>
            dsimp only [pushPaQ0]; split_ifs
            · rw [P.mkAssign_vis, P'.mkAssign_vis]
            · rw [P.mkAssign_marg, P'.mkAssign_vis]; change (g₀ m₀) _ = _; simp [g₀, act₁]
          | marg m =>
            dsimp only [pushPaQ0]; split_ifs
            · exact hm_fst m
            · rw [P.mkAssign_marg, P'.mkAssign_marg]; change (g₀ m₀) _ = _; simp [g₀, act₁]
          | sel _ => exact elimSelIn hET' hu'
        rw [hpushQ0]
        exact (by rintro a _ rfl; rfl : ∀ {a b : G'.S}, a = b →
          P'.K (.sel a) (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1) (P'.zeroS a) =
            P'.K (.sel b) (fun u' ↦ P'.mkAssign xSharp xM' P'.zeroS u'.1) (P'.zeroS b)) hq₂.symm
      · rw [bernoulliULift_zero]; congr 1; funext ⟨u', hu'⟩; cases u' with
        | vis _ => dsimp only [pushPaOther]; rw [P.mkAssign_vis, P'.mkAssign_vis]
        | marg m => exact hm_fst m
        | sel _ => exact elimSelIn hET' hu'
  · intro g _ hne_g
    by_cases hgm₀ : g m₀ = act₁
    · have hex : ∃ m : D.M, m ≠ m₀ ∧ g m ≠ d₀ := by
        by_contra hall; push Not at hall; apply hne_g; funext m
        if hm : m = m₀ then subst hm; simpa [g₀] using hgm₀ else simpa [g₀, hm] using hall m hm
      obtain ⟨m, hm, hgm⟩ := hex
      refine smiFullJoint_eq_zero_of_factor P Q xSharp xFlat _ (.marg m) ?_
      rw [hKm]; have hx : ePair (xM', g) m = (xM' m, g m) := rfl
      rw [hx]; dsimp only [margK]; simp only [hm, ↓reduceIte, indEq_of_ne hgm, mul_zero]
    · refine smiFullJoint_eq_zero_of_factor P Q xSharp xFlat _ (.sel s₁) ?_
      rw [hKs]; dsimp only [selK, selProb1]; simp only [↓reduceDIte, bernoulliULift_zero]
      rw [hprojAct g, P.mkAssign_marg]; exact indEq_of_ne hgm₀
  · exact fun habs ↦ (habs (@Finset.mem_univ _ instFPiG g₀)).elim

private noncomputable def nonVisIso_mergeS_mergeSAt {V : Type u} (D : CausalDAG V) {s₁ s₂ : D.S}
    (hShare : D.toCausalGraph.SharesMargParent s₁ s₂) :
    (mergeS (mergeSAt D s₁ s₂)).toCausalGraph.NonVisIso (mergeS D).toCausalGraph :=
  let D₁ := mergeSAt D s₁ s₂; let π₁ : D.S → D₁.S := Quot.mk (pairRel s₁ s₂)
  let πD : D.S → (mergeS D).S := Quot.mk D.toCausalGraph.SharesMargParent
  let π₂ : D₁.S → (mergeS D₁).S := Quot.mk D₁.toCausalGraph.SharesMargParent
  let eS : (mergeS D₁).S ≃ (mergeS D).S :=
    { toFun := Quot.lift (Quot.lift πD fun a b ⟨ha, hb⟩ ↦ ha ▸ hb ▸ Quot.sound hShare)
        fun _ _ ⟨m, ⟨a, har, hma⟩, ⟨b, hbr, hmb⟩⟩ ↦ by
          subst har; subst hbr; exact Quot.sound ⟨m, hma, hmb⟩
      invFun := Quot.lift (fun s ↦ π₂ (π₁ s)) fun a b ⟨m, hma, hmb⟩ ↦
        Quot.sound ⟨m, ⟨a, rfl, hma⟩, ⟨b, rfl, hmb⟩⟩
      left_inv := Quot.ind (Quot.ind fun _ ↦ rfl), right_inv := Quot.ind fun _ ↦ rfl }
  { equivM := Equiv.refl D.M, equivS := eS
    adj_iff := fun u w ↦ by
      cases u <;> cases w <;> first | exact Iff.rfl |
        exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨π₁ s, eS.injective hs, s, rfl, h⟩,
          fun ⟨_, hr, s, hsr, h⟩ ↦ ⟨s, by subst hsr; exact congrArg eS hr, h⟩⟩ }

/-- Global `mergeS` transformation preserves Observe&Do interventional equivalence on any
`IsExogTerm` causal DAG (`prop_merging`b). -/
theorem obsAndDoEquiv_mergeS {V : Type u} [Fintype V] (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (mergeS D) α := by
  classical
  suffices ∀ n : ℕ, ∀ E : CausalDAG V, E.toCausalGraph.IsExogTerm → Fintype.card E.S = n →
      ObsAndDoEquiv E (mergeS E) α from this (Fintype.card D.S) D hET rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro E hETE hcard
  by_cases hex : ∃ s₁ s₂ : E.S, s₁ ≠ s₂ ∧ E.toCausalGraph.SharesMargParent s₁ s₂
  · obtain ⟨s₁, s₂, hs₁₂, hShare⟩ := hex
    exact ((obsAndDoEquiv_mergeSAt E hETE hShare α).trans
      (ih _ (hcard ▸ @card_pairQuot_lt E.S E.instFintypeS _ _ (mergeSAt E s₁ s₂).instFintypeS hs₁₂)
        (mergeSAt E s₁ s₂) (isExogTerm_quotSelDAG E _) rfl)).trans
      (obsAndDoEquiv_of_nonVisIso (nonVisIso_mergeS_mergeSAt E hShare) α)
  · push Not at hex; exact obsAndDoEquiv_of_nonVisIso (nonVisIso_quotSelDAG_of_sub_eq E hETE _
      fun s₁ s₂ hS ↦ by_contra fun hne ↦ hex s₁ s₂ hne hS) α

/-! ### Combined `mergeS ∘ mergeM` stage and `CausalGraph.IsMerged` postcondition -/

/-- Combined `mergeS ∘ mergeM` stage preserves Observe&Do interventional equivalence on any
`IsExogTerm` causal DAG (`prop_merging`). -/
theorem obsAndDoEquiv_mergeS_mergeM {V : Type u} [Fintype V] (D : CausalDAG V)
    (hET : D.toCausalGraph.IsExogTerm) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D (mergeS (mergeM D)) α :=
  (obsAndDoEquiv_mergeM D hET α).trans
    (obsAndDoEquiv_mergeS (mergeM D) (isExogTerm_quotMargDAG D _) α)

/-- Applying `mergeS ∘ mergeM` produces a causal DAG satisfying `CausalGraph.IsMerged`. -/
theorem isMerged_mergeS_mergeM {V : Type u} (D : CausalDAG V) :
    (mergeS (mergeM D)).toCausalGraph.IsMerged := by
  let D₁ := mergeM D
  have hM₁ : ∀ q₁ q₂ : D₁.M, D₁.toCausalGraph.SharesSelChild q₁ q₂ → q₁ = q₂ := by
    rintro q₁ q₂ ⟨s, ⟨m₁, rfl, hm₁⟩, ⟨m₂, rfl, hm₂⟩⟩; exact Quot.sound ⟨s, hm₁, hm₂⟩
  have hAdjEq : ∀ {s₁ s₂ : D₁.S}, Quot.mk D₁.toCausalGraph.SharesMargParent s₁ =
      Quot.mk D₁.toCausalGraph.SharesMargParent s₂ →
      ∀ q : D₁.M, D₁.graph.Adj (.marg q) (.sel s₁) ↔ D₁.graph.Adj (.marg q) (.sel s₂) := by
    intro s₁ s₂ hEq q; exact Eq.mp (congrArg
      (Quot.lift (fun s ↦ D₁.graph.Adj (.marg q) (.sel s₁) ↔ D₁.graph.Adj (.marg q) (.sel s))
        fun a b ⟨q₀, ha, hb⟩ ↦ propext ⟨fun h ↦
          ⟨fun hs₁ ↦ hM₁ q q₀ ⟨a, h.mp hs₁, ha⟩ ▸ hb, fun hqb ↦ h.mpr (hM₁ q q₀ ⟨b, hqb, hb⟩ ▸ ha)⟩,
          fun h ↦ ⟨fun hs₁ ↦ hM₁ q q₀ ⟨b, h.mp hs₁, hb⟩ ▸ ha,
           fun hqa ↦ h.mpr (hM₁ q q₀ ⟨a, hqa, ha⟩ ▸ hb)⟩⟩) hEq) Iff.rfl
  refine ⟨isExogTerm_quotSelDAG D₁ _, ?_, ?_⟩
  · rintro q₁ q₂ ⟨r, ⟨s₁, hs₁, hq₁⟩, ⟨s₂, hs₂, hq₂⟩⟩
    exact hM₁ q₁ q₂ ⟨s₂, (hAdjEq (hs₁.trans hs₂.symm) q₁).mp hq₁, hq₂⟩
  · rintro r₁ r₂ ⟨q, ⟨s₁, rfl, hs₁⟩, ⟨s₂, rfl, hs₂⟩⟩; exact Quot.sound ⟨q, hs₁, hs₂⟩

end Papers.arxiv_2509_20433

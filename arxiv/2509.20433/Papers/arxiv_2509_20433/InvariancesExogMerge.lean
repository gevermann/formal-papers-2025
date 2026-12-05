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
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Finset

/-!
# Observe&Do Invariances: Terminalization and Exogenization

This module proves Proposition 1 (`prop_exog_term`) of `arXiv:2509.20433`, showing that
terminalizing selected vertices (`termAt`, `term`) and exogenizing marginalized vertices
(`exogAt`, `exog`) preserve Observe&Do interventional equivalence (`ObsAndDoEquiv`), together with
equivalence-relation properties of `ObsAndDoEquiv` and commutation/absorption identities for
`termAt` and `exogAt`. All proofs rely solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2509.20433».ObsAndDoEquiv.refl`
- `Papers.«arxiv-2509.20433».ObsAndDoEquiv.symm`
- `Papers.«arxiv-2509.20433».ObsAndDoEquiv.trans`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_of_dominates`
- `Papers.«arxiv-2509.20433».termAt_comm`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_termAt`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_term`
- `Papers.«arxiv-2509.20433».exogAt_comm`
- `Papers.«arxiv-2509.20433».exog_exogAt`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_exogAt`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_exog`
- `Papers.«arxiv-2509.20433».obsAndDoEquiv_exog_term`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec:invariances`: Proposition `prop_exog_term`
  (`prop_exogenizing_interv`, `prop_terminalizing`).
- `arXiv:2509.20433`, `supp_arXiv.tex`, Subsection `app_exog_term`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

/-! ### Equivalence properties of `ObsAndDoEquiv` and probability-kernel helpers -/

/-- Reflexivity of `ObsAndDoEquiv`. -/
lemma ObsAndDoEquiv.refl {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : ObsAndDoEquiv D D α :=
  obsAndDoEquiv_iff.mpr rfl

/-- Symmetry of `ObsAndDoEquiv`. -/
lemma ObsAndDoEquiv.symm {V : Type u} [Fintype V] {D₁ D₂ : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] (h : ObsAndDoEquiv D₁ D₂ α) : ObsAndDoEquiv D₂ D₁ α :=
  obsAndDoEquiv_iff.mpr (obsAndDoEquiv_iff.mp h).symm

/-- Transitivity of `ObsAndDoEquiv`. -/
lemma ObsAndDoEquiv.trans {V : Type u} [Fintype V] {D₁ D₂ D₃ : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] (h₁ : ObsAndDoEquiv D₁ D₂ α) (h₂ : ObsAndDoEquiv D₂ D₃ α) :
    ObsAndDoEquiv D₁ D₃ α :=
  obsAndDoEquiv_iff.mpr ((obsAndDoEquiv_iff.mp h₁).trans (obsAndDoEquiv_iff.mp h₂))

/-- Antisymmetry assembling `ObsAndDoEquiv` from two `ObsAndDoDominates` inclusions. -/
lemma obsAndDoEquiv_of_dominates {V : Type u} [Fintype V] {D₁ D₂ : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] (h₁ : ObsAndDoDominates D₁ D₂ α) (h₂ : ObsAndDoDominates D₂ D₁ α) :
    ObsAndDoEquiv D₁ D₂ α :=
  obsAndDoEquiv_iff.mpr (Set.Subset.antisymm (obsAndDoDominates_iff.mp h₁)
    (obsAndDoDominates_iff.mp h₂))

private lemma ofKernels_K {V : Type u} {G : CausalGraph V} {α : V → Type v} [∀ a, Fintype (α a)]
    {αM : G.M → Type (max u v)} [∀ m, Fintype (αM m)] [∀ m, Nonempty (αM m)]
    {αS : G.S → Type (max u v)} [∀ s, Fintype (αS s)] {zeroS visF margK selK hMarg hSel} :
    (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg hSel).K =
      CausalParam.ofKernelsK visF margK selK := rfl

private lemma causalDAG_eq_of_adj {V M S : Type u} [instM : Fintype M] [instS : Fintype S]
    {g₁ g₂ : Digraph (CausalVertex V M S)} {h₁ : g₁.IsAcyclic} {h₂ : g₂.IsAcyclic}
    (hadj : ∀ u w : CausalVertex V M S, g₁.Adj u w ↔ g₂.Adj u w) :
    ({ M := M, S := S, instFintypeM := instM, instFintypeS := instS,
       graph := g₁, acyclic := h₁ } : CausalDAG V) =
    { M := M, S := S, instFintypeM := instM, instFintypeS := instS,
      graph := g₂, acyclic := h₂ } := by
  have hg : g₁ = g₂ := Digraph.ext (funext fun u ↦ funext fun w ↦ propext (hadj u w))
  subst hg; rfl

private lemma nonempty_vis_of_smiPairs_nonempty {V : Type u} [Fintype V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] {P : CausalParam G α}
    (hne : (smiPairs P).Nonempty) : ∀ a : V, Nonempty (α a) := by
  classical
  obtain ⟨⟨Q, _⟩, hQ⟩ := hne
  exact fun a ↦ ⟨(isProbMass_iff_isProbDist.mp (mem_smiPairs_iff.mp hQ).1).nonempty.some a⟩

private lemma indEq_le_one {β : Type*} (x y : β) : indEq x y ≤ 1 := by
  classical rw [indEq_eq_ite]; split_ifs <;> norm_num

private lemma isProbDist_indEq {β : Type*} [Fintype β] (y : β) :
    IsProbDist (fun x ↦ indEq x y) := by
  classical simp_rw [indEq_eq_ite]; exact isProbDist_ite_eq y

private lemma isProbDist_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (k : ∀ i, κ i → ℝ) (hk : ∀ i, IsProbDist (k i)) :
    IsProbDist (fun f : ∀ i, κ i ↦ ∏ i, k i (f i)) := by
  rw [isProbDist_iff]
  refine ⟨fun f ↦ Finset.prod_nonneg fun i _ ↦ (hk i).nonneg (f i), ?_⟩
  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ (hk i).sum_eq_one

private lemma isProbDist_prod_mk {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    {p₁ : α₁ → ℝ} {p₂ : α₂ → ℝ} (h₁ : IsProbDist p₁) (h₂ : IsProbDist p₂) :
    IsProbDist (fun x : α₁ × α₂ ↦ p₁ x.1 * p₂ x.2) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ mul_nonneg (h₁.nonneg x.1) (h₂.nonneg x.2), ?_⟩
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h₁.sum_eq_one, h₂.sum_eq_one, mul_one]

private lemma sum_pi_prod_mul_eval {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    (k : ι → X → ℝ) (hk : ∀ i, IsProbDist (k i)) (i₀ : ι) (G : X → ℝ) :
    (∑ f : ι → X, (∏ i : ι, k i (f i)) * G (f i₀)) = ∑ x : X, k i₀ x * G x := by
  let e : (ι → X) ≃ X × ({i : ι // i ≠ i₀} → X) := Equiv.piSplitAt i₀ (fun _ ↦ X)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm (g : {i : ι // i ≠ i₀} → X) :
      (∏ i : ι, k i (e.symm (x, g) i)) * G (e.symm (x, g) i₀) =
        (k i₀ x * G x) * ∏ j : {i : ι // i ≠ i₀}, k j.1 (g j) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    have h₀ : e.symm (x, g) i₀ = x := by simp [e]
    have hj : ∀ j : {i : ι // i ≠ i₀}, e.symm (x, g) j.1 = g j := fun j ↦ by simp [e, j.2]
    simp_rw [h₀, hj]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum]
  rw [Finset.prod_eq_one fun j _ ↦ (hk j.1).sum_eq_one, mul_one]

private lemma prod_causalVertex {V M S : Type u} [Fintype V] [Fintype M] [Fintype S]
    (f : CausalVertex V M S → ℝ) :
    (∏ w : CausalVertex V M S, f w) =
      (∏ a : V, f (.vis a)) * (∏ m : M, f (.marg m)) * (∏ s : S, f (.sel s)) := by
  let g : V ⊕ M ⊕ S → ℝ
    | .inl a => f (.vis a) | .inr (.inl m) => f (.marg m) | .inr (.inr s) => f (.sel s)
  have hfg : (∏ w, f w) = ∏ w, g (causalVertexEquivSum V M S w) :=
    Finset.prod_congr rfl fun w _ ↦ by cases w <;> simp [g]
  rw [hfg, (causalVertexEquivSum V M S).prod_comp]
  simp only [Fintype.prod_sum_type, mul_assoc]; rfl

private abbrev augSpace {M : Type*} [DecidableEq M] (m₀ : M)
    (β : M → Type w) (δ : Type w) (m : M) : Type w :=
  β m × (if m = m₀ then δ else PUnit.{w + 1})

private instance instFintypeAugSpace {M : Type*} [DecidableEq M] (m₀ : M)
    {β : M → Type w} [∀ m, Fintype (β m)] {δ : Type w} [Fintype δ] (m : M) :
    Fintype (augSpace m₀ β δ m) := by dsimp only [augSpace]; split_ifs <;> infer_instance

private instance instNonemptyAugSpace {M : Type*} [DecidableEq M] (m₀ : M)
    {β : M → Type w} [∀ m, Nonempty (β m)] {δ : Type w} [Nonempty δ] (m : M) :
    Nonempty (augSpace m₀ β δ m) := by dsimp only [augSpace]; split_ifs <;> infer_instance

private def augToPair {M : Type*} [DecidableEq M] (m₀ : M) (β : M → Type w) (δ : Type w) :
    augSpace m₀ β δ m₀ ≃ β m₀ × δ :=
  Equiv.prodCongr (Equiv.refl (β m₀)) (Equiv.cast (by simp))

private def augToOther {M : Type*} [DecidableEq M] {m₀ : M}
    (β : M → Type w) (δ : Type w) {m : M} (hm : m ≠ m₀) : augSpace m₀ β δ m ≃ β m :=
  (Equiv.prodCongr (Equiv.refl (β m))
    (Equiv.cast (by simp [hm]) : (if m = m₀ then δ else PUnit.{w + 1}) ≃ PUnit.{w + 1})).trans
    (Equiv.prodPUnit (β m))

private def equivPiAugSpace {M : Type*} [DecidableEq M] (m₀ : M) (β : M → Type w) (δ : Type w) :
    (∀ m : M, augSpace m₀ β δ m) ≃ (∀ m : M, β m) × δ where
  toFun y := (fun m ↦ (y m).1, Equiv.cast (by simp) (y m₀).2)
  invFun p m := (p.1 m,
    if hm : m = m₀ then Equiv.cast (by simp [hm]) p.2
    else Equiv.cast (by simp [hm]) PUnit.unit)
  left_inv y := by
    funext m; ext
    · rfl
    · by_cases hm : m = m₀
      · subst hm; simp
      · have _ : Subsingleton (if m = m₀ then δ else PUnit.{w + 1}) := by
          simp only [hm, ↓reduceIte]; infer_instance
        exact Subsingleton.elim _ _
  right_inv := fun ⟨_, _⟩ ↦ by
    ext m
    · rfl
    · simp

@[simp]
private lemma augToPair_inv {M : Type*} [DecidableEq M] {m₀ : M}
    {β : M → Type w} {δ : Type w} (x : ∀ m, β m) (d : δ) :
    augToPair m₀ β δ ((equivPiAugSpace m₀ β δ).symm (x, d) m₀) = (x m₀, d) := by
  ext
  · rfl
  · simp [augToPair, equivPiAugSpace]

/-! ### Section 4.1, Part 1: Terminalization (`termAt` and `term`) -/

/-- Terminalizing individual selected vertices commutes. -/
theorem termAt_comm {V : Type u} (D : CausalDAG V) (s₁ s₂ : D.S) :
    termAt (termAt D s₁) s₂ = termAt (termAt D s₂) s₁ :=
  causalDAG_eq_of_adj fun _ _ ↦ ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

private theorem obsAndDoEquiv_of_remove_sel_out {V : Type u} [Fintype V] (D : CausalDAG V)
    (g' : Digraph D.Vertex) (hacyc : g'.IsAcyclic)
    (hsub : ∀ {u w}, g'.Adj u w → D.graph.Adj u w)
    (hkeep : ∀ {u w}, D.graph.Adj u w → (∀ s : D.S, u ≠ .sel s) → g'.Adj u w)
    (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D { M := D.M, S := D.S, graph := g', acyclic := hacyc } α := by
  classical
  let D' : CausalDAG V := { M := D.M, S := D.S, graph := g', acyclic := hacyc }
  let G' : CausalGraph V := { M := D.M, S := D.S, graph := g' }
  refine obsAndDoEquiv_of_dominates (obsAndDoDominates_of_forall_param fun P _ ↦ ?_) ?_
  · let extPa : ∀ (w : D.Vertex) (pa : ∀ u : G'.graph.inNeighborSet w, P.vertexSpace u.1)
        (u : D.graph.inNeighborSet w), P.vertexSpace u.1
      | _, pa, ⟨.vis a, hu⟩ => pa ⟨.vis a, Digraph.mem_inNeighborSet_iff.mpr
          (hkeep (Digraph.mem_inNeighborSet_iff.mp hu) fun _ ↦ by rintro ⟨⟩)⟩
      | _, pa, ⟨.marg m, hu⟩ => pa ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr
          (hkeep (Digraph.mem_inNeighborSet_iff.mp hu) fun _ ↦ by rintro ⟨⟩)⟩
      | _, _, ⟨.sel s', _⟩ => P.zeroS s'
    let P' : CausalParam G' α := CausalParam.ofKernels P.αM P.αS P.zeroS
      (fun a pa ↦ P.visFun a (extPa (.vis a) pa))
      (fun m pa ↦ P.K (.marg m) (extPa (.marg m) pa))
      (fun s' pa ↦ P.K (.sel s') (extPa (.sel s') pa))
      (fun m pa ↦ P.isCPT (.marg m) (extPa (.marg m) pa))
      (fun s' pa ↦ P.isCPT (.sel s') (extPa (.sel s') pa))
    refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' zero_lt_one fun Q _ xSharp xFlat ↦ ?_⟩
    rw [one_mul, smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun xM _ ↦ ?_
    rw [smiFullJoint_def, smiFullJoint_def]; congr 1
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hext : extPa w (fun (u : G'.graph.inNeighborSet w) ↦
        P'.mkAssign xSharp xM P'.zeroS u.1) =
        fun (u : D.graph.inNeighborSet w) ↦ P.mkAssign xSharp xM P.zeroS u.1 := by
      funext ⟨u, _⟩; cases u with
      | vis _ => dsimp only [extPa]; rw [P'.mkAssign_vis, P.mkAssign_vis]
      | marg _ => dsimp only [extPa]; rw [P'.mkAssign_marg, P.mkAssign_marg]
      | sel _ => dsimp only [extPa]; rw [P.mkAssign_sel]
    cases w with
    | vis _ => rw [P'.mkAssign_vis, P.mkAssign_vis, P.K_vis_apply, ofKernels_K,
        CausalParam.ofKernelsK_vis, hext]
    | marg _ => rw [P'.mkAssign_marg, P.mkAssign_marg, ofKernels_K,
        CausalParam.ofKernelsK_marg, hext]
    | sel _ => rw [P'.mkAssign_sel, P.mkAssign_sel, ofKernels_K,
        CausalParam.ofKernelsK_sel, hext]
  · let ι : D'.toCausalGraph.SubgraphEmbedding D.toCausalGraph :=
      { embM := Function.Embedding.refl D.M, embS := Function.Embedding.refl D.S
        map_adj := fun {u w} h ↦ by cases u <;> cases w <;> exact hsub h }
    exact obsAndDoDominates_of_isSubgraph ι α

/-- Removing outgoing edges from a selected vertex `s` preserves Observe&Do equivalence. -/
theorem obsAndDoEquiv_termAt {V : Type u} [Fintype V] (D : CausalDAG V) (s : D.S)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (termAt D s) α :=
  obsAndDoEquiv_of_remove_sel_out D (termAt D s).graph (termAt D s).acyclic
    (fun h ↦ h.1) (fun h hs ↦ ⟨h, hs s⟩) α

/-- Global `term` transformation preserves Observe&Do interventional equivalence. -/
theorem obsAndDoEquiv_term {V : Type u} [Fintype V] (D : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (term D) α :=
  obsAndDoEquiv_of_remove_sel_out D (term D).graph (term D).acyclic
    (fun h ↦ h.1) (fun h hs ↦ ⟨h, hs⟩) α

/-! ### Section 4.1, Part 2: Exogenization (`exogAt` and `exog`) -/

/-- Exogenizing individual marginalized vertices commutes. -/
theorem exogAt_comm {V : Type u} (D : CausalDAG V) (m₁ m₂ : D.M) :
    exogAt (exogAt D m₁) m₂ = exogAt (exogAt D m₂) m₁ := by
  have hstep (a b : D.M) (u w : D.Vertex) (h : (exogAt (exogAt D a) b).graph.Adj u w) :
      (exogAt (exogAt D b) a).graph.Adj u w := by
    by_cases hab : a = b
    · subst hab; exact h
    rcases h with ⟨hwb, ⟨hwa, huw | ⟨hua, haw⟩⟩ |
      ⟨⟨_, hu_b | ⟨hua, hab_e⟩⟩, ⟨hwa, hb_w | ⟨hba_e, haw⟩⟩⟩⟩
    · exact ⟨hwa, Or.inl ⟨hwb, Or.inl huw⟩⟩
    · exact ⟨hwa, Or.inr ⟨⟨fun h ↦ hab (CausalVertex.marg.inj h), Or.inl hua⟩, ⟨hwb, Or.inl haw⟩⟩⟩
    · exact ⟨hwa, Or.inl ⟨hwb, Or.inr ⟨hu_b, hb_w⟩⟩⟩
    · exact ⟨hwa, Or.inr ⟨⟨fun h ↦ hab (CausalVertex.marg.inj h), Or.inr ⟨hu_b, hba_e⟩⟩,
        ⟨hwb, Or.inl haw⟩⟩⟩
    · exact ⟨hwa, Or.inr ⟨⟨fun h ↦ hab (CausalVertex.marg.inj h), Or.inl hua⟩,
        ⟨hwb, Or.inr ⟨hab_e, hb_w⟩⟩⟩⟩
    · exact (D.acyclic.not_transGen_self (.marg a)
        (Relation.TransGen.tail (Relation.TransGen.single hab_e) hba_e)).elim
  exact causalDAG_eq_of_adj fun u w ↦ ⟨hstep m₁ m₂ u w, hstep m₂ m₁ u w⟩

/-- Global `exog` absorbs single-vertex `exogAt`. -/
theorem exog_exogAt {V : Type u} (D : CausalDAG V) (m : D.M) :
    exog (exogAt D m) = exog D := by
  let R : D.M → D.M → Prop := fun a b ↦ D.graph.Adj (.marg a) (.marg b)
  let R₁ : D.M → D.M → Prop := fun a b ↦ (exogAt D m).graph.Adj (.marg a) (.marg b)
  have hprep {u w : D.Vertex} {a : D.M} (hua : (exogAt D m).graph.Adj u (.marg a))
      (haw : (exog (exogAt D m)).graph.Adj (.marg a) w) : (exog (exogAt D m)).graph.Adj u w := by
    rcases haw with ⟨hw, hdir | ⟨m₁, m₂, h1, hmid, h2⟩⟩
    · exact ⟨hw, Or.inr ⟨a, a, hua, Relation.ReflTransGen.refl, hdir⟩⟩
    · exact ⟨hw, Or.inr ⟨a, m₂, hua, Relation.ReflTransGen.head h1 hmid, h2⟩⟩
  refine causalDAG_eq_of_adj fun u w ↦ ⟨fun ⟨hw, h⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, h⟩ ↦ ?_⟩
  · have hR {a b : D.M} (hr : Relation.ReflTransGen R₁ a b) : Relation.ReflTransGen R a b := by
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep.2 with hdir | ⟨h1, h2⟩
        · exact Relation.ReflTransGen.tail ih hdir
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail ih h1) h2
    rcases h with ⟨_, hduw | ⟨h1, h2⟩⟩ |
      ⟨m₁, m₂, ⟨_, hd1 | ⟨ha1, ha2⟩⟩, hmid, ⟨_, hd2 | ⟨hb1, hb2⟩⟩⟩
    · exact Or.inl hduw
    · exact Or.inr ⟨m, m, h1, Relation.ReflTransGen.refl, h2⟩
    · exact Or.inr ⟨m₁, m₂, hd1, hR hmid, hd2⟩
    · exact Or.inr ⟨m₁, m, hd1, Relation.ReflTransGen.tail (hR hmid) hb1, hb2⟩
    · exact Or.inr ⟨m, m₂, ha1, Relation.ReflTransGen.head ha2 (hR hmid), hd2⟩
    · exact Or.inr ⟨m, m, ha1,
        Relation.ReflTransGen.tail (Relation.ReflTransGen.head ha2 (hR hmid)) hb1, hb2⟩
  · rcases h with hdir | ⟨m₁, m₂, h1, hmid, h2⟩
    · exact ⟨hw, Or.inl ⟨hw m, Or.inl hdir⟩⟩
    · have hind {a : D.M} (hr : Relation.ReflTransGen R a m₂) :
          (exog (exogAt D m)).graph.Adj (.marg a) w ∧
            (∀ z : D.Vertex, D.graph.Adj z (.marg a) → (exog (exogAt D m)).graph.Adj z w) := by
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl =>
          have hm₂w : (exog (exogAt D m)).graph.Adj (.marg m₂) w := ⟨hw, Or.inl ⟨hw m, Or.inl h2⟩⟩
          refine ⟨hm₂w, fun z hz ↦ ?_⟩
          by_cases hm₂ : m₂ = m
          · subst hm₂; exact ⟨hw, Or.inl ⟨hw m₂, Or.inr ⟨hz, h2⟩⟩⟩
          · exact hprep ⟨fun h ↦ hm₂ (CausalVertex.marg.inj h), Or.inl hz⟩ hm₂w
        | @head a c hac _ ih =>
          refine ⟨ih.2 (.marg a) hac, fun z hz ↦ ?_⟩
          by_cases ha : a = m
          · subst ha
            have hcm : c ≠ a := fun h ↦ by
              subst h; exact D.acyclic.isLoopless.not_adj_self (.marg c) hac
            exact hprep ⟨fun h ↦ hcm (CausalVertex.marg.inj h), Or.inr ⟨hz, hac⟩⟩ ih.1
          · exact hprep ⟨fun h ↦ ha (CausalVertex.marg.inj h), Or.inl hz⟩ (ih.2 (.marg a) hac)
      exact (hind hmid).2 u h1

/-- Exogenizing a single marginalized vertex `m` preserves Observe&Do interventional equivalence. -/
theorem obsAndDoEquiv_exogAt {V : Type u} [Fintype V] (D : CausalDAG V) (m : D.M)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (exogAt D m) α := by
  classical
  let G' : CausalGraph V := { M := D.M, S := D.S, graph := (exogAt D m).graph }
  have hm_loop : ¬ D.graph.Adj (.marg m) (.marg m) := D.acyclic.isLoopless.not_adj_self (.marg m)
  refine obsAndDoEquiv_of_dominates ?_ ?_
  · refine obsAndDoDominates_of_forall_param fun P _ ↦ ?_
    let PaM := ∀ u : D.graph.inNeighborSet (.marg m), P.vertexSpace u.1
    let αM' : D.M → Type (max u v) := augSpace m P.αM (PaM → P.αM m)
    let xm₀ : P.αM m := Classical.arbitrary (P.αM m)
    let projF : ∀ z : D.Vertex, causalSpaceFamily α αM' P.αS z → P.vertexSpace z
      | .vis _, x => x | .sel _, x => x | .marg _, x => x.1
    let pullPa : ∀ {w : D.Vertex} (hw : w ≠ .marg m)
        (pa' : ∀ u : G'.graph.inNeighborSet w, causalSpaceFamily α αM' P.αS u.1)
        (u : D.graph.inNeighborSet w), P.vertexSpace u.1 := fun {w} hw pa' ⟨u, hu⟩ ↦
      have huD : D.graph.Adj u w := Digraph.mem_inNeighborSet_iff.mp hu
      if hum : u = .marg m then
        have hmw : D.graph.Adj (.marg m) w := hum ▸ huD
        let f : PaM → P.αM m := (augToPair m P.αM (PaM → P.αM m)
          (pa' ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr ⟨hw, Or.inl hmw⟩⟩)).2
        let p : PaM := fun ⟨z, hz⟩ ↦ projF z (pa' ⟨z, Digraph.mem_inNeighborSet_iff.mpr
          ⟨hw, Or.inr ⟨Digraph.mem_inNeighborSet_iff.mp hz, hmw⟩⟩⟩)
        Equiv.cast (congrArg (causalSpaceFamily α P.αM P.αS) hum.symm) (f p)
      else projF u (pa' ⟨u, Digraph.mem_inNeighborSet_iff.mpr ⟨hw, Or.inl huD⟩⟩)
    let margK' : ∀ m' : D.M,
        (∀ u : G'.graph.inNeighborSet (.marg m'), causalSpaceFamily α αM' P.αS u.1) →
        αM' m' → ℝ := fun m' pa' x ↦
      if hm' : m' = m then
        let pair := augToPair m P.αM (PaM → P.αM m) (Equiv.cast (congrArg αM' hm') x)
        indEq pair.1 xm₀ * ∏ p : PaM, P.K (.marg m) p (pair.2 p)
      else P.K (.marg m') (pullPa (fun h ↦ hm' (CausalVertex.marg.inj h)) pa')
        (augToOther P.αM (PaM → P.αM m) hm' x)
    have hMarg' : ∀ m' pa', IsProbDist (margK' m' pa') := fun m' pa' ↦ by
      dsimp only [margK']; split_ifs with hm'
      · subst hm'; exact (isProbDist_prod_mk (isProbDist_indEq xm₀)
          (isProbDist_pi_prod (fun p ↦ P.K (.marg m') p)
            (fun p ↦ P.isCPT (.marg m') p))).comp_equiv (augToPair m' P.αM _)
      · exact (P.isCPT (.marg m') _).comp_equiv (augToOther P.αM _ hm')
    let P' : CausalParam G' α := CausalParam.ofKernels αM' P.αS P.zeroS
      (fun a pa' ↦ P.visFun a (pullPa (by rintro ⟨⟩) pa')) margK'
      (fun s pa' ↦ P.K (.sel s) (pullPa (by rintro ⟨⟩) pa')) hMarg' (fun s _ ↦ P.isCPT (.sel s) _)
    refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' zero_lt_one fun Q _ xSharp xFlat ↦ ?_⟩
    rw [one_mul, smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
    let eSplitM := Equiv.piSplitAt m P.αM
    let eAugF := equivPiAugSpace m P.αM (PaM → P.αM m)
    let eRHS := eAugF.trans (Equiv.prodCongr eSplitM (Equiv.refl _))
    change (∑ xM : ∀ m', P.αM m', _) = ∑ yM : ∀ m', αM' m', _
    rw [← eSplitM.symm.sum_comp, ← eRHS.symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ)]
    symm
    rw [Finset.sum_eq_single xm₀]
    · symm
      refine Finset.sum_congr rfl fun xRest _ ↦ ?_
      simp_rw [smiFullJoint_def, ← Finset.mul_sum]; congr 1
      let pa₀ : PaM := fun ⟨z, _⟩ ↦ P.mkAssign xSharp (eSplitM.symm (xm₀, xRest)) P.zeroS z
      have hpa₀_eq (xm : P.αM m) :
          (fun u : D.graph.inNeighborSet (.marg m) ↦
            P.mkAssign xSharp (eSplitM.symm (xm, xRest)) P.zeroS u.1) = pa₀ := by
        funext ⟨z, hz⟩
        have hzD : D.graph.Adj z (.marg m) := Digraph.mem_inNeighborSet_iff.mp hz
        have hzm : z ≠ .marg m := fun h ↦ hm_loop (h ▸ hzD)
        cases z with
        | vis _ => dsimp only [pa₀]; rw [P.mkAssign_vis, P.mkAssign_vis]
        | sel _ => dsimp only [pa₀]; rw [P.mkAssign_sel, P.mkAssign_sel]
        | marg m'' =>
          have hm'' : m'' ≠ m := fun h ↦ hzm (congrArg CausalVertex.marg h)
          dsimp only [pa₀]; simp [eSplitM, hm'']
      let restProd : P.αM m → ℝ := fun xm ↦ ∏ j : {w : D.Vertex // w ≠ .marg m},
        P.K j.1 (fun u ↦ P.mkAssign xSharp (eSplitM.symm (xm, xRest)) P.zeroS u.1)
          (P.mkAssign xFlat (eSplitM.symm (xm, xRest)) P.zeroS j.1)
      have hLHS (xm : P.αM m) :
          (∏ w : D.Vertex, P.K w (fun u ↦ P.mkAssign xSharp (eSplitM.symm (xm, xRest)) P.zeroS u.1)
            (P.mkAssign xFlat (eSplitM.symm (xm, xRest)) P.zeroS w)) =
            P.K (.marg m) pa₀ xm * restProd xm := by
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ (.marg m)]; congr 1
        have hxm : eSplitM.symm (xm, xRest) m = xm := by simp [eSplitM]
        rw [CausalParam.mkAssign_marg, hxm, hpa₀_eq xm]
      have hRHS (f : PaM → P.αM m) :
          (∏ w : D.Vertex, P'.K w (fun u ↦ P'.mkAssign xSharp
              (eRHS.symm ((xm₀, xRest), f)) P'.zeroS u.1)
            (P'.mkAssign xFlat (eRHS.symm ((xm₀, xRest), f)) P'.zeroS w)) =
            (∏ p : PaM, P.K (.marg m) p (f p)) * restProd (f pa₀) := by
        have hprojF (z : D.Vertex) (hz : z ≠ .marg m) (zV : ∀ a, α a) :
            projF z (P'.mkAssign zV (eRHS.symm ((xm₀, xRest), f)) P'.zeroS z) =
              P.mkAssign zV (eSplitM.symm (f pa₀, xRest)) P.zeroS z := by
          cases z with
          | vis _ => dsimp only [projF]; rw [P'.mkAssign_vis, P.mkAssign_vis]
          | sel _ => dsimp only [projF]; rw [P'.mkAssign_sel, P.mkAssign_sel]
          | marg m'' =>
            have hm'' : m'' ≠ m := fun h ↦ hz (congrArg CausalVertex.marg h)
            dsimp only [projF]; rw [P'.mkAssign_marg, P.mkAssign_marg]
            change eSplitM.symm (xm₀, xRest) m'' = eSplitM.symm (f pa₀, xRest) m''
            simp [eSplitM, hm'']
        have hpull {w : D.Vertex} (hw : w ≠ .marg m) :
            pullPa hw (fun (u : G'.graph.inNeighborSet w) ↦
              P'.mkAssign xSharp (eRHS.symm ((xm₀, xRest), f)) P'.zeroS u.1) =
              fun (u : D.graph.inNeighborSet w) ↦
                P.mkAssign xSharp (eSplitM.symm (f pa₀, xRest)) P.zeroS u.1 := by
          funext ⟨u, _⟩; dsimp only [pullPa]; split_ifs with hum
          · subst hum; rw [P'.mkAssign_marg, P.mkAssign_marg]
            change Equiv.cast _ ((augToPair m P.αM _
              (eAugF.symm (eSplitM.symm (xm₀, xRest), f) m)).2 _) = eSplitM.symm (f pa₀, xRest) m
            dsimp only [eAugF]; rw [augToPair_inv]
            have hxm : eSplitM.symm (f pa₀, xRest) m = f pa₀ := by simp [eSplitM]
            simp only [Equiv.cast_refl, Equiv.refl_apply, hxm]; congr 1; funext ⟨z, hz⟩
            have hzD : D.graph.Adj z (.marg m) := Digraph.mem_inNeighborSet_iff.mp hz
            exact (hprojF z (fun h ↦ hm_loop (h ▸ hzD)) xSharp).trans
              (congr_fun (hpa₀_eq (f pa₀)) ⟨z, hz⟩)
          · exact hprojF u hum xSharp
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ (.marg m)]; congr 1
        · rw [P'.mkAssign_marg, ofKernels_K, CausalParam.ofKernelsK_marg]; dsimp only [margK']
          simp only [↓reduceDIte, Equiv.cast_refl, Equiv.refl_apply]
          change indEq (augToPair m P.αM _ (eAugF.symm (eSplitM.symm (xm₀, xRest), f) m)).1 xm₀ *
            ∏ p, P.K (.marg m) p ((augToPair m P.αM _
              (eAugF.symm (eSplitM.symm (xm₀, xRest), f) m)).2 p) = _
          dsimp only [eAugF]
          have hxm₀ : eSplitM.symm (xm₀, xRest) m = xm₀ := by simp [eSplitM]
          rw [augToPair_inv, hxm₀, indEq_self, one_mul]
        · refine Finset.prod_congr rfl fun ⟨w, hw⟩ _ ↦ ?_
          dsimp only; cases w with
          | vis _ => rw [P'.mkAssign_vis, P.mkAssign_vis, P.K_vis_apply, ofKernels_K,
              CausalParam.ofKernelsK_vis, hpull hw]
          | sel _ => rw [P'.mkAssign_sel, P.mkAssign_sel, ofKernels_K,
              CausalParam.ofKernelsK_sel, hpull hw]
          | marg m'' =>
            have hm'' : m'' ≠ m := fun h ↦ hw (congrArg CausalVertex.marg h)
            rw [P'.mkAssign_marg, P.mkAssign_marg, ofKernels_K, CausalParam.ofKernelsK_marg]
            dsimp only [margK']; simp only [hm'', ↓reduceDIte, hpull hw]
            change P.K (.marg m'') _ (eSplitM.symm (xm₀, xRest) m'') =
              P.K (.marg m'') _ (eSplitM.symm (f pa₀, xRest) m'')
            congr 1; simp [eSplitM, hm'']
      rw [Finset.sum_congr rfl fun xm _ ↦ hLHS xm, Finset.sum_congr rfl fun f _ ↦ hRHS f]
      exact (sum_pi_prod_mul_eval (fun p ↦ P.K (.marg m) p) (fun p ↦ P.isCPT (.marg m) p)
        pa₀ restProd).symm
    · intro xm _ hxm
      refine Finset.sum_eq_zero fun xRest _ ↦ Finset.sum_eq_zero fun f _ ↦ ?_
      rw [smiFullJoint_def]; convert mul_zero (Q xSharp)
      refine Finset.prod_eq_zero (Finset.mem_univ (.marg m)) ?_
      rw [P'.mkAssign_marg, ofKernels_K, CausalParam.ofKernelsK_marg]; dsimp only [margK']
      simp only [↓reduceDIte, Equiv.cast_refl, Equiv.refl_apply]
      change indEq (augToPair m P.αM _ (eAugF.symm (eSplitM.symm (xm, xRest), f) m)).1 xm₀ * _ = 0
      dsimp only [eAugF]
      have h1 : eSplitM.symm (xm, xRest) m = xm := by simp [eSplitM]
      rw [augToPair_inv, h1, indEq_of_ne hxm, zero_mul]
    · exact fun habs ↦ (habs (Finset.mem_univ xm₀)).elim
  · refine obsAndDoDominates_of_forall_param fun P'raw hne ↦ ?_
    let P' : CausalParam G' α := P'raw
    have _ : ∀ a : V, Nonempty (α a) := nonempty_vis_of_smiPairs_nonempty hne
    let PaM' := ∀ u : D.graph.inNeighborSet (.marg m), P'.vertexSpace u.1
    let αM : D.M → Type (max u v) := augSpace m P'.αM PaM'
    let emptyPaM : ∀ u : G'.graph.inNeighborSet (.marg m), P'.vertexSpace u.1 :=
      fun u ↦ ((Digraph.mem_inNeighborSet_iff.mp u.2).1 rfl).elim
    let projVert : ∀ z : D.Vertex, causalSpaceFamily α αM P'.αS z → P'.vertexSpace z
      | .vis _, x => x | .sel _, x => x | .marg _, x => x.1
    let castPaM : (∀ u : D.graph.inNeighborSet (.marg m), causalSpaceFamily α αM P'.αS u.1) →
        PaM' := fun pa u ↦ projVert u.1 (pa u)
    let pushPa : ∀ {w : D.Vertex} (_ : w ≠ .marg m)
        (pa : ∀ u : D.graph.inNeighborSet w, causalSpaceFamily α αM P'.αS u.1)
        (u : G'.graph.inNeighborSet w), P'.vertexSpace u.1 := fun {w} _ pa ⟨u, hu'⟩ ↦
      if hu : D.graph.Adj u w then projVert u (pa ⟨u, Digraph.mem_inNeighborSet_iff.mpr hu⟩)
      else
        have hboth := ((Digraph.mem_inNeighborSet_iff.mp hu').2).resolve_left hu
        (augToPair m P'.αM PaM' (pa ⟨.marg m, Digraph.mem_inNeighborSet_iff.mpr hboth.2⟩)).2
          ⟨u, Digraph.mem_inNeighborSet_iff.mpr hboth.1⟩
    let margK : ∀ m' : D.M,
        (∀ u : D.graph.inNeighborSet (.marg m'), causalSpaceFamily α αM P'.αS u.1) →
        αM m' → ℝ := fun m' pa x ↦
      if hm' : m' = m then
        let pair := augToPair m P'.αM PaM' (Equiv.cast (congrArg αM hm') x)
        P'.K (.marg m) emptyPaM pair.1 * indEq pair.2 (castPaM (hm' ▸ pa))
      else P'.K (.marg m') (pushPa (fun h ↦ hm' (CausalVertex.marg.inj h)) pa)
        (augToOther P'.αM PaM' hm' x)
    have hMarg : ∀ m' pa, IsProbDist (margK m' pa) := fun m' pa ↦ by
      dsimp only [margK]; split_ifs with hm'
      · subst hm'; exact (isProbDist_prod_mk (P'.isCPT (.marg m') emptyPaM)
          (isProbDist_indEq (castPaM pa))).comp_equiv (augToPair m' P'.αM PaM')
      · exact (P'.isCPT (.marg m') _).comp_equiv (augToOther P'.αM PaM' hm')
    let P : CausalParam D.toCausalGraph α := CausalParam.ofKernels αM P'.αS P'.zeroS
      (fun a pa ↦ P'.visFun a (pushPa (by rintro ⟨⟩) pa)) margK
      (fun s pa ↦ P'.K (.sel s) (pushPa (by rintro ⟨⟩) pa)) hMarg (fun s _ ↦ P'.isCPT (.sel s) _)
    refine ⟨P, (smiPairs_eq_of_smiJointWeight_smul P P' zero_lt_one fun Q _ xSharp xFlat ↦ ?_).symm⟩
    rw [one_mul, smiJointWeight_def, smiJointWeight_def, tsum_fintype, tsum_fintype]
    let eAug : (∀ m', αM m') ≃ (∀ m', P'.αM m') × PaM' := equivPiAugSpace m P'.αM PaM'
    change (∑ xM : ∀ m', αM m', _) = ∑ xM' : ∀ m', P'.αM m', _
    rw [← eAug.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xM' _ ↦ ?_
    let pa₀ : PaM' := fun u ↦ P'.mkAssign xSharp xM' P'.zeroS u.1
    have hproj (cp : PaM') (z : D.Vertex) (zV : ∀ a, α a) :
        projVert z (P.mkAssign zV (eAug.symm (xM', cp)) P.zeroS z) =
          P'.mkAssign zV xM' P'.zeroS z := by
      cases z with
      | vis _ => dsimp only [projVert]; rw [P.mkAssign_vis, P'.mkAssign_vis]
      | sel _ => dsimp only [projVert]; rw [P.mkAssign_sel, P'.mkAssign_sel]
      | marg _ => dsimp only [projVert]; rw [P.mkAssign_marg, P'.mkAssign_marg]; rfl
    have hcastPaM (cp : PaM') :
        castPaM (fun u ↦ P.mkAssign xSharp (eAug.symm (xM', cp)) P.zeroS u.1) = pa₀ :=
      funext fun u ↦ hproj cp u.1 xSharp
    rw [Finset.sum_eq_single pa₀]
    · rw [smiFullJoint_def, smiFullJoint_def]; congr 1
      have hpush {w : D.Vertex} (hw : w ≠ .marg m) :
          pushPa hw (fun (u : D.graph.inNeighborSet w) ↦
            P.mkAssign xSharp (eAug.symm (xM', pa₀)) P.zeroS u.1) =
            fun (u : G'.graph.inNeighborSet w) ↦
              P'.mkAssign xSharp xM' P'.zeroS u.1 := by
        funext ⟨u, _⟩; dsimp only [pushPa]; split_ifs with hu
        · exact hproj pa₀ u xSharp
        · dsimp only [eAug]; rw [P.mkAssign_marg, augToPair_inv]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      cases w with
      | vis _ => rw [P.mkAssign_vis, P'.mkAssign_vis, P'.K_vis_apply, ofKernels_K,
          CausalParam.ofKernelsK_vis, hpush (by rintro ⟨⟩)]
      | sel _ => rw [P.mkAssign_sel, P'.mkAssign_sel, ofKernels_K,
          CausalParam.ofKernelsK_sel, hpush (by rintro ⟨⟩)]
      | marg m'' =>
        by_cases hm'' : m'' = m
        · subst hm''; rw [P.mkAssign_marg, P'.mkAssign_marg, ofKernels_K,
            CausalParam.ofKernelsK_marg]; dsimp only [margK]
          simp only [↓reduceDIte, Equiv.cast_refl, Equiv.refl_apply, hcastPaM pa₀]
          dsimp only [eAug]; rw [augToPair_inv, indEq_self, mul_one]; congr 1; funext u
          exact ((Digraph.mem_inNeighborSet_iff.mp u.2).1 rfl).elim
        · rw [P.mkAssign_marg, P'.mkAssign_marg, ofKernels_K, CausalParam.ofKernelsK_marg]
          dsimp only [margK]
          simp only [hm'', ↓reduceDIte, hpush (fun h ↦ hm'' (CausalVertex.marg.inj h))]; rfl
    · intro cp _ hne_cp; rw [smiFullJoint_def]; convert mul_zero (Q xSharp)
      refine Finset.prod_eq_zero (Finset.mem_univ (.marg m)) ?_
      rw [P.mkAssign_marg, ofKernels_K, CausalParam.ofKernelsK_marg]; dsimp only [margK]
      simp only [↓reduceDIte, Equiv.cast_refl, Equiv.refl_apply, hcastPaM cp]
      dsimp only [eAug]; rw [augToPair_inv, indEq_of_ne hne_cp, mul_zero]
    · exact fun habs ↦ (habs (Finset.mem_univ pa₀)).elim

/-- Global `exog` transformation preserves Observe&Do interventional equivalence. -/
theorem obsAndDoEquiv_exog {V : Type u} [Fintype V] (D : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (exog D) α := by
  classical
  let badM : ∀ E : CausalDAG V, Finset E.M := fun E ↦
    Finset.univ.filter (fun m : E.M ↦ ∃ u, E.graph.Adj u (.marg m))
  suffices ∀ n : ℕ, ∀ E : CausalDAG V, (badM E).card = n → ObsAndDoEquiv E (exog E) α from
    this (badM D).card D rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hcard
    by_cases hne : (badM E).Nonempty
    · obtain ⟨m, hm⟩ := hne
      have hsub : badM (exogAt E m) ⊆ (badM E).erase m := fun m' hm' ↦ by
        obtain ⟨u, hne_m, hu | ⟨_, hmw⟩⟩ := (Finset.mem_filter.mp hm').2
        · exact Finset.mem_erase.mpr ⟨fun h ↦ hne_m (congrArg CausalVertex.marg h),
            Finset.mem_filter.mpr ⟨Finset.mem_univ m', u, hu⟩⟩
        · exact Finset.mem_erase.mpr ⟨fun h ↦ hne_m (congrArg CausalVertex.marg h),
            Finset.mem_filter.mpr ⟨Finset.mem_univ m', .marg m, hmw⟩⟩
      have hlt : (badM (exogAt E m)).card < n :=
        lt_of_le_of_lt (Finset.card_le_card hsub) (hcard ▸ Finset.card_erase_lt_of_mem hm)
      have heq2 := ih _ hlt (exogAt E m) rfl
      rw [exog_exogAt] at heq2; exact (obsAndDoEquiv_exogAt E m α).trans heq2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hexog : exog E = E := by
        have hno : ∀ u m, ¬ E.graph.Adj u (.marg m) := fun u m hu ↦
          Finset.notMem_empty m (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, u, hu⟩)
        rcases E with ⟨⟨M, S, g⟩, hacyc⟩
        exact causalDAG_eq_of_adj fun u w ↦
          ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨m₁, _, h1, _, _⟩ ↦ (hno u m₁ h1).elim,
           fun huw ↦ ⟨fun m' h ↦ hno u m' (h ▸ huw), Or.inl huw⟩⟩
      rw [hexog]; exact ObsAndDoEquiv.refl _ α

/-- Combined `Exog ∘ Term` stage preserves Observe&Do interventional equivalence. -/
theorem obsAndDoEquiv_exog_term {V : Type u} [Fintype V] (D : CausalDAG V)
    (α : V → Type v) [∀ a, Fintype (α a)] : ObsAndDoEquiv D (exog (term D)) α :=
  (obsAndDoEquiv_term D α).trans (obsAndDoEquiv_exog (term D) α)

end Papers.arxiv_2509_20433

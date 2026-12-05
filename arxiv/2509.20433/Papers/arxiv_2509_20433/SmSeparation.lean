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
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# D-Separation, sm-Separation, and Markov Soundness for smDGs

Formalizes Section `sec:sm-sep` of `arXiv:2509.20433` under standard Lean axioms: functionally
determined closures, Lemma `le_closure`, D-separation (`IsCapDSeparated`), smDG paths and
sm-separation (`SmPath`, `SmDG.IsSmSeparated`), Lemma `le:selected-descendant`, the equivalence
`isSmSeparated_iff_canGraph_isCapDSeparated`, and Markov soundness on `smoDist P`.

## Source correspondence
- `arXiv:2509.20433`, `sm-separation_arXiv.tex`, Section `sec:sm-sep`.
-/

public section
namespace Papers.arxiv_2509_20433
open ProbabilityTheory Relation SimpleGraph
universe u v
variable {V : Type u}

/-! ### Functionally determined closure and Lemma `le_closure` -/

/-- Inductive membership in the functionally determined closure `⌈Z⌉_G` in a `CausalGraph V`. -/
inductive CausalGraph.FuncDetMem (G : CausalGraph V) (Z : Set V) : V → Prop
  | /-- Every vertex in `Z` lies in `⌈Z⌉_G`. -/ mem {v : V} (hv : v ∈ Z) : FuncDetMem G Z v
  | /-- A visible vertex with only visible parents in `⌈Z⌉_G` lies in `⌈Z⌉_G`. -/
    det {v : V} (hNoM : ∀ m : G.M, ¬ G.graph.Adj (.marg m) (.vis v))
      (hNoS : ∀ s : G.S, ¬ G.graph.Adj (.sel s) (.vis v))
      (hPa : ∀ a : V, G.graph.Adj (.vis a) (.vis v) → FuncDetMem G Z a) : FuncDetMem G Z v
/-- Functionally determined closure `⌈Z⌉_G` of visible variables `Z` in a `CausalGraph V`. -/
def CausalGraph.funcDetClosure (G : CausalGraph V) (Z : Set V) : Set V := {v | G.FuncDetMem Z v}
lemma CausalGraph.funcDetClosure_def (G : CausalGraph V) (Z : Set V) :
    G.funcDetClosure Z = {v | G.FuncDetMem Z v} := by rfl
@[simp] lemma CausalGraph.mem_funcDetClosure_iff {G : CausalGraph V} {Z : Set V} {v : V} :
    v ∈ G.funcDetClosure Z ↔ G.FuncDetMem Z v := by rfl
lemma CausalGraph.subset_funcDetClosure (G : CausalGraph V) (Z : Set V) :
    Z ⊆ G.funcDetClosure Z := fun _ hv ↦ .mem hv
lemma CausalGraph.mem_funcDetClosure_of_parents_subset {G : CausalGraph V} {Z : Set V} {v : V}
    (hPa : G.parents (.vis v) ⊆ CausalVertex.vis '' G.funcDetClosure Z) :
    v ∈ G.funcDetClosure Z :=
  .det (fun _ hm ↦ let ⟨_, _, h⟩ := hPa (CausalGraph.mem_parents_iff.mpr hm); nomatch h)
    (fun _ hs ↦ let ⟨_, _, h⟩ := hPa (CausalGraph.mem_parents_iff.mpr hs); nomatch h) fun _ ha ↦
    let ⟨_, h', e⟩ := hPa (CausalGraph.mem_parents_iff.mpr ha); CausalVertex.vis.inj e ▸ h'
lemma CausalGraph.funcDetClosure_step_eq (G : CausalGraph V) (Z : Set V) : G.funcDetClosure Z ∪
    {v | G.parents (.vis v) ⊆ CausalVertex.vis '' G.funcDetClosure Z} = G.funcDetClosure Z :=
  Set.union_eq_self_of_subset_right fun _ ↦ G.mem_funcDetClosure_of_parents_subset
lemma CausalGraph.funcDetClosure_eq_of_nonVisIso {G₁ G₂ : CausalGraph V} (e : G₁.NonVisIso G₂)
    (Z : Set V) : G₁.funcDetClosure Z = G₂.funcDetClosure Z := by
  have fwd : ∀ {H₁ H₂ : CausalGraph V} (f : H₁.NonVisIso H₂) {v : V},
      v ∈ H₁.funcDetClosure Z → v ∈ H₂.funcDetClosure Z := fun f _ hv ↦ by induction hv with
    | mem h => exact .mem h
    | @det v hM hS _ ih =>
      refine .det (fun m hm ↦ hM _ ((f.adj_iff (.marg (f.equivM.symm m)) (.vis v)).mp ?_))
        (fun s hs ↦ hS _ ((f.adj_iff (.sel (f.equivS.symm s)) (.vis v)).mp ?_))
        fun a ha ↦ ih a ((f.adj_iff _ _).mp ha)
      · rwa [CausalVertex.mapNonVis_marg, CausalVertex.mapNonVis_vis, Equiv.apply_symm_apply]
      · rwa [CausalVertex.mapNonVis_sel, CausalVertex.mapNonVis_vis, Equiv.apply_symm_apply]
  exact Set.Subset.antisymm (fun _ ↦ fwd e) (fun _ ↦ fwd e.symm)
/-- Inductive membership in the functionally determined closure `⌈Z⌉_G` of `Z` in an smDG `G`. -/
inductive SmDG.FuncDetMem (G : SmDG V) (Z : Set V) : V → Prop
  | /-- Every vertex in `Z` lies in `⌈Z⌉_G`. -/ mem {v : V} (hv : v ∈ Z) : FuncDetMem G Z v
  | /-- A non-marginalized vertex with all directed parents in `⌈Z⌉_G` lies in `⌈Z⌉_G`. -/
    det {v : V} (hNoM : {v} ∉ G.margSys)
      (hPa : ∀ a : V, G.dirGraph.Adj a v → FuncDetMem G Z a) : FuncDetMem G Z v
/-- Functionally determined closure `⌈Z⌉_G` of visible variables `Z` in an smDG `G`. -/
def SmDG.funcDetClosure (G : SmDG V) (Z : Set V) : Set V := {v | G.FuncDetMem Z v}
lemma SmDG.funcDetClosure_def (G : SmDG V) (Z : Set V) :
    G.funcDetClosure Z = {v | G.FuncDetMem Z v} := by rfl
@[simp] lemma SmDG.mem_funcDetClosure_iff {G : SmDG V} {Z : Set V} {v : V} :
    v ∈ G.funcDetClosure Z ↔ G.FuncDetMem Z v := by rfl
lemma SmDG.subset_funcDetClosure (G : SmDG V) (Z : Set V) :
    Z ⊆ G.funcDetClosure Z := fun _ hv ↦ .mem hv
private lemma maxFaceMem {B : IndependenceSystem V} {A : Set V} (h : A ∈ B.nonemptyMaxFaces) :
    A ∈ B := (IndependenceSystem.mem_maximalFaces_iff.mp
  (IndependenceSystem.mem_nonemptyMaxFaces_iff.mp h).1).prop
private lemma canGraph_no_marg_parent_iff [Fintype V] (G : SmDG V) (v : V) :
    (∀ m : G.canGraph.M, ¬ G.canGraph.graph.Adj (.marg m) (.vis v)) ↔ {v} ∉ G.margSys := by
  refine ⟨fun h hm ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨A, hA, hvA⟩ := G.margSys.exists_nonemptyMaxFaces_superset hm ⟨v, rfl⟩
    exact h (.inr ⟨A, hA⟩) (hvA rfl)
  · rcases m with e | A; exacts [h ((hm : v = e.1.2) ▸ (G.isSpecialEdge_iff.mp e.2).2.2),
      h (G.margSys.subset_mem (maxFaceMem A.2) (Set.singleton_subset_iff.mpr hm))]
/-- Lemma `le_closure` (`sm-separation_arXiv.tex:40-58`) for `G.canGraph`. -/
theorem smDG_funcDetClosure_eq_canGraph [Fintype V] (G : SmDG V) (Z : Set V) :
    G.funcDetClosure Z = G.canGraph.funcDetClosure Z := by
  refine Set.Subset.antisymm (fun _ hv ↦ ?_) (fun _ hv ↦ ?_)
  · induction hv with | mem h => exact .mem h | @det v hNoM _ ih =>
      exact .det ((canGraph_no_marg_parent_iff G v).mpr hNoM)
        (fun s ↦ by rcases s <;> exact id) fun a ha ↦ ih a (G.isOrdinaryEdge_iff.mp ha).1
  · induction hv with | mem h => exact .mem h | @det v hNoM _ _ ih =>
      have hNoM' := (canGraph_no_marg_parent_iff G v).mp hNoM
      exact .det hNoM' fun a ha ↦ ih a (G.isOrdinaryEdge_iff.mpr ⟨ha, fun hsp ↦ hNoM' hsp.2⟩)
/-- For any `CausalGraph V` satisfying `IsExogTerm`, its closure agrees with `slpOfGraph G`. -/
theorem CausalGraph.funcDetClosure_eq_slpOfGraph_of_isExogTerm (G : CausalGraph V)
    (hEx : G.IsExogTerm) (Z : Set V) : G.funcDetClosure Z = (slpOfGraph G).funcDetClosure Z := by
  have hM (v : V) : (∀ m : G.M, ¬ G.graph.Adj (.marg m) (.vis v)) ↔
      {v} ∉ (slpOfGraph G).margSys := by
    rw [show ({v} ∈ (slpOfGraph G).margSys) ↔ _ from IndependenceSystem.mem_ofGenerator_iff]
    refine ⟨fun h hm ↦ hm.elim (Set.singleton_ne_empty v) fun ⟨_, ⟨m, rfl⟩, hs⟩ ↦
        h m (CausalGraph.mem_visChildrenMarg_iff.mp (hs rfl)),
      fun h m hm ↦ h (.inr ⟨G.visChildrenMarg m, ⟨m, rfl⟩,
        Set.singleton_subset_iff.mpr (CausalGraph.mem_visChildrenMarg_iff.mpr hm)⟩)⟩
  refine Set.Subset.antisymm (fun _ hv ↦ ?_) (fun _ hv ↦ ?_)
  · induction hv with | mem h => exact .mem h | @det v hNoM _ _ ih =>
      exact .det ((hM v).mp hNoM) fun a ha ↦
        ih a (ha.elim id fun ⟨m, _, _, _, hmb⟩ ↦ (hNoM m hmb).elim)
  · induction hv with | mem h => exact .mem h | @det v hNoM _ ih =>
      exact .det ((hM v).mpr hNoM)
        (fun s h ↦ (CausalGraph.isExogTerm_def G ▸ hEx).2 s (.vis v) h) fun a ha ↦ ih a (.inl ha)
/-- `canonicalize D` satisfies `IsExogTerm` for every `CausalDAG V`. -/
theorem isExogTerm_canonicalize [Fintype V] (D : CausalDAG V) :
    (canonicalize D).toCausalGraph.IsExogTerm := by
  rw [CausalGraph.isExogTerm_def]; refine ⟨fun u m h ↦ ?_, fun s w h ↦ ?_⟩
  · rcases u with _ | ⟨⟨(_ | _) | _, _⟩, _⟩ | ⟨⟨(_ | _) | _, _⟩, _⟩ <;>
      rcases m with ⟨⟨(_ | _) | _, _⟩, _⟩ <;> exact h
  · rcases w with _ | ⟨⟨(_ | _) | _, _⟩, _⟩ | ⟨⟨(_ | _) | _, _⟩, _⟩ <;>
      rcases s with ⟨⟨(_ | _) | _, _⟩, _⟩ <;> exact h
/-- Lemma `le_closure` (`sm-separation_arXiv.tex:40-58`) for canonical DAGs. -/
theorem CausalDAG.funcDetClosure_eq_slp_of_isCanonicalDAG [Fintype V] {D : CausalDAG V}
    (hCan : IsCanonicalDAG D) (Z : Set V) :
    D.toCausalGraph.funcDetClosure Z = (slp D).funcDetClosure Z := by
  obtain ⟨e⟩ := isCanonicalDAG_def D ▸ hCan; rw [CausalGraph.funcDetClosure_eq_of_nonVisIso e Z,
    CausalGraph.funcDetClosure_eq_slpOfGraph_of_isExogTerm _ (isExogTerm_canonicalize D) Z,
    ← slp_def D]

/-! ### D-separation (`IsCapDSeparated`) -/

/-- D-separation $X \perp_D Y \mid Z$ in a `CausalGraph V` (`sm-separation_arXiv.tex`, Def. 2). -/
def CausalGraph.IsCapDSeparatedPure (G : CausalGraph V) (X Y Z : Set V) : Prop :=
  G.graph.DSeparated (CausalVertex.vis '' X) (CausalVertex.vis '' Y)
    (CausalVertex.vis '' G.funcDetClosure Z)
lemma CausalGraph.isCapDSeparatedPure_def (G : CausalGraph V) (X Y Z : Set V) :
    G.IsCapDSeparatedPure X Y Z = G.graph.DSeparated (CausalVertex.vis '' X)
      (CausalVertex.vis '' Y) (CausalVertex.vis '' G.funcDetClosure Z) := by rfl
@[simp] lemma CausalGraph.isCapDSeparatedPure_iff {G : CausalGraph V} {X Y Z : Set V} :
    G.IsCapDSeparatedPure X Y Z ↔ G.graph.DSeparated (CausalVertex.vis '' X)
      (CausalVertex.vis '' Y) (CausalVertex.vis '' G.funcDetClosure Z) := by rfl
/-- Selected-conditioned D-separation $X \perp_D Y \mid Z, S$ in a `CausalGraph V`. -/
def CausalGraph.IsCapDSeparated (G : CausalGraph V) (X Y Z : Set V) : Prop :=
  G.graph.DSeparated (CausalVertex.vis '' X) (CausalVertex.vis '' Y)
    (CausalVertex.vis '' G.funcDetClosure Z ∪ Set.range CausalVertex.sel)
lemma CausalGraph.isCapDSeparated_def (G : CausalGraph V) (X Y Z : Set V) :
    G.IsCapDSeparated X Y Z = G.graph.DSeparated (CausalVertex.vis '' X) (CausalVertex.vis '' Y)
      (CausalVertex.vis '' G.funcDetClosure Z ∪ Set.range CausalVertex.sel) := by rfl
@[simp] lemma CausalGraph.isCapDSeparated_iff {G : CausalGraph V} {X Y Z : Set V} :
    G.IsCapDSeparated X Y Z ↔ G.graph.DSeparated (CausalVertex.vis '' X) (CausalVertex.vis '' Y)
      (CausalVertex.vis '' G.funcDetClosure Z ∪ Set.range CausalVertex.sel) := by rfl

/-! ### smDG paths and sm-separation -/

/-- Edge types appearing in an smDG path (`sm-separation_arXiv.tex`, Def. "smDG path"). -/
inductive SmEdgeType : Type
  | /-- Forward `u → v`. -/ dirFwd | /-- Backward `u ← v`. -/ dirBwd
  | /-- Bidirected `u ↔ v`. -/ bidir | /-- Undirected `u — v`. -/ undir deriving DecidableEq
/-- Reversal of an smDG edge orientation (`→` swaps with `←`; `↔` and `—` are fixed). -/
def SmEdgeType.toSym : SmEdgeType → SmEdgeType
  | .dirFwd => .dirBwd | .dirBwd => .dirFwd | .bidir => .bidir | .undir => .undir
/-- Whether an edge type `t` has an arrowhead at its source endpoint (`←` or `↔`). -/
def SmEdgeType.hasHeadAtSrc : SmEdgeType → Bool
  | .dirFwd | .undir => false | .dirBwd | .bidir => true
/-- Whether an edge type `t` has an arrowhead at its target endpoint (`→` or `↔`). -/
def SmEdgeType.hasHeadAtDst : SmEdgeType → Bool
  | .dirFwd | .bidir => true | .dirBwd | .undir => false
@[simp] lemma SmEdgeType.toSym_toSym (t : SmEdgeType) : t.toSym.toSym = t := by cases t <;> rfl
@[simp] lemma SmEdgeType.hasHeadAtSrc_toSym (t : SmEdgeType) :
    t.toSym.hasHeadAtSrc = t.hasHeadAtDst := by cases t <;> rfl
@[simp] lemma SmEdgeType.hasHeadAtDst_toSym (t : SmEdgeType) :
    t.toSym.hasHeadAtDst = t.hasHeadAtSrc := by cases t <;> rfl
/-- Whether consecutive edges `(t₁, t₂)` meet head-to-head at their shared interior vertex. -/
def SmEdgeType.IsColliderPair (t₁ t₂ : SmEdgeType) : Prop :=
  t₁.hasHeadAtDst = true ∧ t₂.hasHeadAtSrc = true
@[simp] lemma SmEdgeType.isColliderPair_iff {t₁ t₂ : SmEdgeType} : t₁.IsColliderPair t₂ ↔
    (t₁.hasHeadAtDst && t₂.hasHeadAtSrc) = true := by simp [SmEdgeType.IsColliderPair]
/-- Presence of an edge of type `t : SmEdgeType` between `u` and `v` in an smDG `G`. -/
def SmDG.HasEdge (G : SmDG V) (u v : V) : SmEdgeType → Prop
  | .dirFwd => G.dirGraph.Adj u v | .dirBwd => G.dirGraph.Adj v u
  | .bidir => ∃ A ∈ G.margSys, u ∈ A ∧ v ∈ A | .undir => ∃ B ∈ G.selSys, u ∈ B ∧ v ∈ B
@[simp] lemma SmDG.hasEdge_dirFwd {G : SmDG V} {u v : V} :
    G.HasEdge u v .dirFwd ↔ G.dirGraph.Adj u v := by rfl
@[simp] lemma SmDG.hasEdge_dirBwd {G : SmDG V} {u v : V} :
    G.HasEdge u v .dirBwd ↔ G.dirGraph.Adj v u := by rfl
@[simp] lemma SmDG.hasEdge_bidir {G : SmDG V} {u v : V} :
    G.HasEdge u v .bidir ↔ ∃ A ∈ G.margSys, u ∈ A ∧ v ∈ A := by rfl
@[simp] lemma SmDG.hasEdge_undir {G : SmDG V} {u v : V} :
    G.HasEdge u v .undir ↔ ∃ B ∈ G.selSys, u ∈ B ∧ v ∈ B := by rfl
lemma SmDG.hasEdge_toSym_iff {G : SmDG V} {u v : V} {t : SmEdgeType} :
    G.HasEdge v u t.toSym ↔ G.HasEdge u v t := by
  cases t <;> first | rfl | exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm
/-- Edge-labeled walk in an smDG `G` from `u` to `v`. -/
inductive SmWalk (G : SmDG V) : V → V → Type u
  | /-- Zero-step walk at `u`. -/ nil {u : V} : SmWalk G u u
  | /-- Step from `u` to `v` along `t`, followed by `rest`. -/
    cons {u v w : V} (t : SmEdgeType) (h : G.HasEdge u v t) (rest : SmWalk G v w) : SmWalk G u w
/-- Ordered list of vertices visited along an `SmWalk`. -/
def SmWalk.support {G : SmDG V} : ∀ {u v : V}, SmWalk G u v → List V
  | u, _, .nil => [u] | u, _, .cons _ _ rest => u :: rest.support
@[simp] lemma SmWalk.support_nil {G : SmDG V} {u : V} :
    (SmWalk.nil : SmWalk G u u).support = [u] := by rfl
@[simp] lemma SmWalk.support_cons {G : SmDG V} {u v w : V} {t : SmEdgeType}
    {h : G.HasEdge u v t} {rest : SmWalk G v w} :
    (SmWalk.cons t h rest).support = u :: rest.support := by rfl
/-- Concatenation of two `SmWalk`s. -/
def SmWalk.append {G : SmDG V} : ∀ {u v w : V}, SmWalk G u v → SmWalk G v w → SmWalk G u w
  | _, _, _, .nil, q => q | _, _, _, .cons t h rest, q => .cons t h (rest.append q)
@[simp] lemma SmWalk.append_nil {G : SmDG V} {u v : V} (p : SmWalk G u v) :
    p.append .nil = p := by induction p <;> simp [SmWalk.append, *]
lemma SmWalk.append_assoc {G : SmDG V} {u v w z : V} (p : SmWalk G u v) (q : SmWalk G v w)
    (r : SmWalk G w z) : (p.append q).append r = p.append (q.append r) := by
  induction p <;> simp [SmWalk.append, *]
/-- Reversal of an `SmWalk`. -/
def SmWalk.reverse {G : SmDG V} : ∀ {u v : V}, SmWalk G u v → SmWalk G v u
  | _, _, .nil => .nil
  | _, _, .cons t h r => r.reverse.append (.cons t.toSym (SmDG.hasEdge_toSym_iff.mpr h) .nil)
@[simp] lemma SmWalk.reverse_nil {G : SmDG V} {u : V} :
    (SmWalk.nil : SmWalk G u u).reverse = .nil := by rfl
@[simp] lemma SmWalk.reverse_cons {G : SmDG V} {u v w : V} {t : SmEdgeType}
    {h : G.HasEdge u v t} {rest : SmWalk G v w} : (SmWalk.cons t h rest).reverse =
      rest.reverse.append (.cons t.toSym (SmDG.hasEdge_toSym_iff.mpr h) .nil) := by rfl
lemma SmWalk.support_reverse {G : SmDG V} {u v : V} (p : SmWalk G u v) :
    p.reverse.support = p.support.reverse := by
  have sapp : ∀ {a b c : V} (p' : SmWalk G a b) t (h : G.HasEdge b c t),
      (p'.append (.cons t h .nil)).support = p'.support ++ [c] :=
    fun p' _ _ ↦ by induction p' <;> simp [SmWalk.append, *]
  induction p with | nil => rfl | cons _ _ _ ih => simp [sapp, ih]
/-- Activity of an `SmWalk` given `Z` starting with incoming arrowhead flag `prevIn`. -/
def SmWalk.IsActiveFrom (G : SmDG V) (Z : Set V) : Bool → ∀ {u v : V}, SmWalk G u v → Prop
  | _, u, _, .nil => u ∉ G.funcDetClosure Z
  | prevIn, u, _, .cons t _ rest => (if prevIn && t.hasHeadAtSrc then
      ∃ w : V, ReflTransGen G.dirGraph.Adj u w ∧ (w ∈ Z ∨ {w} ∈ G.selSys)
    else u ∉ G.funcDetClosure Z) ∧ rest.IsActiveFrom G Z t.hasHeadAtDst
@[simp] lemma SmWalk.isActiveFrom_nil {G : SmDG V} {Z : Set V} {b : Bool} {u : V} :
    (SmWalk.nil : SmWalk G u u).IsActiveFrom G Z b ↔ u ∉ G.funcDetClosure Z := by rfl
@[simp] lemma SmWalk.isActiveFrom_cons {G : SmDG V} {Z : Set V} {b : Bool} {u v w : V}
    {t : SmEdgeType} {h : G.HasEdge u v t} {rest : SmWalk G v w} :
    (SmWalk.cons t h rest).IsActiveFrom G Z b ↔ (if b && t.hasHeadAtSrc then
      ∃ z : V, ReflTransGen G.dirGraph.Adj u z ∧ (z ∈ Z ∨ {z} ∈ G.selSys)
    else u ∉ G.funcDetClosure Z) ∧ rest.IsActiveFrom G Z t.hasHeadAtDst := by rfl
/-- An `SmWalk` is active given `Z` in `G` (`sm-separation_arXiv.tex`, Def. "sm-separation"). -/
def SmWalk.IsActive (G : SmDG V) (Z : Set V) {u v : V} (w : SmWalk G u v) : Prop :=
  w.IsActiveFrom G Z false
lemma SmWalk.isActive_def (G : SmDG V) (Z : Set V) {u v : V} (w : SmWalk G u v) :
    w.IsActive G Z = w.IsActiveFrom G Z false := by rfl
@[simp] lemma SmWalk.isActive_nil {G : SmDG V} {Z : Set V} {u : V} :
    (SmWalk.nil : SmWalk G u u).IsActive G Z ↔ u ∉ G.funcDetClosure Z := by rfl
lemma SmWalk.IsActive.start_notMem {G : SmDG V} {Z : Set V} {u v : V} {w : SmWalk G u v}
    (hw : w.IsActive G Z) : u ∉ G.funcDetClosure Z :=
  by cases w with | nil => exact hw | cons _ _ _ => exact hw.1
lemma SmWalk.IsActiveFrom.end_notMem {G : SmDG V} {Z : Set V} {b : Bool} {u v : V}
    {w : SmWalk G u v} (hw : w.IsActiveFrom G Z b) : v ∉ G.funcDetClosure Z :=
  by induction w generalizing b with | nil => exact hw | cons _ _ _ ih => exact ih hw.2
private def SmWalk.firstHeadAtSrc {G : SmDG V} : ∀ {u v : V}, SmWalk G u v → Bool
  | _, _, .nil => false | _, _, .cons t _ _ => t.hasHeadAtSrc
lemma SmWalk.IsActive.reverse {G : SmDG V} {Z : Set V} {u v : V} {w : SmWalk G u v}
    (hw : w.IsActive G Z) : w.reverse.IsActive G Z := by
  have rev_app : ∀ {a b c : V} (p : SmWalk G a b) (acc : SmWalk G a c),
      p.IsActiveFrom G Z acc.firstHeadAtSrc →
      (match acc with | .nil => True | .cons t₀ _ r₀ => r₀.IsActiveFrom G Z t₀.hasHeadAtDst) →
      (p.reverse.append acc).IsActiveFrom G Z false := fun p ↦ by induction p with
    | nil => intro acc hp ha; cases acc <;>
        [exact hp; exact ⟨by simpa [SmWalk.firstHeadAtSrc] using hp, ha⟩]
    | cons t h rest ih =>
      intro acc hp ha; rw [SmWalk.reverse_cons, SmWalk.append_assoc]
      refine ih (.cons t.toSym (SmDG.hasEdge_toSym_iff.mpr h) acc)
        (by simpa [SmWalk.firstHeadAtSrc] using hp.2) ?_
      cases acc with
      | nil => simpa [SmWalk.firstHeadAtSrc] using hp.1
      | cons t₀ _ _ =>
        simp only [SmWalk.isActiveFrom_cons, SmWalk.firstHeadAtSrc,
          SmEdgeType.hasHeadAtDst_toSym] at hp ⊢; rw [Bool.and_comm] at hp; exact ⟨hp.1, ha⟩
  simpa [SmWalk.isActive_def] using rev_app w .nil hw trivial
/-- Simple path in an smDG `G` from `u` to `v` (`sm-separation_arXiv.tex`, Def. "smDG path"). -/
structure SmPath (G : SmDG V) (u v : V) : Type u where
  /-- Underlying edge-labeled walk. -/ walk : SmWalk G u v
  /-- Distinctness of all visited vertices. -/ nodup : walk.support.Nodup
/-- Activity of an `SmPath` given `Z` in `G`. -/
def SmPath.IsActive {G : SmDG V} (Z : Set V) {u v : V} (p : SmPath G u v) : Prop :=
  p.walk.IsActive G Z
lemma SmPath.isActive_def {G : SmDG V} (Z : Set V) {u v : V} (p : SmPath G u v) :
    p.IsActive Z = p.walk.IsActive G Z := by rfl
/-- Reversal of an `SmPath`. -/
def SmPath.reverse {G : SmDG V} {u v : V} (p : SmPath G u v) : SmPath G v u :=
  ⟨p.walk.reverse, by rw [SmWalk.support_reverse, List.nodup_reverse]; exact p.nodup⟩
lemma SmPath.IsActive.reverse {G : SmDG V} {Z : Set V} {u v : V} {p : SmPath G u v}
    (hp : p.IsActive Z) : p.reverse.IsActive Z := SmWalk.IsActive.reverse hp
/-- sm-separation $X \perp_{sm} Y \mid Z$ in an smDG `G` (`sm-separation_arXiv.tex`). -/
def SmDG.IsSmSeparated (G : SmDG V) (X Y Z : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y → ∀ p : SmPath G x y, ¬ p.IsActive Z
lemma SmDG.isSmSeparated_def (G : SmDG V) (X Y Z : Set V) : G.IsSmSeparated X Y Z =
    (∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y → ∀ p : SmPath G x y, ¬ p.IsActive Z) := by rfl
@[simp] lemma SmDG.isSmSeparated_iff {G : SmDG V} {X Y Z : Set V} : G.IsSmSeparated X Y Z ↔
    ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y → ∀ p : SmPath G x y, ¬ p.IsActive Z := by rfl
@[symm] lemma SmDG.IsSmSeparated.symm {G : SmDG V} {X Y Z : Set V} (h : G.IsSmSeparated X Y Z) :
    G.IsSmSeparated Y X Z := fun _ hy _ hx p hp ↦ h hx hy p.reverse hp.reverse

/-! ### Lemma `le:selected-descendant` and equivalence with D-separation -/

private noncomputable abbrev CanV [Fintype V] (G : SmDG V) := G.canGraph.Vertex
private noncomputable abbrev CanAdj [Fintype V] (G : SmDG V) := G.canGraph.graph.Adj
private noncomputable abbrev CanI [Fintype V] (G : SmDG V) :=
  G.canGraph.graph.toSimpleGraphInclusive
private noncomputable abbrev CanC [Fintype V] (G : SmDG V) (Z : Set V) : Set (CanV G) :=
  CausalVertex.vis '' G.canGraph.funcDetClosure Z ∪ Set.range CausalVertex.sel

/-- Lemma `le:selected-descendant` (`sm-separation_arXiv.tex:97-108`): a visible vertex `v` is an
ancestor of `S` in `G.canGraph` iff `v` is an ancestor in `G` of some `A ∈ G.selSys`. -/
theorem vis_mem_ancestors_canGraph_sel_iff [Fintype V] (G : SmDG V) (v : V) :
    (.vis v) ∈ G.canGraph.ancestors (Set.range CausalVertex.sel) ↔
      ∃ A ∈ G.selSys, ∃ w ∈ A, ReflTransGen G.dirGraph.Adj v w := by
  rw [CausalGraph.mem_ancestors_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, rfl⟩, hreach⟩
    suffices h : ∀ {x : CanV G}, ReflTransGen (CanAdj G) x (.sel s) → ∀ u, x = .vis u →
        ∃ A ∈ G.selSys, ∃ w ∈ A, ReflTransGen G.dirGraph.Adj u w from h hreach v rfl
    intro x htr; induction htr using ReflTransGen.head_induction_on with
    | refl => rintro u hEq; exact nomatch hEq
    | @head _ b hab _ ih =>
      rintro u rfl; rcases b with v' | _ | s'
      · obtain ⟨A, hA, w, hwA, hw⟩ := ih v' rfl
        exact ⟨A, hA, w, hwA, .head (G.isOrdinaryEdge_iff.mp hab).1 hw⟩
      · exact hab.elim
      · refine ⟨{u}, ?_, u, rfl, .refl⟩; rcases s' with e | B
        exacts [(hab : u = e.1.1) ▸ (G.isSpecialEdge_iff.mp e.2).2.1,
          G.selSys.subset_mem (maxFaceMem B.2) (Set.singleton_subset_iff.mpr hab)]
  · rintro ⟨A, hA, w, hwA, hreach⟩
    have hSel1 (x) (hx : {x} ∈ G.selSys) : ∃ w' ∈ Set.range CausalVertex.sel,
        ReflTransGen (CanAdj G) (.vis x) w' :=
      let ⟨B, hB, hxB⟩ := G.selSys.exists_nonemptyMaxFaces_superset hx ⟨x, rfl⟩
      ⟨.sel (.inr ⟨B, hB⟩), ⟨_, rfl⟩, .single (hxB rfl)⟩
    induction hreach using ReflTransGen.head_induction_on with
    | refl => exact hSel1 w (G.selSys.subset_mem hA (Set.singleton_subset_iff.mpr hwA))
    | @head a b hab _ ih =>
      by_cases has : {a} ∈ G.selSys; · exact hSel1 a has
      obtain ⟨w', hw', hbw'⟩ := ih
      have hadj : CanAdj G (.vis a) (.vis b) := G.isOrdinaryEdge_iff.mpr ⟨hab, (has ·.1)⟩
      exact ⟨w', hw', .head hadj hbw'⟩
private lemma toInc_adj_iff {W : Type*} {D : Digraph W} {u v : W} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, fromRel_adj]
private lemma toInc_adj {W : Type*} {D : Digraph W} {x y : W} (hne : x ≠ y) (h : D.Adj x y) :
    D.toSimpleGraphInclusive.Adj x y := toInc_adj_iff.mpr ⟨hne, .inl h⟩
private lemma not_canAdj_marg [Fintype V] {G : SmDG V} (u) (m : G.canGraph.M) :
    ¬ CanAdj G u (.marg m) := by rcases u with _ | (_ | _) | (_ | _) <;> rcases m <;> exact id
private lemma not_canAdj_sel [Fintype V] {G : SmDG V} (s : G.canGraph.S) (w) :
    ¬ CanAdj G (.sel s) w := by rcases s <;> rcases w with _ | (_ | _) | (_ | _) <;> exact id
private lemma margInc [Fintype V] {G : SmDG V} {m : G.canGraph.M} {w : CanV G}
    (h : (CanI G).Adj (.marg m) w) : CanAdj G (.marg m) w :=
  (toInc_adj_iff.mp h).2.resolve_right (not_canAdj_marg _ _)
private lemma selInc [Fintype V] {G : SmDG V} {s : G.canGraph.S} {w : CanV G}
    (h : (CanI G).Adj w (.sel s)) : CanAdj G w (.sel s) :=
  (toInc_adj_iff.mp h).2.resolve_right (not_canAdj_sel _ _)
private lemma selVisFalse [Fintype V] {G : SmDG V} {s : G.canGraph.S} {w : V} :
    false = true ↔ CanAdj G (.sel s) (.vis w) := by simp [not_canAdj_sel]
private lemma margNotC [Fintype V] {G : SmDG V} {Z : Set V} (m : G.canGraph.M) :
    (.marg m : CanV G) ∉ CanC G Z := by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact nomatch h
private lemma pathLoop2 {W : Type*} {G : SimpleGraph W} {u v z : W} {h₁ : G.Adj u v}
    {h₂ : G.Adj v u} {q : G.Walk u z} (hp : (Walk.cons h₁ (.cons h₂ q)).IsPath) : False :=
  absurd (.tail _ q.start_mem_support) (List.nodup_cons.mp hp.support_nodup).1
private lemma canGraph_collider_anc_to_sm [Fintype V] (G : SmDG V) (Z : Set V) {a : V}
    (hAnc : (.vis a) ∈ G.canGraph.graph.ancestralClosure (CanC G Z))
    (hEnd : a ∈ Z ∨ a ∉ G.funcDetClosure Z) :
    ∃ w : V, ReflTransGen G.dirGraph.Adj a w ∧ (w ∈ Z ∨ {w} ∈ G.selSys) := by
  rcases hEnd with haZ | haNot; · exact ⟨a, .refl, .inl haZ⟩
  rw [Digraph.ancestralClosure_union, Set.mem_union] at hAnc; rcases hAnc with hVis | hSel
  · rw [Digraph.mem_ancestralClosure_iff] at hVis; obtain ⟨_, ⟨d, hd, rfl⟩, hreach⟩ := hVis
    have haNot' : a ∉ G.canGraph.funcDetClosure Z := by rwa [← smDG_funcDetClosure_eq_canGraph]
    suffices h : ∀ {x : CanV G}, ReflTransGen (CanAdj G) x (.vis d) → ∀ u, x = .vis u →
        u ∉ G.canGraph.funcDetClosure Z → ∃ z ∈ Z, ReflTransGen G.dirGraph.Adj u z from
      let ⟨z, hz, hrz⟩ := h hreach a rfl haNot'; ⟨z, hrz, .inl hz⟩
    intro x htr; induction htr using ReflTransGen.head_induction_on with
    | refl => rintro u hEq hu; exact absurd (CausalVertex.vis.inj hEq ▸ hd) hu
    | @head _ q hpq hqy ih =>
      rintro u rfl hu; rcases q with u' | _ | s
      · have huv := (G.isOrdinaryEdge_iff.mp hpq).1
        by_cases hu' : u' ∈ G.canGraph.funcDetClosure Z
        · cases hu' with
          | mem hz => exact ⟨u', hz, .single huv⟩
          | det _ _ hPa => exact absurd (hPa u hpq) hu
        · obtain ⟨z, hz, hrz⟩ := ih u' rfl hu'; exact ⟨z, hz, .head huv hrz⟩
      · exact hpq.elim
      · exact (hqy.cases_head.elim (nomatch ·) fun ⟨_, ha', _⟩ ↦ not_canAdj_sel s _ ha').elim
  · obtain ⟨A, hA, w, hwA, hreach⟩ :=
      (vis_mem_ancestors_canGraph_sel_iff G a).mp (CausalGraph.ancestors_def G.canGraph _ ▸ hSel)
    exact ⟨w, hreach, .inr (G.selSys.subset_mem hA (Set.singleton_subset_iff.mpr hwA))⟩
private lemma sm_anc_to_canGraph_anc [Fintype V] (G : SmDG V) (Z : Set V) {a w : V}
    (hreach : ReflTransGen G.dirGraph.Adj a w) (hw : w ∈ Z ∨ {w} ∈ G.selSys) :
    (.vis a) ∈ G.canGraph.graph.ancestralClosure (CanC G Z) := by
  have hSel (x) (hx : {x} ∈ G.selSys) :
      (.vis x) ∈ G.canGraph.graph.ancestralClosure (CanC G Z) := by
    rw [Digraph.ancestralClosure_union]; exact .inr (CausalGraph.ancestors_def G.canGraph _ ▸
      (vis_mem_ancestors_canGraph_sel_iff G x).mpr ⟨{x}, hx, x, rfl, .refl⟩)
  induction hreach using ReflTransGen.head_induction_on with
  | refl => exact hw.elim (fun hwZ ↦ Digraph.subset_ancestralClosure _ _ (.inl
      ⟨w, CausalGraph.subset_funcDetClosure _ _ hwZ, rfl⟩)) (hSel w)
  | @head u v huv _ ih =>
    by_cases hus : {u} ∈ G.selSys; · exact hSel u hus
    have hadj : CanAdj G (.vis u) (.vis v) := G.isOrdinaryEdge_iff.mpr ⟨huv, (hus ·.1)⟩
    exact G.canGraph.graph.isAncestral_ancestralClosure _ hadj ih
private def CanIntActive [Fintype V] (G : SmDG V) (Z : Set V) {u v : CanV G}
    (p : (CanI G).Walk u v) : Prop := ∀ k, k + 1 < p.length →
  (CanAdj G (p.getVert k) (p.getVert (k + 1)) ∧ CanAdj G (p.getVert (k + 2)) (p.getVert (k + 1)) →
    p.getVert (k + 1) ∈ G.canGraph.graph.ancestralClosure (CanC G Z)) ∧
  (¬ (CanAdj G (p.getVert k) (p.getVert (k + 1)) ∧
    CanAdj G (p.getVert (k + 2)) (p.getVert (k + 1))) → p.getVert (k + 1) ∉ CanC G Z)
private lemma CanIntActive.rev [Fintype V] {G : SmDG V} {Z : Set V} {x y} {p : (CanI G).Walk x y}
    (hp : CanIntActive G Z p) : CanIntActive G Z p.reverse := fun k hk ↦ by
  rw [Walk.length_reverse] at hk
  simp only [Walk.getVert_reverse, show p.length - k = p.length - (k + 2) + 2 by omega,
    show p.length - (k + 1) = p.length - (k + 2) + 1 by omega]
  obtain ⟨hcol, hnon⟩ := hp (p.length - (k + 2)) (by omega)
  exact ⟨fun h ↦ hcol ⟨h.2, h.1⟩, fun h ↦ hnon fun hc ↦ h ⟨hc.2, hc.1⟩⟩
private lemma CanIntActive.cons_shift [Fintype V] {G : SmDG V} {Z : Set V}
    {u w z : CanV G} {hu : (CanI G).Adj u w} {p : (CanI G).Walk w z}
    (hp : CanIntActive G Z (.cons hu p)) : CanIntActive G Z p :=
  fun k hk ↦ hp (k + 1) (by simp only [Walk.length_cons] at hk ⊢; omega)
private lemma canIntActive_nonVis [Fintype V] {G : SmDG V} {Z : Set V} {u v : CanV G}
    (p : (CanI G).Walk u v) (hNV : ∀ k, k + 1 < p.length → ∀ a : V, p.getVert (k + 1) ≠ .vis a) :
    CanIntActive G Z p := fun k hk ↦ by
  rcases hv : p.getVert (k + 1) with a | m | s
  · exact (hNV k hk a hv).elim
  · exact ⟨fun ⟨ha, _⟩ ↦ (not_canAdj_marg _ _ ha).elim, fun _ ↦ margNotC m⟩
  · exact ⟨fun _ ↦ Digraph.subset_ancestralClosure _ _ (.inr ⟨s, rfl⟩), fun hno ↦ (hno
      ⟨selInc (hv ▸ p.adj_getVert_succ (by omega : k < p.length)),
        selInc (hv ▸ (p.adj_getVert_succ (by omega : k + 1 < p.length)).symm)⟩).elim⟩
private lemma canIntActive_append [Fintype V] {G : SmDG V} {Z : Set V} {u v z : CanV G}
    {p₁ : (CanI G).Walk u v} {p₂ : (CanI G).Walk v z} (hp₁ : CanIntActive G Z p₁)
    (hp₂ : CanIntActive G Z p₂) (hpos : 0 < p₁.length) (hmid : 0 < p₂.length →
      (CanAdj G (p₁.getVert (p₁.length - 1)) v ∧ CanAdj G (p₂.getVert 1) v →
        v ∈ G.canGraph.graph.ancestralClosure (CanC G Z)) ∧
      (¬ (CanAdj G (p₁.getVert (p₁.length - 1)) v ∧ CanAdj G (p₂.getVert 1) v) → v ∉ CanC G Z)) :
    CanIntActive G Z (p₁.append p₂) := fun k hk ↦ by
  have gL (m) (hm : m ≤ p₁.length) : (p₁.append p₂).getVert m = p₁.getVert m := by
    simp [Walk.getVert_append', hm]
  have gR (m) (hm : p₁.length ≤ m) : (p₁.append p₂).getVert m = p₂.getVert (m - p₁.length) := by
    simp [Walk.getVert_append, Nat.not_lt_of_ge hm]
  rw [Walk.length_append] at hk; rcases lt_trichotomy (k + 1) p₁.length with hlt | heq | hgt
  · rw [gL _ (by omega), gL _ (by omega), gL _ (by omega)]; exact hp₁ k hlt
  · rw [gL _ (by omega), gL _ (by omega), gR _ (by omega), heq, p₁.getVert_length,
      show k + 2 - p₁.length = 1 by omega, show k = p₁.length - 1 by omega]; exact hmid (by omega)
  · rw [gR _ (by omega), gR _ (by omega), gR _ (by omega), show k + 1 - p₁.length =
      k - p₁.length + 1 by omega, show k + 2 - p₁.length = k - p₁.length + 2 by omega]
    exact hp₂ (k - p₁.length) (by omega)
private lemma expand_dirFwd [Fintype V] {G : SmDG V} (hLift : G.IsLiftable) (Z : Set V)
    {a b : V} (hab : G.dirGraph.Adj a b) : ∃ p : (CanI G).Walk (.vis a) (.vis b),
      0 < p.length ∧ CanIntActive G Z p ∧ (false = true ↔ CanAdj G (p.getVert 1) (.vis a)) ∧
      (CanAdj G (p.getVert (p.length - 1)) (.vis b) ↔ true = true) := by
  have hAcy := SmDG.isLiftable_iff.mp hLift; by_cases hsp : {a} ∈ G.selSys ∧ {b} ∈ G.margSys
  · let e : G.SpecialEdgeType := ⟨(a, b), G.isSpecialEdge_iff.mpr ⟨hab, hsp.1, hsp.2⟩⟩
    have h1 : CanAdj G (.vis a) (.sel (.inl e)) := rfl
    have h2 : CanAdj G (.marg (.inl e)) (.sel (.inl e)) := rfl
    have h3 : CanAdj G (.marg (.inl e)) (.vis b) := rfl
    refine ⟨.cons (toInc_adj (by simp) h1) (.cons (toInc_adj (by simp) h2).symm
        (.cons (toInc_adj (by simp) h3) .nil)), by simp,
      canIntActive_nonVis _ (fun k hk _ ↦ by
        rcases k with _ | _ | _ <;> first | (simp; done) | (simp at hk; omega)),
      by dsimp; exact selVisFalse, ⟨fun _ ↦ rfl, fun _ ↦ by dsimp; exact h3⟩⟩
  · have hord : CanAdj G (.vis a) (.vis b) := G.isOrdinaryEdge_iff.mpr ⟨hab, hsp⟩
    exact ⟨.cons (toInc_adj (hAcy.isLoopless.ne_of_adj hord) hord) .nil, by simp,
      fun _ hk ↦ by simp at hk, ⟨Bool.noConfusion, (hAcy.isOriented.not_adj_symm hord · |>.elim)⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ hord⟩⟩
private lemma expand_edge [Fintype V] {G : SmDG V} (hLift : G.IsLiftable) (Z : Set V)
    {u v : V} {t : SmEdgeType} (he : G.HasEdge u v t) : ∃ p : (CanI G).Walk (.vis u) (.vis v),
      0 < p.length ∧ CanIntActive G Z p ∧
      (t.hasHeadAtSrc = true ↔ CanAdj G (p.getVert 1) (.vis u)) ∧
      (CanAdj G (p.getVert (p.length - 1)) (.vis v) ↔ t.hasHeadAtDst = true) := by
  cases t with
  | dirFwd => exact expand_dirFwd hLift Z he
  | dirBwd =>
    obtain ⟨p, hlen, hp, hsrc, hdst⟩ := expand_dirFwd hLift Z he
    refine ⟨p.reverse, by simp [hlen], hp.rev,
      by simp only [Walk.getVert_reverse, Nat.sub_one]; exact hdst.symm,
      by simp only [Walk.length_reverse, Walk.getVert_reverse,
        show p.length - (p.length - 1) = 1 by omega]; exact hsrc.symm⟩
  | bidir =>
    obtain ⟨A₀, hA₀, huA₀, hvA₀⟩ := he
    obtain ⟨A, hA, huvA⟩ := G.margSys.exists_nonemptyMaxFaces_superset
      (G.margSys.subset_mem hA₀ (Set.pair_subset huA₀ hvA₀)) ⟨u, by simp⟩
    have h1 : CanAdj G (.marg (.inr ⟨A, hA⟩)) (.vis u) := huvA (by simp)
    have h2 : CanAdj G (.marg (.inr ⟨A, hA⟩)) (.vis v) := huvA (by simp)
    exact ⟨.cons (toInc_adj (by simp) h1).symm (.cons (toInc_adj (by simp) h2) .nil), by simp,
      canIntActive_nonVis _ (fun k hk ↦ by cases k <;> [simp; simp at hk]),
      by dsimp; exact ⟨⟨fun _ ↦ h1, fun _ ↦ rfl⟩, ⟨fun _ ↦ rfl, fun _ ↦ h2⟩⟩⟩
  | undir =>
    obtain ⟨B₀, hB₀, huB₀, hvB₀⟩ := he
    obtain ⟨B, hB, huvB⟩ := G.selSys.exists_nonemptyMaxFaces_superset
      (G.selSys.subset_mem hB₀ (Set.pair_subset huB₀ hvB₀)) ⟨u, by simp⟩
    have h1 : CanAdj G (.vis u) (.sel (.inr ⟨B, hB⟩)) := huvB (by simp)
    have h2 : CanAdj G (.vis v) (.sel (.inr ⟨B, hB⟩)) := huvB (by simp)
    exact ⟨.cons (toInc_adj (by simp) h1) (.cons (toInc_adj (by simp) h2).symm .nil), by simp,
      canIntActive_nonVis _ (fun k hk ↦ by cases k <;> [simp; simp at hk]),
      by dsimp; exact selVisFalse,
      ⟨fun h ↦ (not_canAdj_sel _ _ (by simpa using h)).elim, Bool.noConfusion⟩⟩
private lemma walk_isActive_expand [Fintype V] {G : SmDG V} (hLift : G.IsLiftable) {Z : Set V}
    {prevIn : Bool} {a y : V} (q : SmWalk G a y) (hq : q.IsActiveFrom G Z prevIn) :
    ∃ p : (CanI G).Walk (.vis a) (.vis y), CanIntActive G Z p ∧
      (match q with | .nil => p = .nil | .cons _ _ _ => 0 < p.length ∧
        (q.firstHeadAtSrc = true ↔ CanAdj G (p.getVert 1) (.vis a))) := by
  induction q generalizing prevIn with
  | nil => exact ⟨.nil, (fun _ hk ↦ by simp at hk), rfl⟩
  | @cons u v y t he rest ih =>
    obtain ⟨p₂, hp₂, hs₂⟩ := ih hq.2
    obtain ⟨p₁, hlen₁, hp₁, hsrc, hend⟩ := expand_edge hLift Z he
    refine ⟨p₁.append p₂, canIntActive_append hp₁ hp₂ hlen₁ fun hlen₂ ↦ ?_, by simp; omega, ?_⟩
    · cases rest with | nil => subst hs₂; simp at hlen₂ | cons t₂ _ _ =>
        have hfirst := hs₂.2; have hact := hq.2; dsimp only [SmWalk.firstHeadAtSrc] at hfirst
        rw [SmWalk.isActiveFrom_cons] at hact; refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun hno hmem ↦ ?_⟩
        · rw [hend.mp ha, hfirst.mpr hb, Bool.and_self] at hact; simp only [↓reduceIte] at hact
          exact sm_anc_to_canGraph_anc G Z hact.1.choose_spec.1 hact.1.choose_spec.2
        · rcases hmem with ⟨v', hv', hEq⟩ | ⟨_, hEq⟩; swap; · exact nomatch hEq
          cases hEq; rw [← smDG_funcDetClosure_eq_canGraph] at hv'
          rw [ite_eq_right_iff.mpr fun h ↦ (hno ⟨hend.mpr (Bool.and_eq_true _ _ |>.mp h).1,
            hfirst.mp (Bool.and_eq_true _ _ |>.mp h).2⟩).elim] at hact; exact hact.1 hv'
    · simpa [SmWalk.firstHeadAtSrc, Walk.getVert_append', show 1 ≤ p₁.length by omega] using hsrc
private lemma canGraph_col_of_notC [Fintype V] {G : SmDG V} {Z : Set V} {w : CanV G} {b : V}
    (hwb : CanAdj G w (.vis b)) (hwC : w ∉ CanC G Z) : b ∈ Z ∨ b ∉ G.funcDetClosure Z := by
  by_cases hb : b ∈ G.funcDetClosure Z; swap; · exact .inr hb
  rw [smDG_funcDetClosure_eq_canGraph] at hb; cases hb with
  | mem hz => exact .inl hz
  | det hM hS hPa => cases w with
    | vis u => exact absurd (hPa u hwb) fun h ↦ hwC (.inl ⟨u, h, rfl⟩)
    | marg m => exact absurd hwb (hM m) | sel s => exact absurd hwb (hS s)
private def ContractPrev [Fintype V] (G : SmDG V) (Z : Set V) (prevIn : Bool)
    {a y : V} (p : (CanI G).Walk (.vis a) (.vis y)) : Prop :=
  match prevIn, p with
  | false, _ => (.vis a) ∉ CanC G Z | true, .nil => True
  | true, @Walk.cons _ _ _ u₁ _ _ _ => (CanAdj G u₁ (.vis a) →
      (.vis a) ∈ G.canGraph.graph.ancestralClosure (CanC G Z) ∧ (a ∈ Z ∨ a ∉ G.funcDetClosure Z))
      ∧ (¬ CanAdj G u₁ (.vis a) → (.vis a) ∉ CanC G Z)
private lemma walk_isActive_contract [Fintype V] {G : SmDG V} (hLift : G.IsLiftable) (Z : Set V) :
    ∀ n : ℕ, ∀ (prevIn : Bool) {a y : V} (p : (CanI G).Walk (.vis a) (.vis y)), p.length = n →
      p.IsPath → CanIntActive G Z p → (.vis y) ∉ CanC G Z →
      ContractPrev G Z prevIn p → ∃ q : SmWalk G a y,
        q.IsActiveFrom G Z prevIn ∧ q.support.Nodup ∧
        (∀ v ∈ q.support, CausalVertex.vis v ∈ p.support) := by
  intro n; have hOri := (SmDG.isLiftable_iff.mp hLift).isOriented
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro prevIn a y p hlen hpath hp hy hprev; cases p with
    | nil => exact ⟨.nil, fun hm ↦ hy (.inl ⟨_, smDG_funcDetClosure_eq_canGraph G Z ▸ hm, rfl⟩),
        by simp, by simp⟩
    | @cons _ v₁ _ h₁ p₁ =>
      have ha_not_p1 : (.vis a) ∉ p₁.support := (List.nodup_cons.mp hpath.support_nodup).1
      have step : ∀ {b : V} (t : SmEdgeType), G.HasEdge a b t → (t.hasHeadAtSrc = true ↔
          CanAdj G v₁ (.vis a)) → ∀ {u_prev} {hl : (CanI G).Adj u_prev (.vis b)}
          (p' : (CanI G).Walk (.vis b) (.vis y)), p'.length < n → p'.IsPath →
          CanIntActive G Z (.cons hl p') → (∀ x ∈ p'.support, x ∈ p₁.support) →
          (t.hasHeadAtDst = true ↔ CanAdj G u_prev (.vis b)) →
          (CanAdj G u_prev (.vis b) → u_prev ∉ CanC G Z) → ∃ q : SmWalk G a y,
            q.IsActiveFrom G Z prevIn ∧ q.support.Nodup ∧
            (∀ v ∈ q.support, CausalVertex.vis v ∈ (Walk.cons h₁ p₁).support) :=
        fun {b} t he ht {u_prev} {hl} p' hlt hp'_path hstep h_sub hnh huC ↦ by
          have ha_act : if prevIn && t.hasHeadAtSrc then ∃ w, ReflTransGen G.dirGraph.Adj a w ∧
              (w ∈ Z ∨ {w} ∈ G.selSys) else a ∉ G.funcDetClosure Z := by
            by_cases hc : (prevIn && t.hasHeadAtSrc) = true
            · rcases Bool.and_eq_true _ _ |>.mp hc with ⟨rfl, hts⟩
              simpa [hc] using canGraph_collider_anc_to_sm G Z
                (hprev.1 (ht.mp hts)).1 (hprev.1 (ht.mp hts)).2
            · simp only [hc]; refine fun hm ↦ (?_ : (.vis a) ∉ CanC G Z)
                  (.inl ⟨_, smDG_funcDetClosure_eq_canGraph G Z ▸ hm, rfl⟩)
              cases prevIn; exacts [hprev, hprev.2 fun h ↦ hc (by simp [ht.mpr h])]
          have hprev' : ContractPrev G Z t.hasHeadAtDst p' := by
            cases p' with | nil => cases t.hasHeadAtDst <;> [exact hy; trivial] | cons _ _ => ?_
            have h0 := hstep 0 (by simp)
            simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h0
            cases hdst : t.hasHeadAtDst
            · exact h0.2 fun ⟨hpa, _⟩ ↦ by simp [hnh.mpr hpa] at hdst
            · exact ⟨fun hw ↦ ⟨h0.1 ⟨hnh.mp hdst, hw⟩, canGraph_col_of_notC (hnh.mp hdst)
                (huC (hnh.mp hdst))⟩, fun hnw ↦ h0.2 fun h ↦ hnw h.2⟩
          obtain ⟨q', hq'act, hq'nodup, hq'sub⟩ :=
            ih p'.length hlt t.hasHeadAtDst p' rfl hp'_path hstep.cons_shift hy hprev'
          exact ⟨.cons t he q', ⟨ha_act, hq'act⟩, List.nodup_cons.mpr ⟨fun haq ↦
              ha_not_p1 (h_sub _ (hq'sub a haq)), hq'nodup⟩, fun v hv ↦ (List.mem_cons.mp hv).elim
              (· ▸ List.mem_cons_self) (.tail _ <| h_sub _ <| hq'sub v ·)⟩
      have hadj1 := toInc_adj_iff.mp h₁; rcases v₁ with b | (e | A) | (e | B)
      · rcases hadj1.2 with hab | hba
        · exact step .dirFwd (G.isOrdinaryEdge_iff.mp hab).1
            ⟨Bool.noConfusion, (hOri.not_adj_symm hab · |>.elim)⟩ p₁ (by simp [← hlen])
            hpath.of_cons hp (fun _ ↦ id) ⟨fun _ ↦ hab, fun _ ↦ rfl⟩
            fun _ ↦ by cases prevIn <;> [exact hprev; exact hprev.2 (hOri.not_adj_symm hab)]
        · exact step .dirBwd (G.isOrdinaryEdge_iff.mp hba).1 ⟨fun _ ↦ hba, fun _ ↦ rfl⟩ p₁
            (by simp [← hlen]) hpath.of_cons hp (fun _ ↦ id) ⟨Bool.noConfusion,
            (hOri.not_adj_symm hba · |>.elim)⟩ (hOri.not_adj_symm hba · |>.elim)
      · have hma := hadj1.2.resolve_left (not_canAdj_marg _ _)
        cases p₁ with | @cons _ v₂ _ h₂ p₂ =>
        have k := margInc h₂; rcases v₂ with b | (_ | _) | (e' | _) <;> try exact k.elim
        · cases (hma : a = e.1.2).trans (k : b = e.1.2).symm; exact (pathLoop2 hpath).elim
        · cases (k : e = e'); cases p₂ with | @cons _ v₃ _ h₃ p₃ =>
          have k' := selInc h₃.symm; rcases v₃ with b | (e'' | _) | (_ | _) <;> try exact k'.elim
          · exact step .dirBwd ((hma : a = e.1.2) ▸ (k' : b = e.1.1) ▸
              (G.isSpecialEdge_iff.mp e.2).1) ⟨fun _ ↦ hma, fun _ ↦ rfl⟩ p₃
              (by simp [← hlen]; omega) hpath.of_cons.of_cons.of_cons hp.cons_shift.cons_shift
              (fun _ h ↦ .tail _ (.tail _ h)) selVisFalse (not_canAdj_sel _ _ · |>.elim)
          · cases (k' : e'' = e); exact (pathLoop2 hpath.of_cons).elim
      · have hAa := hadj1.2.resolve_left (not_canAdj_marg _ _)
        cases p₁ with | @cons _ v₂ _ h₂ p₂ =>
        have k := margInc h₂; rcases v₂ with b | (_ | _) | (_ | _) <;> try exact k.elim
        exact step .bidir ⟨A.1, maxFaceMem A.2, hAa, k⟩ ⟨fun _ ↦ hAa, fun _ ↦ rfl⟩ p₂
          (by simp [← hlen]) hpath.of_cons.of_cons hp.cons_shift (fun _ ↦ .tail _)
          ⟨fun _ ↦ k, fun _ ↦ rfl⟩ fun _ ↦ margNotC _
      · have has := hadj1.2.resolve_right (not_canAdj_sel _ _)
        cases p₁ with | @cons _ v₂ _ h₂ p₂ =>
        have k := selInc h₂.symm; rcases v₂ with b | (e' | _) | (_ | _) <;> try exact k.elim
        · cases (has : a = e.1.1).trans (k : b = e.1.1).symm; exact (pathLoop2 hpath).elim
        · cases (k : e' = e); cases p₂ with | @cons _ v₃ _ h₃ p₃ =>
          have k' := margInc h₃; rcases v₃ with b | (_ | _) | (e'' | _) <;> try exact k'.elim
          · exact step .dirFwd ((has : a = e.1.1) ▸ (k' : b = e.1.2) ▸
              (G.isSpecialEdge_iff.mp e.2).1) selVisFalse p₃ (by simp [← hlen]; omega)
              hpath.of_cons.of_cons.of_cons hp.cons_shift.cons_shift
              (fun _ h ↦ .tail _ (.tail _ h)) ⟨fun _ ↦ k', fun _ ↦ rfl⟩ fun _ ↦ margNotC _
          · cases (k' : e = e''); exact (pathLoop2 hpath.of_cons).elim
      · have haB := hadj1.2.resolve_right (not_canAdj_sel _ _)
        cases p₁ with | @cons _ v₂ _ h₂ p₂ =>
        have k := selInc h₂.symm; rcases v₂ with b | (_ | _) | (_ | _) <;> try exact k.elim
        exact step .undir ⟨B.1, maxFaceMem B.2, haB, k⟩ selVisFalse p₂ (by simp [← hlen])
          hpath.of_cons.of_cons hp.cons_shift (fun _ ↦ .tail _) selVisFalse
          (not_canAdj_sel _ _ · |>.elim)

/-- Equivalence theorem (`sm-separation_arXiv.tex:113-118`): for any liftable smDG `G` and
vertex sets `X, Y, Z : Set V`, `G.IsSmSeparated X Y Z ↔ G.canGraph.IsCapDSeparated X Y Z`. -/
theorem isSmSeparated_iff_canGraph_isCapDSeparated [Fintype V] {G : SmDG V} (hLift : G.IsLiftable)
    (X Y Z : Set V) : G.IsSmSeparated X Y Z ↔ G.canGraph.IsCapDSeparated X Y Z := by
  classical
  have hAcyclic := SmDG.isLiftable_iff.mp hLift
  rw [SmDG.isSmSeparated_iff, CausalGraph.isCapDSeparated_iff,
    hAcyclic.dSeparated_iff_forall_not_isActiveWalk]
  refine ⟨fun hSm ↦ ?_, fun hD _ hx _ hy q hq ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p hp
    obtain ⟨p', hp', hpath'⟩ := hAcyclic.exists_isActiveTrail_of_isActiveWalk (p := p) hp
    obtain ⟨q, hqact, hqnodup, _⟩ :=
      walk_isActive_contract hLift Z p'.length false p' rfl hpath' hp'.2.2 hp'.2.1 hp'.1
    exact hSm hx hy ⟨q, hqnodup⟩ hqact
  · obtain ⟨p, hp, _⟩ := walk_isActive_expand hLift q.walk hq
    refine hD ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ p ⟨?_, ?_, hp⟩
    · rintro (⟨_, hm, h⟩ | ⟨_, h⟩); exacts [SmWalk.IsActive.start_notMem hq
        (CausalVertex.vis.inj h ▸ smDG_funcDetClosure_eq_canGraph G Z ▸ hm), nomatch h]
    · rintro (⟨_, hm, h⟩ | ⟨_, h⟩); exacts [SmWalk.IsActiveFrom.end_notMem hq
        (CausalVertex.vis.inj h ▸ smDG_funcDetClosure_eq_canGraph G Z ▸ hm), nomatch h]

/-! ### Markov conditional independence soundness on `smoDist P` -/

private def causalConfigEquiv {G : CausalGraph V} {α : V → Type v} [∀ a, Fintype (α a)]
    (P : CausalParam G α) :
    ((∀ a, α a) × (∀ m, P.αM m) × (∀ s, P.αS s)) ≃ (∀ w : G.Vertex, P.vertexSpace w) where
  toFun t := P.mkAssign t.1 t.2.1 t.2.2
  invFun y := (fun a ↦ (y (.vis a)).down, fun m ↦ y (.marg m), fun s ↦ y (.sel s))
  left_inv t := by ext x <;> simp [P.mkAssign_vis, P.mkAssign_marg, P.mkAssign_sel]
  right_inv y := by funext w; cases w <;> simp
private lemma funcDetEq [Fintype V] {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam D.toCausalGraph α) {Z : Set V}
    {y z : ∀ w : D.Vertex, P.vertexSpace w} (hy : bayesianJointDist D.graph P.K y ≠ 0)
    (hz : bayesianJointDist D.graph P.K z ≠ 0) (hZ : ∀ a ∈ Z, y (.vis a) = z (.vis a)) :
    ∀ v ∈ D.toCausalGraph.funcDetClosure Z, y (.vis v) = z (.vis v) := by
  have hv : ∀ {w}, bayesianJointDist D.graph P.K w ≠ 0 → ∀ a : V,
      (w (.vis a)).down = P.visFun a (fun u : D.graph.inNeighborSet (.vis a) ↦ w u.1) :=
    fun hw a ↦ by
      have h := Finset.prod_ne_zero_iff.mp (by simpa [bayesianJointDist_apply] using hw)
        (CausalVertex.vis a) (Finset.mem_univ _)
      rw [P.K_vis_apply] at h; by_contra hne; exact h (indEq_of_ne hne)
  intro v hmem; induction hmem with | mem ha => exact hZ _ ha | @det v hM hS _ ih =>
    refine ULift.ext ?_; rw [hv hy v, hv hz v]; congr 1; funext ⟨u, hu⟩
    rw [Digraph.mem_inNeighborSet_iff] at hu
    rcases u with a | m | s; exacts [ih a hu, (hM m hu).elim, (hS s hu).elim]
private lemma cylMarg_eq [Fintype V] {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam D.toCausalGraph α) (hpos : 0 < smoSelProb P)
    (T : Set V) (xV : ∀ a, α a) (xM₀ : ∀ m, P.αM m) :
    cylinderMarginal (bayesianJointDist D.graph P.K)
        (CausalVertex.vis '' T ∪ Set.range CausalVertex.sel) (P.mkAssign xV xM₀ P.zeroS) =
      smoSelProb P * cylinderMarginal (smoDist P) T xV := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum,
    ← Fintype.sum_equiv (causalConfigEquiv P) _ _ fun _ ↦ rfl]
  simp only [Fintype.sum_prod_type]; rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun yV _ ↦ ?_
  have hcond (yM yS) : (∀ w ∈ CausalVertex.vis '' T ∪ Set.range CausalVertex.sel,
      causalConfigEquiv P (yV, yM, yS) w = P.mkAssign xV xM₀ P.zeroS w) ↔
      (∀ a ∈ T, yV a = xV a) ∧ yS = P.zeroS :=
    ⟨fun h ↦ ⟨fun a ha ↦ by simpa [causalConfigEquiv] using h (.vis a) (.inl ⟨a, ha, rfl⟩),
        funext fun s ↦ by simpa [causalConfigEquiv] using h (.sel s) (.inr ⟨s, rfl⟩)⟩,
      fun ⟨hT, hS⟩ w hw ↦ by
        rcases hw with ⟨a, ha, rfl⟩ | ⟨s, rfl⟩ <;> simp [causalConfigEquiv, *]⟩
  by_cases hT : ∀ a ∈ T, yV a = xV a
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hT).elim, smoDist_apply, mul_div_cancel₀ _ hpos.ne',
      smoJointWeight_def, tsum_fintype]
    refine Finset.sum_congr rfl fun yM _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem P.zeroS (Finset.mem_univ _) fun yS _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ (hne ((hcond yM yS).mp h).2).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ((hcond yM P.zeroS).mpr ⟨hT, rfl⟩)).elim]; rfl
  · simp only [ite_eq_right_iff.mpr fun h ↦ (hT h).elim, mul_zero]
    exact Finset.sum_eq_zero fun yM _ ↦ Finset.sum_eq_zero fun yS _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hT ((hcond yM yS).mp h).1).elim
private lemma cylMarg_funcDet [Fintype V] {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam D.toCausalGraph α) {Z : Set V} (T : Set V)
    {y₁ : ∀ w, P.vertexSpace w} (hy₁ : bayesianJointDist D.graph P.K y₁ ≠ 0) {xHatV : ∀ a, α a}
    (hxHat : ∀ v ∈ D.toCausalGraph.funcDetClosure Z, ULift.up (xHatV v) = y₁ (.vis v))
    (xM₀ : ∀ m, P.αM m) :
    cylinderMarginal (bayesianJointDist D.graph P.K) (CausalVertex.vis ''
        (T ∪ D.toCausalGraph.funcDetClosure Z) ∪ Set.range CausalVertex.sel)
        (P.mkAssign xHatV xM₀ P.zeroS) = cylinderMarginal (bayesianJointDist D.graph P.K)
      (CausalVertex.vis '' (T ∪ Z) ∪ Set.range CausalVertex.sel)
      (P.mkAssign xHatV xM₀ P.zeroS) := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy0 : bayesianJointDist D.graph P.K y = 0; · simp only [hy0, ite_self]
  refine ite_congr (propext ⟨fun h w hw ↦ h w ?_, fun h w hw ↦ ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rcases hw with ⟨a, ha, rfl⟩ | ⟨s, rfl⟩; exacts [.inl ⟨a, ha.elim .inl fun hz ↦
      .inr (CausalGraph.subset_funcDetClosure _ _ hz), rfl⟩, .inr ⟨s, rfl⟩]
  · rcases hw with ⟨a, haT | haZ', rfl⟩ | ⟨s, rfl⟩
    · exact h (.vis a) (.inl ⟨a, .inl haT, rfl⟩)
    · rw [funcDetEq P hy0 hy₁ (fun z hz ↦ (h (.vis z) (.inl ⟨z, .inr hz, rfl⟩)).trans
          (by simp [hxHat z (CausalGraph.subset_funcDetClosure _ _ hz)])) a haZ',
        ← hxHat a haZ', P.mkAssign_vis]
    · exact h (.sel s) (.inr ⟨s, rfl⟩)

/-- Soundness of D-separation (`IsCapDSeparated`) for conditional independence in `smoDist P`
(`sm-separation_arXiv.tex:174-178`). -/
theorem CausalDAG.isCapDSeparated_implies_configCondIndep [Fintype V] (D : CausalDAG V)
    {α : V → Type v} [∀ a, Fintype (α a)] [Fintype (∀ a, α a)] (P : CausalParam D.toCausalGraph α)
    (hpos : 0 < smoSelProb P) {X Y Z : Set V} (hXY : Disjoint X Y)
    (hSep : D.toCausalGraph.IsCapDSeparated X Y Z) :
    ProbabilityTheory.configCondIndep
      (isProbMass_iff_isProbDist.mp (isProbMass_smoDist hpos)) X Y Z := by
  classical
  obtain ⟨xV₀, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((by rw [smoSelProb_def, tsum_fintype] : smoSelProb P = ∑ x, smoJointWeight P x) ▸ hpos.ne')
  have _ : ∀ a, Nonempty (α a) := fun a ↦ ⟨xV₀ a⟩
  let Z' := D.toCausalGraph.funcDetClosure Z; let pFull := bayesianJointDist D.graph P.K
  have hpFull := isProbDist_bayesianJointDist D.acyclic P.isCPT
  have hCI_full := (isDirectedGlobalMarkov_configCondIndep_iff_forall_dSeparated hpFull _).mp
    (HasBayesianFactorization.isDirectedGlobalMarkov hpFull D.acyclic ⟨P.K, P.isCPT, rfl⟩) hSep
  let hsmo := isProbMass_iff_isProbDist.mp (isProbMass_smoDist hpos)
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint hsmo hXY]; intro xV
  have hmono0 {B} (hA : cylinderMarginal (smoDist P) B xV = 0) (hAB : B ⊆ X ∪ Y ∪ Z) :=
    le_antisymm ((cylinderMarginal_mono_subset hsmo.nonneg hAB xV).trans_eq hA)
      (cylinderMarginal_nonneg hsmo.nonneg (X ∪ Y ∪ Z) xV)
  by_cases hXZ0 : cylinderMarginal (smoDist P) (X ∪ Z) xV = 0
  · simp [hmono0 hXZ0 (fun _ ha ↦ ha.elim (.inl ∘ .inl) .inr), hXZ0]
  by_cases hYZ0 : cylinderMarginal (smoDist P) (Y ∪ Z) xV = 0
  · simp [hmono0 hYZ0 (fun _ ha ↦ ha.elim (.inl ∘ .inr) .inr), hYZ0]
  have hpos_lift {S : Set V} (hS0 : cylinderMarginal (smoDist P) S xV ≠ 0) :
      ∃ yV yM, (∀ a ∈ S, yV a = xV a) ∧ pFull (P.mkAssign yV yM P.zeroS) ≠ 0 := by
    rw [cylinderMarginal_eq_sum] at hS0
    obtain ⟨yV, _, hyV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    split_ifs at hyV with hS; swap; · exact (hyV rfl).elim
    have h0 : smoJointWeight P yV ≠ 0 := fun hw0 ↦ hyV (by simp [smoDist_apply, hw0])
    rw [smoJointWeight_def, tsum_fintype] at h0
    obtain ⟨yM, _, hyM⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0; exact ⟨yV, yM, hS, hyM⟩
  obtain ⟨y₁V, y₁M, hy₁, hy₁_pos⟩ := hpos_lift hXZ0
  obtain ⟨y₂V, _, hy₂, hy₂_pos⟩ := hpos_lift hYZ0
  have hZ'_y12 : ∀ v ∈ Z', y₁V v = y₂V v := fun v hv ↦ by
    simpa using funcDetEq P hy₁_pos hy₂_pos
      (fun a ha ↦ by simp [hy₁ a (.inr ha), hy₂ a (.inr ha)]) v hv
  let xHatV : ∀ a, α a := fun a ↦ if a ∈ Z' then y₁V a else xV a
  have hxHatZ' (v) (hv : v ∈ Z') : ULift.up (xHatV v) = P.mkAssign y₁V y₁M P.zeroS (.vis v) := by
    simp [xHatV, hv]
  have hxHat_eq : ∀ a ∈ X ∪ Y ∪ Z, xHatV a = xV a := fun a ha ↦ by
    by_cases h : a ∈ Z'; swap; · simp [xHatV, h]
    simp only [xHatV, h, ↓reduceIte]; rcases ha with (hX | hY) | hZ
    exacts [hy₁ a (.inl hX), (hZ'_y12 a h).trans (hy₂ a (.inl hY)), hy₁ a (.inr hZ)]
  have hCI_eq := (configCondIndep_iff_cylinderMarginal_of_disjoint hpFull
    (Set.disjoint_image_of_injective (fun _ _ h ↦ CausalVertex.vis.inj h) hXY)).mp hCI_full
    (P.mkAssign xHatV y₁M P.zeroS)
  simp only [← Set.union_assoc, ← Set.image_union] at hCI_eq
  have h0 := cylMarg_funcDet P ∅ hy₁_pos hxHatZ' y₁M; simp only [Set.empty_union] at h0
  rw [cylMarg_funcDet P (X ∪ Y) hy₁_pos hxHatZ' y₁M, h0,
    cylMarg_funcDet P X hy₁_pos hxHatZ' y₁M, cylMarg_funcDet P Y hy₁_pos hxHatZ' y₁M] at hCI_eq
  simp_rw [cylMarg_eq P hpos _ xHatV y₁M] at hCI_eq
  have hdcm (T) (hT : T ⊆ X ∪ Y ∪ Z) := dependsOn_cylinderMarginal (smoDist P) T fun _ ha ↦
    hxHat_eq _ (hT ha)
  rw [hdcm (X ∪ Y ∪ Z) Set.Subset.rfl, hdcm Z fun _ ha ↦ .inr ha,
    hdcm (X ∪ Z) fun _ ha ↦ ha.elim (.inl ∘ .inl) .inr,
    hdcm (Y ∪ Z) fun _ ha ↦ ha.elim (.inl ∘ .inr) .inr] at hCI_eq
  exact mul_left_cancel₀ (mul_ne_zero hpos.ne' hpos.ne') (by linear_combination hCI_eq)

/-- Soundness of sm-separation (`SmDG.IsSmSeparated`) for conditional independence in `smoDist P`
for any parameterization `P` of `G.canDAG hLift` with `0 < smoSelProb P`
(`sm-separation_arXiv.tex:174-178`). -/
theorem SmDG.isSmSeparated_implies_configCondIndep [Fintype V] {G : SmDG V} (hLift : G.IsLiftable)
    {α : V → Type v} [∀ a, Fintype (α a)] [Fintype (∀ a, α a)]
    (P : CausalParam (G.canDAG hLift).toCausalGraph α) (hpos : 0 < smoSelProb P)
    {X Y Z : Set V} (hXY : Disjoint X Y) (hSep : G.IsSmSeparated X Y Z) :
    ProbabilityTheory.configCondIndep
      (isProbMass_iff_isProbDist.mp (isProbMass_smoDist hpos)) X Y Z :=
  (G.canDAG hLift).isCapDSeparated_implies_configCondIndep P hpos hXY
    ((isSmSeparated_iff_canGraph_isCapDSeparated hLift X Y Z).mp hSep)

end Papers.arxiv_2509_20433

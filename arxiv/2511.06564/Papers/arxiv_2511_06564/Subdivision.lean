module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2511_06564.Levels
import Mathlib.Tactic.Linarith

/-!
# Edge-Query Tree Search and Edge-Subdivision Reduction (Appendix B)

This module formalizes the combinatorial core of Appendix B (`main.tex:844-880`) of Michał
Szyfelbein's *Approximating the Average-Case Graph Search Problem with Non-Uniform Costs*
(`arXiv:2511.06564`):

## Main definitions

* `edgeHalf`: the connected half of a subtree `U` on the `a`-side after deleting edge `s(a, b)`.
* `EdgeDecisionTreeOn`, `EdgeDecisionTree`, `edgeCostOn`, `edgeCost`: the edge-query,
  uniform-cost, non-uniform-weight Tree Search Problem (`main.tex:844-846`).
* `subdivide`, `subdivideCost`, `subdivideWeight`, `subdivideBudget`: Szyfelbein's edge-subdivision
  reduction (`main.tex:847-851`).

## Main results

* `subdivide_isTree`: subdividing every edge of a finite tree produces a tree.
* `subdivide_maxDegree_le`: `(subdivide T).maxDegree ≤ max T.maxDegree 2` (in particular,
  `T.maxDegree ≤ 16 → (subdivide T).maxDegree ≤ 16`).
* `subdivide_diam_eq`: `(subdivide T).diam = 2 * T.diam` (in particular,
  `T.diam ≤ 4 → (subdivide T).diam ≤ 8`).
* `subdivide_forward`, `subdivide_backward`, `subdivide_yes_iff`: exact equivalence between the
  edge-query instance `(T, w, K)` and the subdivided vertex-query instance `(T', c', w', K')`
  whenever all original vertices have positive weight `∀ v, 0 < w v`.
* `subdivide_zero_weight_counterexample`: concrete disproof on `K_2` with `w(0) = 1, w(1) = 0,
  K = 0` showing that the backward direction of `main.tex:862-876` fails without positive original
  vertex weights (documented in `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_06564

section EdgeDecisionTrees

variable {V : Type*}

/-- The subset of `U` reachable from `a` inside `T[U]` without crossing edge `s(a, b)`. -/
noncomputable def edgeHalf (T : SimpleGraph V) (U : Finset V) (a b : V) : Finset V := by
  classical
  exact U.filter fun x =>
    ∃ ha : a ∈ U, ∃ hx : x ∈ U,
      ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨x, hx⟩

/-- Membership characterization for `edgeHalf`. -/
theorem mem_edgeHalf_iff {T : SimpleGraph V} {U : Finset V} {a b x : V} :
    x ∈ edgeHalf T U a b ↔
      ∃ ha : a ∈ U, ∃ hx : x ∈ U,
        ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨x, hx⟩ := by
  classical
  simp only [edgeHalf, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, hx, _⟩
  exact hx

/-- `edgeHalf T U a b ⊆ U`. -/
theorem edgeHalf_subset (T : SimpleGraph V) (U : Finset V) (a b : V) :
    edgeHalf T U a b ⊆ U := by
  intro x hx
  exact (mem_edgeHalf_iff.mp hx).2.1

/-- `a ∈ edgeHalf T U a b` whenever `a ∈ U`. -/
theorem self_mem_edgeHalf (T : SimpleGraph V) {U : Finset V} {a : V} (ha : a ∈ U) (b : V) :
    a ∈ edgeHalf T U a b :=
  mem_edgeHalf_iff.mpr ⟨ha, ha, SimpleGraph.Reachable.refl _⟩

/-- In an acyclic graph `T`, deleting an edge `s(a, b)` disconnects `a` from `b`. -/
theorem not_reachable_deleteEdge_of_isAcyclic {T : SimpleGraph V} (hAcyc : T.IsAcyclic)
    {a b : V} (hadj : T.Adj a b) :
    ¬(T.deleteEdges {s(a, b)}).Reachable a b := by
  intro hreach
  classical
  obtain ⟨w⟩ := hreach
  let q := w.toPath
  let f : T.deleteEdges {s(a, b)} →g T :=
    SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(a, b)})
  have hPathT : (q.1.map f).IsPath := q.2.map fun _ _ h => h
  let p₁ : T.Path a b := ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])⟩
  let p₂ : T.Path a b := ⟨q.1.map f, hPathT⟩
  have hEq : p₁ = p₂ := (hAcyc.subsingleton_path a b).elim p₁ p₂
  have hedge : s(a, b) ∈ p₁.1.edges := by simp [p₁]
  have hedge2 : s(a, b) ∈ p₂.1.edges := congrArg (fun x => x.1.edges) hEq ▸ hedge
  simp only [p₂, SimpleGraph.Walk.edges_map, List.mem_map] at hedge2
  obtain ⟨e, heq, hmap⟩ := hedge2
  have heIn : e ∈ (T.deleteEdges {s(a, b)}).edgeSet := SimpleGraph.Walk.edges_subset_edgeSet q.1 heq
  rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at heIn
  have hEqE : e = s(a, b) := by
    induction e using Sym2.ind with
    | _ x y => simpa [f] using hmap
  exact heIn.2 hEqE

/-- In an acyclic graph `T`, `edgeHalf T U a b` and `edgeHalf T U b a` are disjoint. -/
theorem disjoint_edgeHalf {T : SimpleGraph V} (hAcyc : T.IsAcyclic) {U : Finset V}
    {a b : V} (hadj : T.Adj a b) :
    Disjoint (edgeHalf T U a b) (edgeHalf T U b a) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  obtain ⟨ha, hx, hra⟩ := mem_edgeHalf_iff.mp hxa
  obtain ⟨hb, _, hrb⟩ := mem_edgeHalf_iff.mp hxb
  have hrb' : ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Reachable ⟨b, hb⟩ ⟨x, hx⟩ := by
    simpa only [Sym2.eq_swap] using hrb
  have habInd : ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    hra.trans hrb'.symm
  let fEmb := (SimpleGraph.Embedding.induce (G := T.deleteEdges {s(a, b)}) (U : Set V)).toHom
  exact not_reachable_deleteEdge_of_isAcyclic hAcyc hadj (habInd.map fEmb)

/-- In a connected subset `U`, `edgeHalf T U a b ∪ edgeHalf T U b a = U` for adjacent `a, b ∈ U`. -/
theorem union_edgeHalf [DecidableEq V] {T : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset T U) {a b : V} (ha : a ∈ U) (hb : b ∈ U) (hadj : T.Adj a b) :
    edgeHalf T U a b ∪ edgeHalf T U b a = U := by
  classical
  ext x
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact edgeHalf_subset T U a b h
    · exact edgeHalf_subset T U b a h
  · intro hx
    obtain ⟨w⟩ := hU.connected ⟨a, ha⟩ ⟨x, hx⟩
    let q := w.toPath
    have liftAvoid : ∀ {c d : V} {u v : (U : Set V)} (p : (T.induce (U : Set V)).Walk u v),
        (∀ y ∈ p.support, y.1 ≠ d) →
        ((T.deleteEdges {s(c, d)}).induce (U : Set V)).Reachable u v := by
      intro c d u v p hp
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u₁ u₂ u₃ hadj' rest ih =>
        have hu₁ : u₁.1 ≠ d := hp u₁ (by simp)
        have hu₂ : u₂.1 ≠ d := hp u₂ (by simp)
        have hne : s(u₁.1, u₂.1) ≠ s(c, d) := by
          intro hEq
          have hdMem : d ∈ s(u₁.1, u₂.1) := by rw [hEq]; exact Sym2.mem_mk_right c d
          rcases Sym2.mem_iff.mp hdMem with rfl | rfl
          · exact hu₁ rfl
          · exact hu₂ rfl
        have hadjDel : ((T.deleteEdges {s(c, d)}).induce (U : Set V)).Adj u₁ u₂ := by
          simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hadj', hne⟩
        exact (SimpleGraph.Adj.reachable hadjDel).trans
          (ih fun y hy => hp y (List.mem_cons_of_mem _ hy))
    by_cases hmemB : (⟨b, hb⟩ : (U : Set V)) ∈ q.1.support
    · right
      cases hq : q.1 with
      | nil =>
        rw [hq] at hmemB
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmemB
        exact absurd (congrArg Subtype.val hmemB).symm hadj.ne
      | @cons _ mid _ hstep rest =>
        have hnd : (SimpleGraph.Walk.cons hstep rest).support.Nodup := hq ▸ q.2.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at hmemB
        have hmemRest : (⟨b, hb⟩ : (U : Set V)) ∈ rest.support :=
          hmemB.resolve_left (fun hEq => hadj.ne (congrArg Subtype.val hEq).symm)
        let suf := rest.dropUntil ⟨b, hb⟩ hmemRest
        have hAvoidA : ∀ y ∈ suf.support, y.1 ≠ a := by
          intro y hy hya
          have hyRest : y ∈ rest.support :=
            SimpleGraph.Walk.support_dropUntil_subset_support _ _ hy
          have hyEq : y = ⟨a, ha⟩ := Subtype.ext hya
          exact hnd.1 (hyEq ▸ hyRest)
        exact mem_edgeHalf_iff.mpr ⟨hb, hx, liftAvoid suf hAvoidA⟩
    · left
      have hAvoidB : ∀ y ∈ q.1.support, y.1 ≠ b := by
        intro y hy hyb
        have hyEq : y = ⟨b, hb⟩ := Subtype.ext hyb
        exact hmemB (hyEq ▸ hy)
      exact mem_edgeHalf_iff.mpr ⟨ha, hx, liftAvoid q.1 hAvoidB⟩

/-- Each half `edgeHalf T U a b` is connected in `T` whenever `a ∈ U`. -/
theorem isConnectedSubset_edgeHalf {T : SimpleGraph V} {U : Finset V} {a : V}
    (ha : a ∈ U) (b : V) :
    IsConnectedSubset T (edgeHalf T U a b) := by
  rw [isConnectedSubset_iff]
  have haH : a ∈ edgeHalf T U a b := self_mem_edgeHalf T ha b
  refine ⟨⟨a, haH⟩, { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨a, haH⟩⟩ }⟩
  have hToA : ∀ {z : V} (hz : z ∈ edgeHalf T U a b),
      (T.induce (edgeHalf T U a b : Set V)).Reachable ⟨a, haH⟩ ⟨z, hz⟩ := by
    intro z hz
    obtain ⟨_, _, ⟨w⟩⟩ := mem_edgeHalf_iff.mp hz
    have hgen : ∀ {u v : (U : Set V)}
        (p : ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Walk u v)
        (hu : u.1 ∈ edgeHalf T U a b) (hv : v.1 ∈ edgeHalf T U a b),
        (T.induce (edgeHalf T U a b : Set V)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      intro u v p
      induction p with
      | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
      | @cons u₁ u₂ u₃ hadj' rest ih =>
        intro hu₁ hu₃
        obtain ⟨_, _, hr₁⟩ := mem_edgeHalf_iff.mp hu₁
        have hu₂ : u₂.1 ∈ edgeHalf T U a b :=
          mem_edgeHalf_iff.mpr ⟨ha, u₂.2, hr₁.trans (SimpleGraph.Adj.reachable hadj')⟩
        have hstep : (T.induce (edgeHalf T U a b : Set V)).Adj ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ := hadj'.1
        exact (SimpleGraph.Adj.reachable hstep).trans (ih hu₂ hu₃)
    exact hgen w haH hz
  exact (hToA hx).symm.trans (hToA hy)

/-- In an acyclic graph `T`, `s(a, b)` is the unique edge of `T` crossing between
`edgeHalf T U a b` and `edgeHalf T U b a`. -/
theorem only_edge_between_edgeHalf {T : SimpleGraph V} (hAcyc : T.IsAcyclic) {U : Finset V}
    {a b : V} (hadj : T.Adj a b) {x y : V}
    (hx : x ∈ edgeHalf T U a b) (hy : y ∈ edgeHalf T U b a) (hxy : T.Adj x y) :
    x = a ∧ y = b := by
  by_contra hne
  have hneS : s(x, y) ≠ s(a, b) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp (disjoint_edgeHalf hAcyc hadj.symm)
        (self_mem_edgeHalf T (edgeHalf_subset T U y x hx) y) hx
  obtain ⟨ha, hxU, hrx⟩ := mem_edgeHalf_iff.mp hx
  obtain ⟨hb, hyU, hry⟩ := mem_edgeHalf_iff.mp hy
  have hxyDel : ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Adj ⟨x, hxU⟩ ⟨y, hyU⟩ := by
    simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨hxy, hneS⟩
  have hry' : ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Reachable ⟨b, hb⟩ ⟨y, hyU⟩ := by
    simpa only [Sym2.eq_swap] using hry
  have hab : ((T.deleteEdges {s(a, b)}).induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    hrx.trans ((SimpleGraph.Adj.reachable hxyDel).trans hry'.symm)
  let fEmb := (SimpleGraph.Embedding.induce (G := T.deleteEdges {s(a, b)}) (U : Set V)).toHom
  exact not_reachable_deleteEdge_of_isAcyclic hAcyc hadj (hab.map fEmb)

/-- An edge-query decision tree on a connected subtree `U` of an acyclic graph `T`
(`main.tex:844-846`): either `U = {v}` is a singleton leaf, or it queries an edge `s(a, b)` inside
`U` and recurses on the two halves `edgeHalf T U a b` and `edgeHalf T U b a`. -/
inductive EdgeDecisionTreeOn (T : SimpleGraph V) : Finset V → Type _ where
  /-- Leaf: target `v` is uniquely identified when `U = {v}`. -/
  | leaf {U : Finset V} (v : V) (hU : U = {v}) : EdgeDecisionTreeOn T U
  /-- Internal edge query on edge `s(a, b)` inside `U`. -/
  | branch {U : Finset V} (hU : IsConnectedSubset T U) (a b : V) (ha : a ∈ U) (hb : b ∈ U)
      (hadj : T.Adj a b)
      (left : EdgeDecisionTreeOn T (edgeHalf T U a b))
      (right : EdgeDecisionTreeOn T (edgeHalf T U b a)) :
      EdgeDecisionTreeOn T U

/-- An edge-query decision tree on the full vertex set `Finset.univ` of a finite tree `T`. -/
abbrev EdgeDecisionTree [Fintype V] (T : SimpleGraph V) :=
  EdgeDecisionTreeOn T Finset.univ

/-- Uniform-cost, non-uniform-weight edge-query cost `∑_{v ∈ U} w(v) · depth_D(v)`
(`main.tex:844-846`): each edge query on candidate set `U` contributes `w(U)`. -/
noncomputable def EdgeDecisionTreeOn.edgeCostOn {T : SimpleGraph V} (w : V → ℕ) :
    {U : Finset V} → EdgeDecisionTreeOn T U → ℕ
  | _, .leaf _ _ => 0
  | U, .branch _ _ _ _ _ _ left right =>
    setWeight w U + left.edgeCostOn w + right.edgeCostOn w

/-- Whole-tree cost of an edge-query decision tree `D` on `T`. -/
noncomputable def edgeCost [Fintype V] (T : SimpleGraph V) (w : V → ℕ) (D : EdgeDecisionTree T) :
    ℕ :=
  D.edgeCostOn w

/-- Unfolding equation for `edgeCost`. -/
theorem edgeCost_eq_edgeCostOn [Fintype V] (T : SimpleGraph V) (w : V → ℕ)
    (D : EdgeDecisionTree T) :
    edgeCost T w D = D.edgeCostOn w := by
  rfl

@[simp]
theorem EdgeDecisionTreeOn.edgeCostOn_leaf {T : SimpleGraph V} (w : V → ℕ) {U : Finset V}
    (v : V) (hU : U = {v}) :
    (EdgeDecisionTreeOn.leaf (T := T) v hU).edgeCostOn w = 0 := by
  rfl

@[simp]
theorem EdgeDecisionTreeOn.edgeCostOn_branch {T : SimpleGraph V} (w : V → ℕ) {U : Finset V}
    (hU : IsConnectedSubset T U) (a b : V) (ha : a ∈ U) (hb : b ∈ U) (hadj : T.Adj a b)
    (left : EdgeDecisionTreeOn T (edgeHalf T U a b))
    (right : EdgeDecisionTreeOn T (edgeHalf T U b a)) :
    (EdgeDecisionTreeOn.branch hU a b ha hb hadj left right).edgeCostOn w =
      setWeight w U + left.edgeCostOn w + right.edgeCostOn w := by
  rfl

end EdgeDecisionTrees

section SubdivisionGraph

variable {V : Type*}

/-- Szyfelbein's edge-subdivision graph `T'` (`main.tex:849`): vertex set `V ⊕ T.edgeSet`, where
each original vertex `Sum.inl v` is adjacent to each incident subdivision vertex `Sum.inr e`
(`v ∈ e.1`). -/
def subdivide (T : SimpleGraph V) : SimpleGraph (V ⊕ T.edgeSet) where
  Adj x y :=
    match x, y with
    | .inl v, .inr e => v ∈ e.1
    | .inr e, .inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

@[simp]
theorem subdivide_adj_inl_inr (T : SimpleGraph V) (v : V) (e : T.edgeSet) :
    (subdivide T).Adj (.inl v) (.inr e) ↔ v ∈ e.1 :=
  Iff.rfl

@[simp]
theorem subdivide_adj_inr_inl (T : SimpleGraph V) (e : T.edgeSet) (v : V) :
    (subdivide T).Adj (.inr e) (.inl v) ↔ v ∈ e.1 :=
  Iff.rfl

@[simp]
theorem subdivide_not_adj_inl_inl (T : SimpleGraph V) (u v : V) :
    ¬(subdivide T).Adj (.inl u) (.inl v) :=
  id

@[simp]
theorem subdivide_not_adj_inr_inr (T : SimpleGraph V) (e₁ e₂ : T.edgeSet) :
    ¬(subdivide T).Adj (.inr e₁) (.inr e₂) :=
  id

/-- Subdivided vertex cost function `c'` (`main.tex:848-850`):
`c'(inl v) = K + 1` for original vertices and `c'(inr e) = 1` for subdivision vertices. -/
def subdivideCost (T : SimpleGraph V) (K : ℕ) : V ⊕ T.edgeSet → ℕ
  | .inl _ => K + 1
  | .inr _ => 1

/-- Subdivided vertex weight function `w'` (`main.tex:849-850`):
`w'(inl v) = w v` for original vertices and `w'(inr e) = 0` for subdivision vertices. -/
def subdivideWeight (T : SimpleGraph V) (w : V → ℕ) : V ⊕ T.edgeSet → ℕ
  | .inl v => w v
  | .inr _ => 0

/-- Subdivided budget `K' = K + w(T) · (K + 1)` (`main.tex:851`). -/
def subdivideBudget [Fintype V] (w : V → ℕ) (K : ℕ) : ℕ :=
  K + totalWeight w * (K + 1)

/-- Formula for `subdivideBudget`. -/
theorem subdivideBudget_eq [Fintype V] (w : V → ℕ) (K : ℕ) :
    subdivideBudget w K = K + totalWeight w * (K + 1) := by
  rfl

@[simp]
theorem subdivideCost_inl (T : SimpleGraph V) (K : ℕ) (v : V) :
    subdivideCost T K (.inl v) = K + 1 := by
  rfl

@[simp]
theorem subdivideCost_inr (T : SimpleGraph V) (K : ℕ) (e : T.edgeSet) :
    subdivideCost T K (.inr e) = 1 := by
  rfl

@[simp]
theorem subdivideWeight_inl (T : SimpleGraph V) (w : V → ℕ) (v : V) :
    subdivideWeight T w (.inl v) = w v := by
  rfl

@[simp]
theorem subdivideWeight_inr (T : SimpleGraph V) (w : V → ℕ) (e : T.edgeSet) :
    subdivideWeight T w (.inr e) = 0 := by
  rfl

/-- Double any walk `p : T.Walk u v` into a walk of length `2 * p.length` in `subdivide T`. -/
def subdivideWalk (T : SimpleGraph V) : {u v : V} → T.Walk u v →
    (subdivide T).Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ hadj rest =>
    let e : T.edgeSet := ⟨s(u, w), T.mem_edgeSet.mpr hadj⟩
    have h1 : (subdivide T).Adj (.inl u) (.inr e) :=
      (subdivide_adj_inl_inr T u e).mpr (Sym2.mem_mk_left u w)
    have h2 : (subdivide T).Adj (.inr e) (.inl w) :=
      (subdivide_adj_inr_inl T e w).mpr (Sym2.mem_mk_right u w)
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (subdivideWalk T rest))

/-- Doubling a walk doubles its length. -/
theorem length_subdivideWalk (T : SimpleGraph V) {u v : V} (p : T.Walk u v) :
    (subdivideWalk T p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons hadj rest ih =>
    dsimp only [subdivideWalk]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_cons, ih]
    omega

/-- Project any walk between two original vertices in `subdivide T` back to a walk in `T` of at
most half the length. -/
theorem exists_walk_of_subdivideWalk (T : SimpleGraph V) {u v : V}
    (q : (subdivide T).Walk (.inl u) (.inl v)) :
    ∃ p : T.Walk u v, 2 * p.length ≤ q.length := by
  induction hL : q.length using Nat.strong_induction_on generalizing u q with
  | ind n ih =>
    cases q with
    | nil => exact ⟨.nil, by simp⟩
    | @cons _ mid _ h₁ q₁ =>
      cases mid with
      | inl _ => exact False.elim h₁
      | inr e =>
        cases q₁ with
        | @cons _ mid₂ _ h₂ q₂ =>
          cases mid₂ with
          | inr _ => exact False.elim h₂
          | inl w =>
            have hL' : q₂.length + 2 = n := by
              simp only [SimpleGraph.Walk.length_cons] at hL
              omega
            obtain ⟨p₂, hp₂⟩ := ih q₂.length (by omega) q₂ rfl
            by_cases huw : u = w
            · subst huw
              exact ⟨p₂, by omega⟩
            · have hadj : T.Adj u w := by
                rcases e with ⟨eVal, heMem⟩
                induction eVal using Sym2.ind with
                | _ a b =>
                  have huIn : u = a ∨ u = b := Sym2.mem_iff.mp h₁
                  have hwIn : w = a ∨ w = b := Sym2.mem_iff.mp h₂
                  rcases huIn with rfl | rfl <;> rcases hwIn with rfl | rfl
                  · exact absurd rfl huw
                  · exact T.mem_edgeSet.mp heMem
                  · exact (T.mem_edgeSet.mp heMem).symm
                  · exact absurd rfl huw
              refine ⟨SimpleGraph.Walk.cons hadj p₂, ?_⟩
              simp only [SimpleGraph.Walk.length_cons]
              omega

/-- Connectedness is preserved by edge subdivision. -/
theorem subdivide_connected {T : SimpleGraph V} (hconn : T.Connected) :
    (subdivide T).Connected := by
  have : Nonempty (V ⊕ T.edgeSet) := ⟨.inl hconn.nonempty.some⟩
  have hToInl : ∀ x : V ⊕ T.edgeSet, ∃ v : V, (subdivide T).Reachable x (.inl v) := by
    intro x
    cases x with
    | inl v => exact ⟨v, SimpleGraph.Reachable.refl _⟩
    | inr e =>
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ a b =>
        exact ⟨a, SimpleGraph.Adj.reachable (Sym2.mem_mk_left a b :
          (subdivide T).Adj (.inr ⟨s(a, b), heMem⟩) (.inl a))⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, hxu⟩ := hToInl x
  obtain ⟨v, hyv⟩ := hToInl y
  obtain ⟨p⟩ := hconn u v
  have hmid : (subdivide T).Reachable (.inl u) (.inl v) := ⟨subdivideWalk T p⟩
  exact hxu.trans (hmid.trans hyv.symm)

/-- Exact vertex degree of an original vertex in `subdivide T`: unchanged from `T`. -/
theorem subdivide_degree_inl [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    [Fintype T.edgeSet] [DecidableRel (subdivide T).Adj] (v : V) :
    (subdivide T).degree (.inl v) = T.degree v := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij
    (fun (x : V ⊕ T.edgeSet) (hx : x ∈ (subdivide T).neighborFinset (.inl v)) =>
      match x with
      | .inl _ => v
      | .inr e =>
        have hv : v ∈ e.1 := by simpa [SimpleGraph.mem_neighborFinset] using hx
        (Sym2.mem_iff_exists.mp hv).choose) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    cases x with
    | inl _ => exact False.elim hx
    | inr e =>
      dsimp only
      have hEq := (Sym2.mem_iff_exists.mp hx).choose_spec
      exact T.mem_edgeSet.mp (hEq ▸ e.2)
  · intro x₁ hx₁ x₂ hx₂ hEq
    rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    cases x₁ with
    | inl _ => exact False.elim hx₁
    | inr e₁ =>
      cases x₂ with
      | inl _ => exact False.elim hx₂
      | inr e₂ =>
        dsimp only at hEq
        have h1 := (Sym2.mem_iff_exists.mp hx₁).choose_spec
        have h2 := (Sym2.mem_iff_exists.mp hx₂).choose_spec
        congr 1
        exact Subtype.ext (h1.trans (by rw [hEq, ← h2]))
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    refine ⟨.inr ⟨s(v, u), hu⟩, by simp [SimpleGraph.mem_neighborFinset], ?_⟩
    dsimp only
    have hspec := (Sym2.mem_iff_exists.mp (Sym2.mem_mk_left v u)).choose_spec
    rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨_, huv⟩
    · exact h.symm
    · exact absurd huv.symm hu.ne

/-- Every subdivision vertex has degree `2`. -/
theorem subdivide_degree_inr [Fintype V] (T : SimpleGraph V) [Fintype T.edgeSet]
    [DecidableRel (subdivide T).Adj] (e : T.edgeSet) :
    (subdivide T).degree (.inr e) = 2 := by
  classical
  rcases e with ⟨eVal, heMem⟩
  induction eVal using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := T.ne_of_adj heMem
    have hnf : (subdivide T).neighborFinset (.inr ⟨s(a, b), heMem⟩) = {.inl a, .inl b} := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases x with
      | inl v => simp [Sym2.mem_iff]
      | inr e' => simp
    rw [SimpleGraph.degree, hnf, Finset.card_pair (by intro h; exact hne (Sum.inl.inj h))]

/-- Subdividing every edge of a finite tree produces a finite tree (`main.tex:849, 878`). -/
theorem subdivide_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    (subdivide T).IsTree := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isTree_iff_connected_and_card] at hT ⊢
  refine ⟨subdivide_connected hT.1, ?_⟩
  have hTwice : 2 * (subdivide T).edgeFinset.card =
      ∑ x : V ⊕ T.edgeSet, (subdivide T).degree x :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges (subdivide T)).symm
  have hSumDeg : ∑ x : V ⊕ T.edgeSet, (subdivide T).degree x =
      (∑ v : V, T.degree v) + 2 * Fintype.card T.edgeSet := by
    rw [Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => subdivide_degree_inl T v
    · simp only [subdivide_degree_inr T, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hOrigTwice : ∑ v : V, T.degree v = 2 * T.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges T
  have hCardE : T.edgeFinset.card = Fintype.card T.edgeSet := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  have hCardE' : (subdivide T).edgeFinset.card = Fintype.card (subdivide T).edgeSet := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  have hNatE : Nat.card T.edgeSet = Fintype.card T.edgeSet := Nat.card_eq_fintype_card
  have hNatV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hNatE' : Nat.card (subdivide T).edgeSet = Fintype.card (subdivide T).edgeSet :=
    Nat.card_eq_fintype_card
  have hNatV' : Nat.card (V ⊕ T.edgeSet) = Fintype.card V + Fintype.card T.edgeSet := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum]
  have hTreeEq := hT.2
  omega

/-- **Maximum-degree preservation (`main.tex:878`)**:
`(subdivide T).maxDegree ≤ max T.maxDegree 2`
(so `T.maxDegree ≤ 16 → (subdivide T).maxDegree ≤ 16`). -/
theorem subdivide_maxDegree_le [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    [Fintype T.edgeSet] [DecidableRel (subdivide T).Adj] :
    (subdivide T).maxDegree ≤ max T.maxDegree 2 := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro x
  cases x with
  | inl v =>
    rw [subdivide_degree_inl T v]
    exact (T.degree_le_maxDegree v).trans (le_max_left _ _)
  | inr e =>
    rw [subdivide_degree_inr T e]
    exact le_max_right _ _

/-- Exact extended distance between original vertices under edge subdivision:
`(subdivide T).edist (.inl u) (.inl v) = 2 * T.edist u v`. -/
theorem subdivide_edist_inl (T : SimpleGraph V) (u v : V) :
    (subdivide T).edist (.inl u) (.inl v) = 2 * T.edist u v := by
  apply le_antisymm
  · by_cases hreach : T.Reachable u v
    · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
      calc (subdivide T).edist (.inl u) (.inl v)
          ≤ (subdivideWalk T p).length := SimpleGraph.edist_le (subdivideWalk T p)
        _ = (2 * p.length : ℕ) := by rw [length_subdivideWalk]
        _ = 2 * (p.length : ℕ∞) := by push_cast; rfl
        _ = 2 * T.edist u v := by rw [hp]
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hreach]
      simp
  · by_cases hreach' : (subdivide T).Reachable (.inl u) (.inl v)
    · obtain ⟨q, hq⟩ := hreach'.exists_walk_length_eq_edist
      obtain ⟨p, hp⟩ := exists_walk_of_subdivideWalk T q
      calc 2 * T.edist u v
          ≤ 2 * (p.length : ℕ∞) := by gcongr; exact SimpleGraph.edist_le p
        _ = ((2 * p.length : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (q.length : ℕ∞) := Nat.cast_le.mpr hp
        _ = (subdivide T).edist (.inl u) (.inl v) := hq
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hreach']
      exact le_top

/-- In a finite tree `T`, for every edge `e = s(a, b)` and every vertex `u`, at least one endpoint
`z ∈ e` satisfies `T.dist z u + 1 ≤ T.diam`. -/
private theorem exists_mem_edge_dist_add_one_le_diam [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (e : T.edgeSet) (u : V) :
    ∃ z : V, z ∈ e.1 ∧ T.dist z u + 1 ≤ T.diam := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hediam : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  rcases e with ⟨eVal, heMem⟩
  induction eVal using Sym2.ind with
  | _ a b =>
    obtain ⟨pa, hpa⟩ := hT.connected.exists_walk_length_eq_dist a u
    obtain ⟨pb, hpb⟩ := hT.connected.exists_walk_length_eq_dist b u
    let qa := pa.toPath
    have hqaLen : qa.1.length = T.dist a u :=
      le_antisymm (hpa ▸ SimpleGraph.Walk.length_bypass_le_length pa) (SimpleGraph.dist_le qa.1)
    let qb := pb.toPath
    have hqbLen : qb.1.length = T.dist b u :=
      le_antisymm (hpb ▸ SimpleGraph.Walk.length_bypass_le_length pb) (SimpleGraph.dist_le qb.1)
    by_cases hbIn : b ∈ qa.1.support
    · let suf := qa.1.dropUntil b hbIn
      have hne : a ≠ b := T.ne_of_adj heMem
      have hlt : suf.length < qa.1.length := by
        have hspec := SimpleGraph.Walk.take_spec qa.1 hbIn
        have hlen := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hlen
        have hpos : 0 < (qa.1.takeUntil b hbIn).length := by
          by_contra h0
          have h0' : (qa.1.takeUntil b hbIn).length = 0 := Nat.eq_zero_of_not_pos h0
          exact hne (SimpleGraph.Walk.eq_of_length_eq_zero h0')
        dsimp only [suf]
        omega
      have hdistB : T.dist b u ≤ suf.length := SimpleGraph.dist_le suf
      have hdistA : T.dist a u ≤ T.diam := SimpleGraph.dist_le_diam hediam
      exact ⟨b, Sym2.mem_mk_right a b, by omega⟩
    · let pb' : T.Path b u := ⟨SimpleGraph.Walk.cons (T.mem_edgeSet.mp heMem).symm qa.1,
        SimpleGraph.Walk.IsPath.cons qa.2 hbIn⟩
      have hEq : pb' = qb := (hT.isAcyclic.subsingleton_path b u).elim pb' qb
      have hlen : pb'.1.length = qb.1.length := congrArg (fun x => x.1.length) hEq
      simp only [pb', SimpleGraph.Walk.length_cons, hqaLen, hqbLen] at hlen
      have hdistB : T.dist b u ≤ T.diam := SimpleGraph.dist_le_diam hediam
      exact ⟨a, Sym2.mem_mk_left a b, by omega⟩

/-- **Diameter doubling (`main.tex:878`)**:
for any finite tree `T`, `(subdivide T).diam = 2 * T.diam`
(so `T.diam ≤ 4 → (subdivide T).diam ≤ 8`). -/
theorem subdivide_diam_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    (subdivide T).diam = 2 * T.diam := by
  have : Nonempty V := hT.connected.nonempty
  have : Nonempty (V ⊕ T.edgeSet) := ⟨.inl hT.connected.nonempty.some⟩
  have hT'conn : (subdivide T).Connected := subdivide_connected hT.connected
  have hediam : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  have hadj_edist_le_one : ∀ {x y : V ⊕ T.edgeSet}, (subdivide T).Adj x y →
      (subdivide T).edist x y ≤ 1 := fun h => by
    simpa [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] using
      SimpleGraph.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  have hdist_eq : ∀ u v : V, T.edist u v = (T.dist u v : ℕ∞) := fun u v =>
    (ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr (hT.connected u v))).symm
  have hediamEq : (subdivide T).ediam = 2 * T.ediam := by
    apply le_antisymm
    · apply SimpleGraph.ediam_le_of_edist_le
      intro x y
      have hcoeDiam : (T.diam : ℕ∞) = T.ediam := ENat.natCast_toNat hediam
      have h2diam : ((2 * T.diam : ℕ) : ℕ∞) = 2 * T.ediam := by
        rw [Nat.cast_mul, Nat.cast_ofNat, hcoeDiam]
      rw [← h2diam]
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          rw [subdivide_edist_inl, h2diam]
          exact mul_le_mul_of_nonneg_left SimpleGraph.edist_le_ediam (by simp)
        | inr e =>
          obtain ⟨z, hzE, hzDist⟩ := exists_mem_edge_dist_add_one_le_diam hT e u
          have h1 : (subdivide T).edist (.inl u) (.inl z) = 2 * T.edist u z :=
            subdivide_edist_inl T u z
          have h2 : (subdivide T).edist (.inl z) (.inr e) ≤ 1 := hadj_edist_le_one hzE
          have hzu : T.edist u z = (T.dist z u : ℕ∞) := by
            rw [SimpleGraph.edist_comm, hdist_eq z u]
          calc (subdivide T).edist (.inl u) (.inr e)
              ≤ (subdivide T).edist (.inl u) (.inl z) + (subdivide T).edist (.inl z) (.inr e) :=
                SimpleGraph.edist_triangle
            _ ≤ ((2 * T.dist z u : ℕ) : ℕ∞) + 1 := by
                rw [h1, hzu]; push_cast; exact add_le_add le_rfl h2
            _ = ((2 * T.dist z u + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            _ ≤ ((2 * T.diam : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      | inr e =>
        cases y with
        | inl u =>
          rw [SimpleGraph.edist_comm]
          obtain ⟨z, hzE, hzDist⟩ := exists_mem_edge_dist_add_one_le_diam hT e u
          have h1 : (subdivide T).edist (.inl u) (.inl z) = 2 * T.edist u z :=
            subdivide_edist_inl T u z
          have h2 : (subdivide T).edist (.inl z) (.inr e) ≤ 1 := hadj_edist_le_one hzE
          have hzu : T.edist u z = (T.dist z u : ℕ∞) := by
            rw [SimpleGraph.edist_comm, hdist_eq z u]
          calc (subdivide T).edist (.inl u) (.inr e)
              ≤ (subdivide T).edist (.inl u) (.inl z) + (subdivide T).edist (.inl z) (.inr e) :=
                SimpleGraph.edist_triangle
            _ ≤ ((2 * T.dist z u : ℕ) : ℕ∞) + 1 := by
                rw [h1, hzu]; push_cast; exact add_le_add le_rfl h2
            _ = ((2 * T.dist z u + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            _ ≤ ((2 * T.diam : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
        | inr e₂ =>
          rcases e₂ with ⟨e₂Val, he₂Mem⟩
          induction e₂Val using Sym2.ind with
          | _ u v =>
            obtain ⟨z, hzE, hzDist⟩ := exists_mem_edge_dist_add_one_le_diam hT e u
            have h1 : (subdivide T).edist (.inr e) (.inl z) ≤ 1 := hadj_edist_le_one hzE
            have h2 : (subdivide T).edist (.inl z) (.inl u) = 2 * T.edist z u :=
              subdivide_edist_inl T z u
            have h3 : (subdivide T).edist (.inl u) (.inr ⟨s(u, v), he₂Mem⟩) ≤ 1 :=
              hadj_edist_le_one (Sym2.mem_mk_left u v)
            have hzu : T.edist z u = (T.dist z u : ℕ∞) := hdist_eq z u
            calc (subdivide T).edist (.inr e) (.inr ⟨s(u, v), he₂Mem⟩)
                ≤ (subdivide T).edist (.inr e) (.inl z) +
                    (subdivide T).edist (.inl z) (.inr ⟨s(u, v), he₂Mem⟩) :=
                  SimpleGraph.edist_triangle
              _ ≤ (subdivide T).edist (.inr e) (.inl z) +
                    ((subdivide T).edist (.inl z) (.inl u) +
                      (subdivide T).edist (.inl u) (.inr ⟨s(u, v), he₂Mem⟩)) :=
                  add_le_add le_rfl SimpleGraph.edist_triangle
              _ ≤ 1 + (((2 * T.dist z u : ℕ) : ℕ∞) + 1) := by
                  rw [h2, hzu]; push_cast; exact add_le_add h1 (add_le_add le_rfl h3)
              _ = ((2 * T.dist z u + 2 : ℕ) : ℕ∞) := by push_cast; ring
              _ ≤ ((2 * T.diam : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    · obtain ⟨u, v, huv⟩ := T.exists_edist_eq_ediam_of_finite
      rw [← huv, ← subdivide_edist_inl]
      exact SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, SimpleGraph.diam, hediamEq, ENat.toNat_mul]
  simp

end SubdivisionGraph

section SubdivisionEquivalence

variable {V : Type*}

/-- Lift a vertex subset `U ⊆ V` of `T` to its subdivided subset in `subdivide T`: all original
vertices in `U` together with all subdivision vertices whose two endpoints both lie in `U`. -/
noncomputable def liftSub (T : SimpleGraph V) [Fintype T.edgeSet] (U : Finset V) :
    Finset (V ⊕ T.edgeSet) := by
  classical
  exact U.image Sum.inl ∪
    (Finset.univ.filter fun e : T.edgeSet => ∀ v, v ∈ e.1 → v ∈ U).image Sum.inr

theorem mem_liftSub_inl {T : SimpleGraph V} [Fintype T.edgeSet] {U : Finset V} {v : V} :
    Sum.inl v ∈ liftSub T U ↔ v ∈ U := by
  classical
  simp [liftSub]

theorem mem_liftSub_inr {T : SimpleGraph V} [Fintype T.edgeSet] {U : Finset V} {e : T.edgeSet} :
    Sum.inr e ∈ liftSub T U ↔ ∀ v, v ∈ e.1 → v ∈ U := by
  classical
  simp [liftSub]

theorem liftSub_univ [Fintype V] (T : SimpleGraph V) [Fintype T.edgeSet] :
    liftSub T Finset.univ = Finset.univ := by
  ext x
  cases x with
  | inl v => simp [mem_liftSub_inl]
  | inr e => simp [mem_liftSub_inr]

theorem liftSub_singleton (T : SimpleGraph V) [Fintype T.edgeSet] (v : V) :
    liftSub T {v} = {Sum.inl v} := by
  ext x
  cases x with
  | inl u => simp [mem_liftSub_inl]
  | inr e =>
    simp only [mem_liftSub_inr, Finset.mem_singleton, reduceCtorEq, iff_false, not_forall]
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := T.ne_of_adj heMem
      by_cases ha : a = v
      · exact ⟨b, Sym2.mem_mk_right a b, fun hb => hne (ha.trans hb.symm)⟩
      · exact ⟨a, Sym2.mem_mk_left a b, ha⟩

theorem setWeight_liftSub (T : SimpleGraph V) [Fintype T.edgeSet] (w : V → ℕ) (U : Finset V) :
    setWeight (subdivideWeight T w) (liftSub T U) = setWeight w U := by
  classical
  rw [liftSub, setWeight_union_of_disjoint]
  · have h1 : setWeight (subdivideWeight T w) (U.image Sum.inl) = setWeight w U := by
      rw [setWeight_eq_sum, setWeight_eq_sum, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
      rfl
    have h2 : setWeight (subdivideWeight T w)
        ((Finset.univ.filter fun e : T.edgeSet => ∀ v, v ∈ e.1 → v ∈ U).image Sum.inr) = 0 := by
      rw [setWeight_eq_sum]
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      rfl
    omega
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨e, _, hEq⟩ := Finset.mem_image.mp hx₂
    exact Sum.inl_ne_inr hEq.symm

/-- Lifting a connected subset `U` of `T` gives a connected subset of `subdivide T`. -/
theorem isConnectedSubset_liftSub {T : SimpleGraph V} [Fintype T.edgeSet] {U : Finset V}
    (hU : IsConnectedSubset T U) :
    IsConnectedSubset (subdivide T) (liftSub T U) := by
  rw [isConnectedSubset_iff]
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  have hu₀' : Sum.inl u₀ ∈ liftSub T U := mem_liftSub_inl.mpr hu₀
  refine ⟨⟨.inl u₀, hu₀'⟩, { preconnected := fun x y => ?_, nonempty := ⟨⟨.inl u₀, hu₀'⟩⟩ }⟩
  have liftIndWalk : ∀ {u v : (U : Set V)} (p : (T.induce (U : Set V)).Walk u v),
      ((subdivide T).induce (liftSub T U : Set (V ⊕ T.edgeSet))).Reachable
        ⟨.inl u.1, mem_liftSub_inl.mpr u.2⟩ ⟨.inl v.1, mem_liftSub_inl.mpr v.2⟩ := by
    intro u v p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj rest ih =>
      let e : T.edgeSet := ⟨s(a.1, b.1), hadj⟩
      have heIn : Sum.inr e ∈ liftSub T U := by
        rw [mem_liftSub_inr]
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact a.2
        · exact b.2
      have h1 : ((subdivide T).induce (liftSub T U : Set (V ⊕ T.edgeSet))).Adj
          ⟨.inl a.1, mem_liftSub_inl.mpr a.2⟩ ⟨.inr e, heIn⟩ := Sym2.mem_mk_left a.1 b.1
      have h2 : ((subdivide T).induce (liftSub T U : Set (V ⊕ T.edgeSet))).Adj
          ⟨.inr e, heIn⟩ ⟨.inl b.1, mem_liftSub_inl.mpr b.2⟩ := Sym2.mem_mk_right a.1 b.1
      exact (SimpleGraph.Adj.reachable h1).trans ((SimpleGraph.Adj.reachable h2).trans ih)
  have hToInl : ∀ z : (liftSub T U : Set (V ⊕ T.edgeSet)),
      ∃ v : (U : Set V),
        ((subdivide T).induce (liftSub T U : Set (V ⊕ T.edgeSet))).Reachable
          z ⟨.inl v.1, mem_liftSub_inl.mpr v.2⟩ := by
    rintro ⟨z, hz⟩
    cases z with
    | inl v => exact ⟨⟨v, mem_liftSub_inl.mp hz⟩, SimpleGraph.Reachable.refl _⟩
    | inr e =>
      have heU := mem_liftSub_inr.mp hz
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ a b =>
        have haU : a ∈ U := heU a (Sym2.mem_mk_left a b)
        exact ⟨⟨a, haU⟩, SimpleGraph.Adj.reachable (Sym2.mem_mk_left a b :
          ((subdivide T).induce (liftSub T U : Set (V ⊕ T.edgeSet))).Adj
            ⟨.inr ⟨s(a, b), heMem⟩, hz⟩ ⟨.inl a, mem_liftSub_inl.mpr haU⟩)⟩
  obtain ⟨u, hxu⟩ := hToInl x
  obtain ⟨v, hyv⟩ := hToInl y
  obtain ⟨p⟩ := hU.connected u v
  exact hxu.trans ((liftIndWalk p).trans hyv.symm)

/-- Deleting the subdivision vertex `Sum.inr ⟨s(a, b), hadj⟩` from `liftSub T U` yields precisely
the two lifted halves `{liftSub T (edgeHalf T U a b), liftSub T (edgeHalf T U b a)}`. -/
theorem componentsAfterDelete_liftSub_inr [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hAcyc : T.IsAcyclic) {U : Finset V} (hU : IsConnectedSubset T U)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) (hadj : T.Adj a b) :
    componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr ⟨s(a, b), hadj⟩} =
      {liftSub T (edgeHalf T U a b), liftSub T (edgeHalf T U b a)} := by
  classical
  let e₀ : T.edgeSet := ⟨s(a, b), hadj⟩
  let UA := edgeHalf T U a b
  let UB := edgeHalf T U b a
  have hDisj : Disjoint UA UB := disjoint_edgeHalf hAcyc hadj
  have hUnion : UA ∪ UB = U := union_edgeHalf hU ha hb hadj
  have hConnA : IsConnectedSubset (subdivide T) (liftSub T UA) :=
    isConnectedSubset_liftSub (isConnectedSubset_edgeHalf ha b)
  have hConnB : IsConnectedSubset (subdivide T) (liftSub T UB) :=
    isConnectedSubset_liftSub (isConnectedSubset_edgeHalf hb a)
  have hSubA : liftSub T UA ⊆ liftSub T U := by
    intro x hx
    cases x with
    | inl v => exact mem_liftSub_inl.mpr (edgeHalf_subset T U a b (mem_liftSub_inl.mp hx))
    | inr e => exact mem_liftSub_inr.mpr fun v hv =>
        edgeHalf_subset T U a b (mem_liftSub_inr.mp hx v hv)
  have hSubB : liftSub T UB ⊆ liftSub T U := by
    intro x hx
    cases x with
    | inl v => exact mem_liftSub_inl.mpr (edgeHalf_subset T U b a (mem_liftSub_inl.mp hx))
    | inr e => exact mem_liftSub_inr.mpr fun v hv =>
        edgeHalf_subset T U b a (mem_liftSub_inr.mp hx v hv)
  have heNotA : Sum.inr e₀ ∉ liftSub T UA := by
    rw [mem_liftSub_inr]
    intro h
    exact Finset.disjoint_left.mp hDisj (h b (Sym2.mem_mk_right a b)) (self_mem_edgeHalf T hb a)
  have heNotB : Sum.inr e₀ ∉ liftSub T UB := by
    rw [mem_liftSub_inr]
    intro h
    exact Finset.disjoint_left.mp hDisj (self_mem_edgeHalf T ha b) (h a (Sym2.mem_mk_left a b))
  have hMemA : liftSub T UA ∈ componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀} := by
    apply mem_componentsAfterDelete_of_closed hConnA hSubA
      (Finset.disjoint_singleton_right.mpr heNotA)
    intro x hx y hyU hyNotE hxy
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr e =>
        have huA : u ∈ UA := mem_liftSub_inl.mp hx
        have heU := mem_liftSub_inr.mp hyU
        rw [mem_liftSub_inr]
        intro z hz
        by_cases hzu : z = u
        · exact hzu ▸ huA
        · have hadjUZ : T.Adj u z := by
            rcases e with ⟨eVal, heMem⟩
            induction eVal using Sym2.ind with
            | _ p q =>
              rcases Sym2.mem_iff.mp hxy with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact absurd rfl hzu
              · exact T.mem_edgeSet.mp heMem
              · exact (T.mem_edgeSet.mp heMem).symm
              · exact absurd rfl hzu
          have hzU : z ∈ U := heU z hz
          rcases Finset.mem_union.mp (hUnion.symm ▸ hzU) with hzA | hzB
          · exact hzA
          · obtain ⟨rfl, rfl⟩ := only_edge_between_edgeHalf hAcyc hadj huA hzB hadjUZ
            exfalso
            have heEq : e = e₀ := by
              apply Subtype.ext
              rcases e with ⟨eVal, heMem⟩
              induction eVal using Sym2.ind with
              | _ p q =>
                rcases Sym2.mem_iff.mp hxy with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact absurd rfl hzu
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hzu
            exact hyNotE (Finset.mem_singleton.mpr (congrArg Sum.inr heEq))
    | inr e =>
      cases y with
      | inr _ => exact False.elim hxy
      | inl z => exact mem_liftSub_inl.mpr (mem_liftSub_inr.mp hx z hxy)
  have hMemB : liftSub T UB ∈ componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀} := by
    apply mem_componentsAfterDelete_of_closed hConnB hSubB
      (Finset.disjoint_singleton_right.mpr heNotB)
    intro x hx y hyU hyNotE hxy
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr e =>
        have huB : u ∈ UB := mem_liftSub_inl.mp hx
        have heU := mem_liftSub_inr.mp hyU
        rw [mem_liftSub_inr]
        intro z hz
        by_cases hzu : z = u
        · exact hzu ▸ huB
        · have hadjUZ : T.Adj u z := by
            rcases e with ⟨eVal, heMem⟩
            induction eVal using Sym2.ind with
            | _ p q =>
              rcases Sym2.mem_iff.mp hxy with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact absurd rfl hzu
              · exact T.mem_edgeSet.mp heMem
              · exact (T.mem_edgeSet.mp heMem).symm
              · exact absurd rfl hzu
          have hzU : z ∈ U := heU z hz
          rcases Finset.mem_union.mp (hUnion.symm ▸ hzU) with hzA | hzB
          · obtain ⟨rfl, rfl⟩ := only_edge_between_edgeHalf hAcyc hadj hzA huB hadjUZ.symm
            exfalso
            have heEq : e = e₀ := by
              apply Subtype.ext
              rcases e with ⟨eVal, heMem⟩
              induction eVal using Sym2.ind with
              | _ p q =>
                rcases Sym2.mem_iff.mp hxy with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact absurd rfl hzu
                · exact Sym2.eq_swap
                · rfl
                · exact absurd rfl hzu
            exact hyNotE (Finset.mem_singleton.mpr (congrArg Sum.inr heEq))
          · exact hzB
    | inr e =>
      cases y with
      | inr _ => exact False.elim hxy
      | inl z => exact mem_liftSub_inl.mpr (mem_liftSub_inr.mp hx z hxy)
  have hCover : liftSub T U \ {Sum.inr e₀} ⊆ liftSub T UA ∪ liftSub T UB := by
    intro x hx
    obtain ⟨hxU, hxNotE⟩ := Finset.mem_sdiff.mp hx
    rw [Finset.mem_union]
    cases x with
    | inl v =>
      rcases Finset.mem_union.mp (hUnion.symm ▸ mem_liftSub_inl.mp hxU) with hvA | hvB
      · exact Or.inl (mem_liftSub_inl.mpr hvA)
      · exact Or.inr (mem_liftSub_inl.mpr hvB)
    | inr e =>
      have heU := mem_liftSub_inr.mp hxU
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ p q =>
        have hpU : p ∈ U := heU p (Sym2.mem_mk_left p q)
        have hqU : q ∈ U := heU q (Sym2.mem_mk_right p q)
        rcases Finset.mem_union.mp (hUnion.symm ▸ hpU) with hpA | hpB <;>
          rcases Finset.mem_union.mp (hUnion.symm ▸ hqU) with hqA | hqB
        · left
          rw [mem_liftSub_inr]
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        · obtain ⟨hpa, hqb⟩ :=
            only_edge_between_edgeHalf hAcyc hadj hpA hqB (T.mem_edgeSet.mp heMem)
          subst hpa hqb
          exact absurd (Finset.mem_singleton.mpr rfl) hxNotE
        · obtain ⟨hqa, hpb⟩ :=
            only_edge_between_edgeHalf hAcyc hadj hqA hpB
              (T.mem_edgeSet.mp heMem).symm
          subst hqa hpb
          exfalso
          have hEq : (⟨s(p, q), heMem⟩ : T.edgeSet) = e₀ := Subtype.ext Sym2.eq_swap
          exact hxNotE (Finset.mem_singleton.mpr (congrArg Sum.inr hEq))
        · right
          rw [mem_liftSub_inr]
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  ext C
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hC
    obtain ⟨x, hxC⟩ := (isConnectedSubset_of_mem_componentsAfterDelete hC).nonempty
    have hxSdiff : x ∈ liftSub T U \ {Sum.inr e₀} :=
      Finset.mem_sdiff.mpr (mem_and_notMem_of_mem_componentsAfterDelete hC hxC)
    rcases Finset.mem_union.mp (hCover hxSdiff) with hxA | hxB
    · left
      by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀}
          hC hMemA hne) hxC hxA
    · right
      by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀}
          hC hMemB hne) hxC hxB
  · rintro (rfl | rfl)
    · exact hMemA
    · exact hMemB

/-- **Forward direction (`main.tex:853-860`)**:
any edge-query decision tree `D` on `U` lifts to a vertex-query decision tree `D'` on `liftSub T U`
whose cost is **exactly** `D.edgeCostOn w + setWeight w U * (K + 1)` (holds for all `w : V → ℕ`). -/
theorem subdivide_forward_on {T : SimpleGraph V} [Fintype T.edgeSet]
    (hAcyc : T.IsAcyclic) (w : V → ℕ) (K : ℕ) {U : Finset V} (D : EdgeDecisionTreeOn T U) :
    ∃ D' : DecisionTreeOn (subdivide T) (liftSub T U),
      D'.costOn (subdivideCost T K) (subdivideWeight T w) =
        D.edgeCostOn w + setWeight w U * (K + 1) := by
  classical
  induction D with
  | @leaf U v hU =>
    subst hU
    rw [liftSub_singleton]
    have hEmp : componentsAfterDelete (subdivide T) {Sum.inl v} {Sum.inl v} = ∅ :=
      componentsAfterDelete_eq_empty_of_subset (Finset.Subset.refl _)
    let D' : DecisionTreeOn (subdivide T) {Sum.inl v} :=
      DecisionTreeOn.node (isConnectedSubset_singleton (subdivide T) (.inl v)) (.inl v)
        (Finset.mem_singleton_self _) fun C hC =>
          False.elim (Finset.notMem_empty C (Eq.mp (congrArg (C ∈ ·) hEmp) hC))
    refine ⟨D', ?_⟩
    rw [DecisionTreeOn.costOn_node]
    have hZero : (∑ C ∈ (componentsAfterDelete (subdivide T) {Sum.inl v} {Sum.inl v}).attach,
        (False.elim (Finset.notMem_empty C.1 (Eq.mp (congrArg (C.1 ∈ ·) hEmp) C.2)) :
          DecisionTreeOn (subdivide T) C.1).costOn
          (subdivideCost T K) (subdivideWeight T w)) = 0 :=
      Finset.sum_eq_zero fun C _ =>
        False.elim (Finset.notMem_empty C.1 (Eq.mp (congrArg (C.1 ∈ ·) hEmp) C.2))
    rw [hZero, add_zero, setWeight_singleton, setWeight_singleton,
      EdgeDecisionTreeOn.edgeCostOn_leaf, zero_add]
    rfl
  | @branch U hU a b ha hb hadj left right ihL ihR =>
    obtain ⟨DL, hDL⟩ := ihL
    obtain ⟨DR, hDR⟩ := ihR
    let e₀ : T.edgeSet := ⟨s(a, b), hadj⟩
    have heIn : Sum.inr e₀ ∈ liftSub T U := by
      rw [mem_liftSub_inr]
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have hComps := componentsAfterDelete_liftSub_inr hAcyc hU ha hb hadj
    have hNeAB : liftSub T (edgeHalf T U a b) ≠ liftSub T (edgeHalf T U b a) := by
      intro hEq
      have haInA : Sum.inl a ∈ liftSub T (edgeHalf T U a b) :=
        mem_liftSub_inl.mpr (self_mem_edgeHalf T ha b)
      have haInB : a ∈ edgeHalf T U b a := mem_liftSub_inl.mp (hEq ▸ haInA)
      exact Finset.disjoint_left.mp (disjoint_edgeHalf hAcyc hadj)
        (self_mem_edgeHalf T ha b) haInB
    classical
    let children : ∀ C ∈ componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀},
        DecisionTreeOn (subdivide T) C := fun C hC =>
      if hEqL : C = liftSub T (edgeHalf T U a b) then DL.cast hEqL.symm
      else
        have hEqR : C = liftSub T (edgeHalf T U b a) := by
          rw [hComps, Finset.mem_insert, Finset.mem_singleton] at hC
          exact hC.resolve_left hEqL
        DR.cast hEqR.symm
    let D' : DecisionTreeOn (subdivide T) (liftSub T U) :=
      DecisionTreeOn.node (isConnectedSubset_liftSub hU) (.inr e₀) heIn children
    refine ⟨D', ?_⟩
    rw [DecisionTreeOn.costOn_node, setWeight_liftSub, EdgeDecisionTreeOn.edgeCostOn_branch]
    have hCostChild :
        (∑ C ∈ (componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀}).attach,
          (children C.1 C.2).costOn (subdivideCost T K) (subdivideWeight T w)) =
        DL.costOn (subdivideCost T K) (subdivideWeight T w) +
          DR.costOn (subdivideCost T K) (subdivideWeight T w) := by
      let g : Finset (V ⊕ T.edgeSet) → ℕ := fun C =>
        if hC : C ∈ componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀} then
          (children C hC).costOn (subdivideCost T K) (subdivideWeight T w)
        else 0
      have h1 : (∑ C ∈ (componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀}).attach,
          (children C.1 C.2).costOn (subdivideCost T K) (subdivideWeight T w)) =
          ∑ C ∈ componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀}, g C := by
        rw [← Finset.sum_attach _ g]
        apply Finset.sum_congr rfl
        intro C _
        simp [g, C.2]
      rw [h1, hComps, Finset.sum_pair hNeAB]
      have hMemL : liftSub T (edgeHalf T U a b) ∈
          componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀} := by
        rw [hComps]; exact Finset.mem_insert_self _ _
      have hMemR : liftSub T (edgeHalf T U b a) ∈
          componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr e₀} := by
        rw [hComps]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [g, hMemL, hMemR, ↓reduceDIte, children, hNeAB.symm, DecisionTreeOn.costOn_cast]
    have hWtSplit : setWeight w U =
        setWeight w (edgeHalf T U a b) + setWeight w (edgeHalf T U b a) := by
      rw [← setWeight_union_of_disjoint w (disjoint_edgeHalf hAcyc hadj),
        union_edgeHalf hU ha hb hadj]
    have hcE : subdivideCost T K (.inr e₀) = 1 := rfl
    rw [hCostChild, hDL, hDR, hcE, hWtSplit]
    ring

/-- **Forward direction on the whole tree (`main.tex:853-860`)**:
if `(T, w, K)` admits an edge-query decision tree of cost `≤ K`, then `(subdivide T, c', w', K')`
admits a vertex-query decision tree of cost `≤ K' = K + w(T) · (K + 1)`. -/
theorem subdivide_forward [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (w : V → ℕ) (K : ℕ) (D : EdgeDecisionTree T) (hD : edgeCost T w D ≤ K) :
    ∃ D' : DecisionTree (subdivide T),
      cost (subdivide T) (subdivideCost T K) (subdivideWeight T w) D' ≤ subdivideBudget w K := by
  obtain ⟨D', hD'⟩ := subdivide_forward_on hT.isAcyclic w K D
  refine ⟨D'.cast (liftSub_univ T), ?_⟩
  rw [cost_eq_costOn, DecisionTreeOn.costOn_cast, hD', setWeight_univ, subdivideBudget]
  exact Nat.add_le_add_right hD _

/-- **Backward extraction on any lifted subtree**: if `D'` on `liftSub T U` never keeps two
distinct original vertices in the candidate set of an original vertex, then `D'` corresponds to an
`EdgeDecisionTreeOn T U` with exact cost `D'.costOn - setWeight w U * (K + 1)`. -/
private theorem subdivide_backward_on {T : SimpleGraph V} [Fintype T.edgeSet]
    (hAcyc : T.IsAcyclic) (w : V → ℕ) (K : ℕ) {U : Finset V} (hU : IsConnectedSubset T U)
    (D' : DecisionTreeOn (subdivide T) (liftSub T U))
    (hSep : ∀ v ∈ U, ∀ u ∈ U, u ≠ v → Sum.inl u ∉ D'.candidateSet (.inl v)) :
    ∃ D : EdgeDecisionTreeOn T U,
      D.edgeCostOn w + setWeight w U * (K + 1) =
        D'.costOn (subdivideCost T K) (subdivideWeight T w) := by
  classical
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hCard1 : U.card ≤ 1
    · have hEq1 : U.card = 1 := le_antisymm hCard1 hU.nonempty.card_pos
      obtain ⟨v, hUv⟩ := Finset.card_eq_one.mp hEq1
      refine ⟨EdgeDecisionTreeOn.leaf v hUv, ?_⟩
      rw [EdgeDecisionTreeOn.edgeCostOn_leaf, zero_add]
      subst hUv
      cases D' with
      | node _ r hr children =>
        have hrEq : r = Sum.inl v := by
          rw [liftSub_singleton, Finset.mem_singleton] at hr
          exact hr
        subst hrEq
        rw [DecisionTreeOn.costOn_node, setWeight_liftSub, setWeight_singleton]
        have hEmp : componentsAfterDelete (subdivide T) (liftSub T {v}) {Sum.inl v} = ∅ := by
          rw [liftSub_singleton]
          exact componentsAfterDelete_eq_empty_of_subset (Finset.Subset.refl _)
        have hZero :
            (∑ C ∈ (componentsAfterDelete (subdivide T) (liftSub T {v}) {Sum.inl v}).attach,
              (children C.1 C.2).costOn (subdivideCost T K) (subdivideWeight T w)) = 0 :=
          Finset.sum_eq_zero fun C _ =>
            False.elim (Finset.notMem_empty C.1 (Eq.mp (congrArg (C.1 ∈ ·) hEmp) C.2))
        rw [hZero, add_zero]
        rfl
    · cases D' with
      | node hLift r hr children =>
        cases r with
        | inl v =>
          have hvU : v ∈ U := mem_liftSub_inl.mp hr
          obtain ⟨u, huU, huv⟩ : ∃ u ∈ U, u ≠ v := by
            by_contra hall
            push Not at hall
            have hsub : U ⊆ {v} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_singleton] at hle
            omega
          have hCandRoot := DecisionTreeOn.candidateSet_root hLift (.inl v) hr children
          exfalso
          exact hSep v hvU u huU huv (hCandRoot.symm ▸ mem_liftSub_inl.mpr huU)
        | inr e =>
          rcases e with ⟨eVal, heMem⟩
          induction eVal using Sym2.ind with
          | _ a b =>
            have hadjAB : T.Adj a b := T.mem_edgeSet.mp heMem
            have heU := mem_liftSub_inr.mp hr
            have haU : a ∈ U := heU a (Sym2.mem_mk_left a b)
            have hbU : b ∈ U := heU b (Sym2.mem_mk_right a b)
            have hComps := componentsAfterDelete_liftSub_inr hAcyc hU haU hbU hadjAB
            have hMemA : liftSub T (edgeHalf T U a b) ∈
                componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr ⟨s(a, b), heMem⟩} := by
              rw [hComps]; exact Finset.mem_insert_self _ _
            have hMemB : liftSub T (edgeHalf T U b a) ∈
                componentsAfterDelete (subdivide T) (liftSub T U) {Sum.inr ⟨s(a, b), heMem⟩} := by
              rw [hComps]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hNeAB : liftSub T (edgeHalf T U a b) ≠ liftSub T (edgeHalf T U b a) := by
              intro hEq
              have haInA : Sum.inl a ∈ liftSub T (edgeHalf T U a b) :=
                mem_liftSub_inl.mpr (self_mem_edgeHalf T haU b)
              have haInB : a ∈ edgeHalf T U b a := mem_liftSub_inl.mp (hEq ▸ haInA)
              exact Finset.disjoint_left.mp (disjoint_edgeHalf hAcyc hadjAB)
                (self_mem_edgeHalf T haU b) haInB
            have hltA : (edgeHalf T U a b).card < n := by
              have hss : edgeHalf T U a b ⊂ U := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨edgeHalf_subset T U a b, fun hEq => ?_⟩
                exact Finset.disjoint_left.mp (disjoint_edgeHalf hAcyc hadjAB)
                  (hEq.symm ▸ hbU) (self_mem_edgeHalf T hbU a)
              exact hN ▸ Finset.card_lt_card hss
            have hltB : (edgeHalf T U b a).card < n := by
              have hss : edgeHalf T U b a ⊂ U := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨edgeHalf_subset T U b a, fun hEq => ?_⟩
                exact Finset.disjoint_left.mp (disjoint_edgeHalf hAcyc hadjAB)
                  (self_mem_edgeHalf T haU b) (hEq.symm ▸ haU)
              exact hN ▸ Finset.card_lt_card hss
            have hSepA : ∀ v ∈ edgeHalf T U a b, ∀ u ∈ edgeHalf T U a b, u ≠ v →
                Sum.inl u ∉ (children _ hMemA).candidateSet (.inl v) := by
              intro v hv u hu huv
              rw [← DecisionTreeOn.candidateSet_child hLift _ hr children hMemA
                (mem_liftSub_inl.mpr hv)]
              exact hSep v (edgeHalf_subset T U a b hv) u (edgeHalf_subset T U a b hu) huv
            have hSepB : ∀ v ∈ edgeHalf T U b a, ∀ u ∈ edgeHalf T U b a, u ≠ v →
                Sum.inl u ∉ (children _ hMemB).candidateSet (.inl v) := by
              intro v hv u hu huv
              rw [← DecisionTreeOn.candidateSet_child hLift _ hr children hMemB
                (mem_liftSub_inl.mpr hv)]
              exact hSep v (edgeHalf_subset T U b a hv) u (edgeHalf_subset T U b a hu) huv
            obtain ⟨DL, hDL⟩ := ih (edgeHalf T U a b).card hltA
              (isConnectedSubset_edgeHalf haU b) (children _ hMemA) hSepA rfl
            obtain ⟨DR, hDR⟩ := ih (edgeHalf T U b a).card hltB
              (isConnectedSubset_edgeHalf hbU a) (children _ hMemB) hSepB rfl
            refine ⟨EdgeDecisionTreeOn.branch hU a b haU hbU hadjAB DL DR, ?_⟩
            rw [EdgeDecisionTreeOn.edgeCostOn_branch, DecisionTreeOn.costOn_node, setWeight_liftSub]
            have hCostChild :
                (∑ C ∈ (componentsAfterDelete (subdivide T) (liftSub T U)
                    {Sum.inr ⟨s(a, b), heMem⟩}).attach,
                  (children C.1 C.2).costOn (subdivideCost T K) (subdivideWeight T w)) =
                (children _ hMemA).costOn (subdivideCost T K) (subdivideWeight T w) +
                  (children _ hMemB).costOn (subdivideCost T K) (subdivideWeight T w) := by
              let g : Finset (V ⊕ T.edgeSet) → ℕ := fun C =>
                if hC : C ∈ componentsAfterDelete (subdivide T) (liftSub T U)
                    {Sum.inr ⟨s(a, b), heMem⟩} then
                  (children C hC).costOn (subdivideCost T K) (subdivideWeight T w)
                else 0
              have h1 : (∑ C ∈ (componentsAfterDelete (subdivide T) (liftSub T U)
                    {Sum.inr ⟨s(a, b), heMem⟩}).attach,
                  (children C.1 C.2).costOn (subdivideCost T K) (subdivideWeight T w)) =
                  ∑ C ∈ componentsAfterDelete (subdivide T) (liftSub T U)
                    {Sum.inr ⟨s(a, b), heMem⟩}, g C := by
                rw [← Finset.sum_attach _ g]
                apply Finset.sum_congr rfl
                intro C _
                simp [g, C.2]
              rw [h1, hComps, Finset.sum_pair hNeAB]
              simp only [g, hMemA, hMemB, ↓reduceDIte]
            have hWtSplit : setWeight w U =
                setWeight w (edgeHalf T U a b) + setWeight w (edgeHalf T U b a) := by
              rw [← setWeight_union_of_disjoint w (disjoint_edgeHalf hAcyc hadjAB),
                union_edgeHalf hU haU hbU hadjAB]
            have hcE : subdivideCost T K (.inr ⟨s(a, b), heMem⟩) = 1 := rfl
            rw [hCostChild, ← hDL, ← hDR, hcE, hWtSplit]
            ring

/-- **Backward direction (`main.tex:862-876`)** under positive original vertex weights
`∀ v, 0 < w v`: if `(subdivide T, c', w', K')` admits a decision tree of cost `≤ K'`, then
`(T, w, K)` admits an edge-query decision tree of cost `≤ K`. -/
theorem subdivide_backward [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) {w : V → ℕ} (hwPos : ∀ v, 0 < w v) (K : ℕ)
    (D' : DecisionTree (subdivide T))
    (hD' : cost (subdivide T) (subdivideCost T K) (subdivideWeight T w) D' ≤
      subdivideBudget w K) :
    ∃ D : EdgeDecisionTree T, edgeCost T w D ≤ K := by
  classical
  have hSep : ∀ v ∈ (Finset.univ : Finset V), ∀ u ∈ (Finset.univ : Finset V), u ≠ v →
      Sum.inl u ∉ D'.candidateSet (.inl v) := by
    intro v _ u _ huv huIn
    have hCostEq := cost_eq_sum_candidateSet (subdivideCost T K) (subdivideWeight T w) D'
    rw [Fintype.sum_sum_type] at hCostEq
    have hEach : ∀ x : V, w x * (K + 1) ≤
        setWeight (subdivideWeight T w) (D'.candidateSet (.inl x)) *
          subdivideCost T K (.inl x) := by
      intro x
      have hxMem : Sum.inl x ∈ D'.candidateSet (.inl x) :=
        D'.self_mem_candidateSet (Finset.mem_univ (Sum.inl x))
      have hwx : w x ≤ setWeight (subdivideWeight T w) (D'.candidateSet (.inl x)) := by
        have hsub : ({Sum.inl x} : Finset (V ⊕ T.edgeSet)) ⊆ D'.candidateSet (.inl x) :=
          Finset.singleton_subset_iff.mpr hxMem
        have hle := setWeight_mono (subdivideWeight T w) hsub
        rwa [setWeight_singleton] at hle
      exact Nat.mul_le_mul_right (K + 1) hwx
    have hStrictV : (w v + w u) * (K + 1) ≤
        setWeight (subdivideWeight T w) (D'.candidateSet (.inl v)) *
          subdivideCost T K (.inl v) := by
      have hvMem : Sum.inl v ∈ D'.candidateSet (.inl v) :=
        D'.self_mem_candidateSet (Finset.mem_univ (Sum.inl v))
      have hsub : ({Sum.inl v, Sum.inl u} : Finset (V ⊕ T.edgeSet)) ⊆
          D'.candidateSet (.inl v) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hvMem
        · rwa [Finset.mem_singleton.mp hz']
      have hpair : setWeight (subdivideWeight T w) {Sum.inl v, Sum.inl u} = w v + w u := by
        have hne : (Sum.inl v : V ⊕ T.edgeSet) ≠ Sum.inl u := fun h => huv (Sum.inl.inj h).symm
        rw [setWeight_eq_sum, Finset.sum_pair hne]
        rfl
      have hle := hpair ▸ setWeight_mono (subdivideWeight T w) hsub
      exact Nat.mul_le_mul_right (K + 1) hle
    have hSumGe : totalWeight w * (K + 1) + w u * (K + 1) ≤
        ∑ x : V, setWeight (subdivideWeight T w) (D'.candidateSet (.inl x)) *
          subdivideCost T K (.inl x) := by
      have hsplit1 : totalWeight w * (K + 1) = ∑ x : V, w x * (K + 1) := by
        rw [totalWeight_eq_sum, Finset.sum_mul]
      rw [hsplit1, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hRest : ∑ x ∈ Finset.univ.erase v, w x * (K + 1) ≤
          ∑ x ∈ Finset.univ.erase v,
            setWeight (subdivideWeight T w) (D'.candidateSet (.inl x)) *
              subdivideCost T K (.inl x) :=
        Finset.sum_le_sum fun x _ => hEach x
      have hdist : w v * (K + 1) + w u * (K + 1) = (w v + w u) * (K + 1) := by ring
      omega
    have hwu : 1 ≤ w u := hwPos u
    have hwuK : K + 1 ≤ w u * (K + 1) := by nlinarith
    rw [subdivideBudget] at hD'
    omega
  let D'Lift : DecisionTreeOn (subdivide T) (liftSub T Finset.univ) :=
    D'.cast (liftSub_univ T).symm
  have hSepLift : ∀ v ∈ (Finset.univ : Finset V), ∀ u ∈ (Finset.univ : Finset V), u ≠ v →
      Sum.inl u ∉ D'Lift.candidateSet (.inl v) := by
    intro v hv u hu huv
    rw [DecisionTreeOn.candidateSet_cast]
    exact hSep v hv u hu huv
  obtain ⟨D, hD⟩ := subdivide_backward_on hT.isAcyclic w K
    (isConnectedSubset_univ hT.connected) D'Lift hSepLift
  have hCostEq : D'Lift.costOn (subdivideCost T K) (subdivideWeight T w) =
      cost (subdivide T) (subdivideCost T K) (subdivideWeight T w) D' :=
    DecisionTreeOn.costOn_cast _ _ _ _
  rw [hCostEq, setWeight_univ] at hD
  rw [subdivideBudget] at hD'
  exact ⟨D, by change D.edgeCostOn w ≤ K; omega⟩

/-- **Exact equivalence of Szyfelbein's edge-subdivision reduction (`main.tex:844-876`)**
when original vertex weights are positive (`∀ v, 0 < w v`). -/
theorem subdivide_yes_iff [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) {w : V → ℕ} (hwPos : ∀ v, 0 < w v) (K : ℕ) :
    (∃ D : EdgeDecisionTree T, edgeCost T w D ≤ K) ↔
      (∃ D' : DecisionTree (subdivide T),
        cost (subdivide T) (subdivideCost T K) (subdivideWeight T w) D' ≤
          subdivideBudget w K) :=
  ⟨fun ⟨D, hD⟩ => subdivide_forward hT w K D hD,
    fun ⟨D', hD'⟩ => subdivide_backward hT hwPos K D' hD'⟩

/-- **Counterexample showing positivity `∀ v, 0 < w v` is necessary for the backward direction of
Appendix B (`main.tex:862-876`)**: on `T = K_2` (`Fin 2`) with `w(0) = 1, w(1) = 0`, and `K = 0`,
every edge-query decision tree has cost `≥ 1 > 0` (NO instance), whereas querying original vertex
`0` first in `subdivide K_2` yields a vertex-query decision tree of cost `1 ≤ 1 = K'` (YES
instance). -/
theorem subdivide_zero_weight_counterexample :
    ∃ (T : SimpleGraph (Fin 2)) (_hF : Fintype T.edgeSet) (_hT : T.IsTree)
      (w : Fin 2 → ℕ) (K : ℕ),
      (¬∃ D : EdgeDecisionTree T, edgeCost T w D ≤ K) ∧
      (∃ D' : DecisionTree (subdivide T),
        cost (subdivide T) (subdivideCost T K) (subdivideWeight T w) D' ≤
          subdivideBudget w K) := by
  classical
  let T : SimpleGraph (Fin 2) := ⊤
  have hT : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v => ?_⟩, ?_⟩
    · by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable h
    · let E : Finset (Sym2 (Fin 2)) := {s(0, 1)}
      have hedge : T.edgeSet = (E : Set (Sym2 (Fin 2))) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet, T, SimpleGraph.top_adj, E,
            Finset.coe_singleton, Set.mem_singleton_iff, Sym2.eq_iff]
          fin_cases u <;> fin_cases v <;> decide
      rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      decide
  let w : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0
  have hTot : totalWeight w = 1 := by
    rw [totalWeight_eq_sum]
    decide
  refine ⟨T, inferInstance, hT, w, 0, ?_, ?_⟩
  · rintro ⟨D, hD⟩
    cases D with
    | leaf v hU =>
      have hcard := congrArg Finset.card hU
      simp at hcard
    | branch hU a b ha hb hadj left right =>
      rw [edgeCost, EdgeDecisionTreeOn.edgeCostOn_branch, setWeight_univ, hTot] at hD
      omega
  · let r : Fin 2 ⊕ T.edgeSet := .inl 0
    have hT'conn : (subdivide T).Connected := subdivide_connected hT.connected
    let D' : DecisionTree (subdivide T) :=
      DecisionTreeOn.node (isConnectedSubset_univ hT'conn) r (Finset.mem_univ r) fun C hC =>
        arbitraryDecisionTreeOn (subdivide T) C (isConnectedSubset_of_mem_componentsAfterDelete hC)
    refine ⟨D', ?_⟩
    rw [cost_eq_costOn, DecisionTreeOn.costOn_node, subdivideBudget, hTot]
    have hWtUniv :
        setWeight (subdivideWeight T w) (Finset.univ : Finset (Fin 2 ⊕ T.edgeSet)) = 1 := by
      rw [← liftSub_univ T, setWeight_liftSub, setWeight_univ, hTot]
    have hZeroRest : ∀ C ∈ (componentsAfterDelete (subdivide T) Finset.univ {r}).attach,
        (arbitraryDecisionTreeOn (subdivide T) C.1
          (isConnectedSubset_of_mem_componentsAfterDelete C.2)).costOn
          (subdivideCost T 0) (subdivideWeight T w) = 0 := by
      intro C _
      apply DecisionTreeOn.costOn_eq_zero_of_weight_zero
      rw [setWeight_eq_sum]
      apply Finset.sum_eq_zero
      intro x hx
      have hxNotR : x ≠ r :=
        Finset.notMem_singleton.mp (mem_and_notMem_of_mem_componentsAfterDelete C.2 hx).2
      cases x with
      | inr e => rfl
      | inl v =>
        have hv0 : v ≠ 0 := fun h => hxNotR (congrArg Sum.inl h)
        simp [subdivideWeight, w, hv0]
    rw [hWtUniv, Finset.sum_eq_zero hZeroRest]
    simp [subdivideCost, r]

end SubdivisionEquivalence

end Papers.arxiv_2511_06564

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Radu Curticapean, Julian
   Dörfler, and Christian Ikenmeyer, "Which Graph Motif Parameters Count？", lipics-mfcs-2025-23,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.23. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Max

/-!
# Ordered simple graphs, strong embeddings, and induced subgraph counts

Foundational definitions for vertex-ordered finite simple graphs (`OrderedGraphEmb`,
`OrderedGraphIso`, `orderedIndCount`, `IsPureGraph`) and their order-embedding projections
(`OrderedGraphEmb.coe_toOrderEmbedding`, `OrderedGraphEmb.strictMono`,
`OrderedGraphIso.strictMono`) used throughout the formalization of `lipics-mfcs-2025-23`.
-/

public section

namespace Papers.lipics_mfcs_2025_23

/-- A graph `G` on `V` is **pure** if it has no isolated vertices. -/
@[expose] def IsPureGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : V, G.Adj v w

lemma isPureGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsPureGraph G ↔ ∀ v : V, ∃ w : V, G.Adj v w :=
  Iff.rfl

lemma IsPureGraph.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (hG : IsPureGraph G) : IsPureGraph H := by
  intro v
  obtain ⟨w, hw⟩ := hG (e v)
  refine ⟨e.symm w, ?_⟩
  rw [← e.map_rel_iff]
  simpa using hw

lemma IsPureGraph.of_iso_symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (hH : IsPureGraph H) : IsPureGraph G :=
  hH.of_iso e.symm

/-- An **order-preserving strong graph embedding** from `(W, H)` into `(V, G)`. -/
structure OrderedGraphEmb {W V : Type*} [LinearOrder W] [LinearOrder V]
    (H : SimpleGraph W) (G : SimpleGraph V) extends W ↪o V where
  map_adj_iff' : ∀ {a b : W}, G.Adj (toRelEmbedding a) (toRelEmbedding b) ↔ H.Adj a b

/-- Scoped notation `H ↪og G` for ordered strong graph embeddings. -/
scoped infixl:25 " ↪og " => OrderedGraphEmb

/-- An **order-preserving graph isomorphism** between `(W, H)` and `(V, G)`. -/
structure OrderedGraphIso {W V : Type*} [LinearOrder W] [LinearOrder V]
    (H : SimpleGraph W) (G : SimpleGraph V) extends W ≃o V where
  map_adj_iff' : ∀ {a b : W}, G.Adj (toRelIso a) (toRelIso b) ↔ H.Adj a b

/-- Scoped notation `H ≃og G` for ordered graph isomorphisms. -/
scoped infixl:25 " ≃og " => OrderedGraphIso

namespace OrderedGraphEmb

variable {U W V : Type*} [LinearOrder U] [LinearOrder W] [LinearOrder V]

instance {H : SimpleGraph W} {G : SimpleGraph V} : FunLike (H ↪og G) W V where
  coe f := f.toRelEmbedding
  coe_injective f g h := by
    cases f; cases g; congr 1
    exact RelEmbedding.coe_fn_injective h

lemma coe_toOrderEmbedding {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪og G) :
    (f.toRelEmbedding : W → V) = f := rfl

lemma injective {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪og G) :
    Function.Injective f :=
  f.toRelEmbedding.injective

lemma strictMono {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪og G) :
    StrictMono f :=
  OrderEmbedding.strictMono f.toRelEmbedding

@[simp] lemma map_adj_iff {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪og G)
    {a b : W} : G.Adj (f a) (f b) ↔ H.Adj a b :=
  f.map_adj_iff'

@[ext] lemma ext {H : SimpleGraph W} {G : SimpleGraph V} {f g : H ↪og G}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Forget the vertex order to obtain an unordered strong graph embedding `H ↪g G`. -/
def toGraphEmb {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪og G) : H ↪g G where
  toFun := f
  inj' := f.injective
  map_rel_iff' := f.map_adj_iff'

/-- Identity ordered graph embedding. -/
@[expose] def refl (G : SimpleGraph V) : G ↪og G where
  toRelEmbedding := RelEmbedding.refl (· ≤ ·)
  map_adj_iff' := Iff.rfl

/-- Composition of ordered graph embeddings. -/
@[expose] def trans {K : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : K ↪og H) (g : H ↪og G) : K ↪og G where
  toRelEmbedding := f.toRelEmbedding.trans g.toRelEmbedding
  map_adj_iff' := by
    intro a b
    exact (g.map_adj_iff').trans (f.map_adj_iff')

@[simp] lemma trans_apply {K : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : K ↪og H) (g : H ↪og G) (x : U) : (f.trans g) x = g (f x) := rfl

/-- Ordered embedding onto the induced subgraph `G.induce (Set.range f)`. -/
@[expose] noncomputable def isoInduceRange {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪og G) : H ≃og G.induce (Set.range f) where
  toEquiv := Equiv.ofInjective f f.injective
  map_rel_iff' := fun {a b} => by
    change f a ≤ f b ↔ a ≤ b
    exact f.strictMono.le_iff_le
  map_adj_iff' := by
    intro a b
    exact f.map_adj_iff

/-- Canonical embedding of an induced subgraph `G.induce S` into `G`. -/
@[expose] def induce (G : SimpleGraph V) (S : Set V) : G.induce S ↪og G where
  toRelEmbedding := OrderEmbedding.subtype (· ∈ S)
  map_adj_iff' := Iff.rfl

@[simp] lemma induce_apply (G : SimpleGraph V) (S : Set V) (x : S) :
    induce G S x = x.1 := rfl

end OrderedGraphEmb

namespace OrderedGraphIso

variable {U W V : Type*} [LinearOrder U] [LinearOrder W] [LinearOrder V]

instance {H : SimpleGraph W} {G : SimpleGraph V} : EquivLike (H ≃og G) W V where
  coe f := f.toRelIso
  inv f := f.toRelIso.symm
  left_inv f := f.toRelIso.left_inv
  right_inv f := f.toRelIso.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; congr 1
    exact RelIso.coe_fn_injective h

@[ext] lemma ext {H : SimpleGraph W} {G : SimpleGraph V} {f g : H ≃og G}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Identity ordered graph isomorphism. -/
@[expose] def refl (G : SimpleGraph V) : G ≃og G where
  toRelIso := OrderIso.refl V
  map_adj_iff' := Iff.rfl

/-- Inverse ordered graph isomorphism. -/
@[expose] def symm {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃og G) : G ≃og H where
  toRelIso := e.toRelIso.symm
  map_adj_iff' := by
    intro a b
    have := e.map_adj_iff' (a := e.toRelIso.symm a) (b := e.toRelIso.symm b)
    simpa using this.symm

/-- Composition of ordered graph isomorphisms. -/
@[expose] def trans {K : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (e₁ : K ≃og H) (e₂ : H ≃og G) : K ≃og G where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_adj_iff' := by
    intro a b
    exact (e₂.map_adj_iff').trans (e₁.map_adj_iff')

@[simp] lemma apply_symm_apply {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃og G) (v : V) : e (e.toRelIso.symm v) = v :=
  e.toRelIso.apply_symm_apply v

@[simp] lemma symm_apply_apply {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃og G) (w : W) : e.toRelIso.symm (e w) = w :=
  e.toRelIso.symm_apply_apply w

@[simp] lemma map_adj_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃og G)
    {a b : W} : G.Adj (e a) (e b) ↔ H.Adj a b :=
  e.map_adj_iff'

@[simp] lemma le_iff_le {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃og G)
    {a b : W} : e a ≤ e b ↔ a ≤ b :=
  e.toRelIso.map_rel_iff

/-- View an ordered graph isomorphism as an ordered graph embedding. -/
@[expose] def toOrderedGraphEmb {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃og G) : H ↪og G where
  toRelEmbedding := e.toRelIso.toRelEmbedding
  map_adj_iff' := e.map_adj_iff'

/-- Forget the vertex order to obtain an unordered graph isomorphism `H ≃g G`. -/
def toGraphIso {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃og G) : H ≃g G where
  toEquiv := e.toRelIso.toEquiv
  map_rel_iff' := e.map_adj_iff'

lemma strictMono {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃og G) :
    StrictMono e :=
  OrderIso.strictMono e.toRelIso

/-- Any order-automorphism of a finite linear order is the identity. -/
lemma orderIso_self_eq_refl [Finite V] (e : V ≃o V) : e = OrderIso.refl V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  ext x
  by_contra hne
  let S : Finset V := Finset.univ.filter fun y => e y ≠ y
  have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩⟩
  let m := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hm_ne : e m ≠ m := (Finset.mem_filter.mp hm_mem).2
  have hbelow : ∀ y, y < m → e y = y := by
    intro y hy
    by_contra hy_ne
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_ne⟩
    exact absurd (Finset.min'_le S y hyS) (not_le_of_gt hy)
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have h1 := hbelow (e m) hlt
    exact hm_ne (e.injective h1)
  · have hlt_inv : e.symm m < m := by
      by_contra hge
      have hm_le : m ≤ e.symm m := le_of_not_gt hge
      have hle := e.strictMono.monotone hm_le
      simp only [OrderIso.apply_symm_apply] at hle
      rcases eq_or_lt_of_le hle with heq | hlt2
      · exact hm_ne heq
      · exact absurd hgt (not_lt_of_gt hlt2)
    have heq := hbelow (e.symm m) hlt_inv
    rw [OrderIso.apply_symm_apply] at heq
    have he2 : e m = m := by
      calc
        e m = e (e.symm m) := congrArg e heq
        _ = m := e.apply_symm_apply m
    exact hm_ne he2

/-- Ordered graphs have trivial automorphism group (`#Aut(H) = 1`). -/
instance subsingleton_aut [Finite V] (G : SimpleGraph V) : Subsingleton (G ≃og G) where
  allEq e₁ e₂ := by
    ext x
    have h₁ := orderIso_self_eq_refl e₁.toRelIso
    have h₂ := orderIso_self_eq_refl e₂.toRelIso
    have h1x : e₁ x = x := congrFun (congrArg DFunLike.coe h₁) x
    have h2x : e₂ x = x := congrFun (congrArg DFunLike.coe h₂) x
    exact h1x.trans h2x.symm

lemma card_aut [Finite V] (G : SimpleGraph V) : Nat.card (G ≃og G) = 1 :=
  @Nat.card_unique _ ⟨refl G⟩ (subsingleton_aut G)

lemma eq_of_fin {n : ℕ} {H G : SimpleGraph (Fin n)} (e : H ≃og G) : H = G := by
  have he : e.toRelIso = OrderIso.refl (Fin n) := orderIso_self_eq_refl e.toRelIso
  ext a b
  have h1 : e a = a := congrFun (congrArg DFunLike.coe he) a
  have h2 : e b = b := congrFun (congrArg DFunLike.coe he) b
  have hadj := e.map_adj_iff' (a := a) (b := b)
  change G.Adj (e a) (e b) ↔ H.Adj a b at hadj
  rw [h1, h2] at hadj
  exact hadj.symm

/-- Canonical ordered graph isomorphism between `H.induce S` and `G.induce (e '' S)`. -/
noncomputable def induceImage {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃og G)
    (S : Set W) : H.induce S ≃og G.induce (e '' S) where
  toEquiv := Equiv.Set.image e S e.injective
  map_rel_iff' := fun {a b} => by simp [e.le_iff_le]
  map_adj_iff' := fun {a b} => e.map_adj_iff'

end OrderedGraphIso

/-- Number of induced copies of an ordered graph `(W, H)` in `(V, G)`. -/
@[expose] noncomputable def orderedIndCount {W V : Type*} [LinearOrder W] [LinearOrder V]
    (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  Nat.card { S : Set V // Nonempty (H ≃og G.induce S) }

lemma orderedIndCount_def {W V : Type*} [LinearOrder W] [LinearOrder V]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    orderedIndCount H G = Nat.card { S : Set V // Nonempty (H ≃og G.induce S) } := rfl

lemma orderedIndCount_eq_card_emb {W V : Type*} [Finite V]
    [LinearOrder W] [LinearOrder V] (H : SimpleGraph W) (G : SimpleGraph V) :
    orderedIndCount H G = Nat.card (H ↪og G) := by
  rw [orderedIndCount_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨S, hS⟩ =>
        let e := Classical.choice hS
        (e.toOrderedGraphEmb).trans (OrderedGraphEmb.induce G S)
      invFun := fun f => ⟨Set.range f, ⟨f.isoInduceRange⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨S, hS⟩
    apply Subtype.ext
    ext v
    simp only [Set.mem_range, OrderedGraphEmb.trans_apply,
      OrderedGraphEmb.induce_apply]
    constructor
    · rintro ⟨w, rfl⟩
      exact ((Classical.choice hS) w).2
    · intro hv
      refine ⟨(Classical.choice hS).toRelIso.symm ⟨v, hv⟩, ?_⟩
      change ((Classical.choice hS) ((Classical.choice hS).toRelIso.symm ⟨v, hv⟩)).1 = v
      rw [OrderedGraphIso.apply_symm_apply]
  · intro f
    ext w
    have h₁ : ((f.isoInduceRange).symm.trans
        (Classical.choice (⟨f.isoInduceRange⟩ :
          Nonempty (H ≃og G.induce (Set.range f))))).toRelIso = OrderIso.refl _ :=
      OrderedGraphIso.orderIso_self_eq_refl _
    have hpt := congrFun (congrArg DFunLike.coe h₁) (f.isoInduceRange w)
    change (Classical.choice (⟨f.isoInduceRange⟩ : Nonempty (H ≃og G.induce (Set.range f))))
        ((f.isoInduceRange).toRelIso.symm (f.isoInduceRange w)) =
      f.isoInduceRange w at hpt
    rw [OrderedGraphIso.symm_apply_apply] at hpt
    exact congrArg Subtype.val hpt

lemma orderedIndCount_self {V : Type*} [Finite V] [LinearOrder V] (G : SimpleGraph V) :
    orderedIndCount G G = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [orderedIndCount_def]
  have : Unique { S : Set V // Nonempty (G ≃og G.induce S) } :=
    { default := ⟨Set.univ, ⟨{
        toEquiv := (Equiv.Set.univ V).symm
        map_rel_iff' := fun {a b} => Iff.rfl
        map_adj_iff' := Iff.rfl }⟩⟩
      uniq := fun ⟨S, ⟨e⟩⟩ => by
        apply Subtype.ext
        have hcard : S.toFinset.card = Fintype.card V := by
          rw [Set.toFinset_card]
          exact (Fintype.card_congr e.toRelIso.toEquiv).symm
        have huniv : S.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
        change S = Set.univ
        rw [← Set.coe_toFinset S, huniv, Finset.coe_univ] }
  exact Nat.card_unique

lemma orderedIndCount_eq_zero_of_card_lt {W V : Type*} [Fintype W] [Fintype V]
    [LinearOrder W] [LinearOrder V] (H : SimpleGraph W) (G : SimpleGraph V)
    (hlt : Fintype.card V < Fintype.card W) :
    orderedIndCount H G = 0 := by
  rw [orderedIndCount_eq_card_emb]
  have : IsEmpty (H ↪og G) := ⟨fun f => by
    have := Fintype.card_le_of_injective f f.injective
    omega⟩
  exact Nat.card_of_isEmpty

lemma orderedIndCount_eq_zero_of_not_iso {W V : Type*} [Fintype W] [Fintype V]
    [LinearOrder W] [LinearOrder V] (H : SimpleGraph W) (G : SimpleGraph V)
    (hcard : Fintype.card W = Fintype.card V) (hne : IsEmpty (H ≃og G)) :
    orderedIndCount H G = 0 := by
  rw [orderedIndCount_eq_card_emb]
  have : IsEmpty (H ↪og G) := ⟨fun f => by
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
      ⟨f.injective, hcard⟩
    exact hne.false
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := f.strictMono.le_iff_le
        map_adj_iff' := f.map_adj_iff }⟩
  exact Nat.card_of_isEmpty

lemma orderedIndCount_congr_left {W V₁ V₂ : Type*} [LinearOrder W] [LinearOrder V₁]
    [LinearOrder V₂] (H : SimpleGraph W) {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃og G₂) :
    orderedIndCount H G₁ = orderedIndCount H G₂ := by
  rw [orderedIndCount_def, orderedIndCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨S, hS⟩ => ⟨e '' S, hS.map fun f => f.trans (e.induceImage S)⟩
      invFun := fun ⟨T, hT⟩ =>
        ⟨e.toRelIso.symm '' T, hT.map fun f => f.trans (e.symm.induceImage T)⟩
      left_inv := fun ⟨S, _⟩ => Subtype.ext (by
        ext x; simp only [Set.mem_image]
        exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ => by
          have : z = x := by
            calc z = e.toRelIso.symm (e z) := (e.symm_apply_apply z).symm
            _ = e.toRelIso.symm y := by rw [hzy]
            _ = x := hyx
          exact this ▸ hz,
          fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩)
      right_inv := fun ⟨T, _⟩ => Subtype.ext (by
        ext y; simp only [Set.mem_image]
        exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ => by
          have : z = y := by
            calc z = e (e.toRelIso.symm z) := (e.apply_symm_apply z).symm
            _ = e x := by rw [hzx]
            _ = y := hxy
          exact this ▸ hz,
          fun hy => ⟨e.toRelIso.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩) }

lemma orderedIndCount_congr_right {W₁ W₂ V : Type*} [LinearOrder W₁] [LinearOrder W₂]
    [LinearOrder V] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃og H₂) (G : SimpleGraph V) :
    orderedIndCount H₁ G = orderedIndCount H₂ G := by
  rw [orderedIndCount_def, orderedIndCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨S, hS⟩ => ⟨S, hS.map fun f => e.symm.trans f⟩
      invFun := fun ⟨S, hS⟩ => ⟨S, hS.map fun f => e.trans f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma orderedIndCount_pos_iff {W V : Type*} [Finite W] [Finite V]
    [LinearOrder W] [LinearOrder V] (H : SimpleGraph W) (G : SimpleGraph V) :
    0 < orderedIndCount H G ↔ Nonempty (H ↪og G) := by
  rw [orderedIndCount_eq_card_emb]
  have : Finite (H ↪og G) :=
    Finite.of_injective (fun f : H ↪og G => (f : W → V)) DFunLike.coe_injective
  exact Nat.card_pos_iff.trans ⟨fun h => h.1, fun h => ⟨h, this⟩⟩

lemma orderedIndCount_eq_of_isolated_padding {W V₁ V₂ : Type*} [LinearOrder W]
    [LinearOrder V₁] [LinearOrder V₂] {H : SimpleGraph W} (hH : IsPureGraph H)
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (ι : G₁ ↪og G₂)
    (hiso : ∀ v : V₂, v ∉ Set.range ι → ∀ w : V₂, ¬ G₂.Adj v w) :
    orderedIndCount H G₂ = orderedIndCount H G₁ := by
  rw [orderedIndCount_def, orderedIndCount_def]
  refine Nat.card_congr ?_
  have hsub : ∀ {S : Set V₂}, Nonempty (H ≃og G₂.induce S) → S ⊆ Set.range ι := by
    rintro S ⟨e⟩ v hv
    obtain ⟨w, hw⟩ := hH (e.toRelIso.symm ⟨v, hv⟩)
    have hadj : (G₂.induce S).Adj ⟨v, hv⟩ (e w) := by
      have hw' : (G₂.induce S).Adj (e (e.toRelIso.symm ⟨v, hv⟩)) (e w) :=
        e.map_adj_iff.mpr hw
      simpa [OrderedGraphIso.apply_symm_apply] using hw'
    by_contra hnot
    exact hiso v hnot (e w).1 hadj
  have toIso : ∀ {S : Set V₂}, Nonempty (H ≃og G₂.induce S) → H ≃og G₁.induce (ι ⁻¹' S) := by
    intro S hS
    let e := Classical.choice hS
    let eqv : W ≃ ↑(ι ⁻¹' S) :=
      (e.toRelIso.toEquiv).trans
        { toFun := fun ⟨v, hv⟩ => ⟨Classical.choose (hsub hS hv), by
            have hspec := Classical.choose_spec (hsub hS hv)
            change ι (Classical.choose (hsub hS hv)) = v at hspec
            change ι (Classical.choose (hsub hS hv)) ∈ S
            rwa [hspec]⟩
          invFun := fun ⟨u, hu⟩ => ⟨ι u, hu⟩
          left_inv := fun ⟨v, hv⟩ => Subtype.ext (Classical.choose_spec (hsub hS hv))
          right_inv := fun ⟨u, hu⟩ => Subtype.ext (ι.injective
            (Classical.choose_spec (hsub hS (by exact hu)))) }
    exact
      { toEquiv := eqv
        map_rel_iff' := fun {a b} => by
          change (Classical.choose (hsub hS (e a).2) ≤
            Classical.choose (hsub hS (e b).2)) ↔ a ≤ b
          rw [← ι.strictMono.le_iff_le,
            Classical.choose_spec (hsub hS (e a).2),
            Classical.choose_spec (hsub hS (e b).2)]
          exact e.le_iff_le
        map_adj_iff' := fun {a b} => by
          change G₁.Adj (Classical.choose (hsub hS (e a).2))
            (Classical.choose (hsub hS (e b).2)) ↔ H.Adj a b
          rw [← ι.map_adj_iff,
            Classical.choose_spec (hsub hS (e a).2),
            Classical.choose_spec (hsub hS (e b).2)]
          exact e.map_adj_iff }
  have fromIso : ∀ {T : Set V₁}, (H ≃og G₁.induce T) → H ≃og G₂.induce (ι '' T) := by
    intro T e
    let eqv : W ≃ ↑(ι '' T) :=
      (e.toRelIso.toEquiv).trans (Equiv.Set.image ι T ι.injective)
    exact
      { toEquiv := eqv
        map_rel_iff' := fun {a b} => by
          change ι (e a).1 ≤ ι (e b).1 ↔ a ≤ b
          rw [ι.strictMono.le_iff_le]
          exact e.le_iff_le
        map_adj_iff' := fun {a b} => by
          change G₂.Adj (ι (e a).1) (ι (e b).1) ↔ H.Adj a b
          rw [ι.map_adj_iff]
          exact e.map_adj_iff }
  refine
    { toFun := fun ⟨S, hS⟩ => ⟨ι ⁻¹' S, ⟨toIso hS⟩⟩
      invFun := fun ⟨T, hT⟩ => ⟨ι '' T, hT.map fromIso⟩
      left_inv := fun ⟨S, hS⟩ => Subtype.ext <| Set.ext fun v => by
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hv
          obtain ⟨u, rfl⟩ := hsub hS hv
          exact ⟨u, hv, rfl⟩
      right_inv := fun ⟨T, _⟩ => Subtype.ext <| Set.ext fun u => by
        simp [ι.injective.eq_iff] }

end Papers.lipics_mfcs_2025_23

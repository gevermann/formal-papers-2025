module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14530.WeakMorphisms
public import PaperLib.Combinatorics.SimpleGraph.Covering
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Covering Projections of Graphs and Voltage Adjacency Decomposition

Formalization of Section 2.2 (Definition 2.8, Example 2.9, and voltage representation
Equation (2.21)) of Yanga Bavuma, Francesco G. Russo, and Stefano Spessato,
*On the subdirect product of graph bundles* (`arXiv:2507.14530`), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Star neighborhoods and graph coverings**: `starNeighborhood`, `WeakHom.starMap`,
  `IsCovering`, `isCovering_iff`, `isCovering_iff_isStrongCovering`, `IsCovering.isStrongCovering`,
  `IsKFoldCovering`, `isKFoldCovering_iff`, `IsCovering.fiberEquivOfAdj`,
  `IsCovering.fiberEquivOfAdj_symm`.
- **Voltage representation of $k$-fold coverings**: `coveringVoltage`, `coveringVoltage_symm`,
  `coveringVertexEquiv`, `voltageAdjMatrix`, `adjMatrix_reindex_coveringVertexEquiv`,
  `IsKFoldCovering.exists_adjMatrix_reindex`.
- **Cycle covering example**: `cycleCover`, `preservesEdges_cycleCover`,
  `isKFoldCovering_cycleCover`, `cycleCover6To3`, `isKFoldCovering_cycleCover6To3`,
  `cycleGraphThreeIsoCompleteGraphFinThree`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section
 (lines 341–395):
- Definition 2.8 and Equation (2.21): `starNeighborhood`, `WeakHom.starMap`,
  `IsCovering`, `isCovering_iff`, `isCovering_iff_isStrongCovering` (bridging to
  `SimpleGraph.IsStrongCovering`), `IsKFoldCovering`, `isKFoldCovering_iff`,
  `IsCovering.fiberEquivOfAdj`, `coveringVoltage`, `coveringVertexEquiv`, `voltageAdjMatrix`,
  `adjMatrix_reindex_coveringVertexEquiv`.
- : `cycleCover`, `isKFoldCovering_cycleCover`, `cycleCover6To3`,
  `isKFoldCovering_cycleCover6To3`, `cycleGraphThreeIsoCompleteGraphFinThree` (`C₃ ≅ K₃`).

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_14530

open SimpleGraph
open PaperLib

/-! ### 1. Star Neighborhoods and Covering Projections -/

section Coverings

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **star neighborhood** `starNeighborhood G v` has vertex set
`{w : V // w = v ∨ G.Adj v w}` and edges only between `v` and its neighbors in `G`. -/
def starNeighborhood (G : SimpleGraph V) (v : V) :
    SimpleGraph {w : V // w = v ∨ G.Adj v w} where
  Adj a b := (a.1 = v ∧ G.Adj v b.1) ∨ (b.1 = v ∧ G.Adj v a.1)
  symm.symm _ _ h := h.symm
  loopless.irrefl a h := by
    rcases h with ⟨ha, hadj⟩ | ⟨ha, hadj⟩ <;>
      exact G.loopless.irrefl v (by rw [ha] at hadj; exact hadj)

/-- Definitional expansion of `starNeighborhood`. -/
theorem starNeighborhood_def (G : SimpleGraph V) (v : V) :
    (starNeighborhood G v).Adj = fun a b ↦
      (a.1 = v ∧ G.Adj v b.1) ∨ (b.1 = v ∧ G.Adj v a.1) := rfl

@[simp, grind =]
theorem starNeighborhood_adj (G : SimpleGraph V) (v : V)
    (a b : {w : V // w = v ∨ G.Adj v w}) :
    (starNeighborhood G v).Adj a b ↔
      (a.1 = v ∧ G.Adj v b.1) ∨ (b.1 = v ∧ G.Adj v a.1) := Iff.rfl

instance instDecidableRelStarNeighborhoodAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : DecidableRel (starNeighborhood G v).Adj :=
  fun a b ↦ inferInstanceAs
    (Decidable ((a.1 = v ∧ G.Adj v b.1) ∨ (b.1 = v ∧ G.Adj v a.1)))

/-- Restriction `p.starMap x` of a weak morphism `p : WeakHom G H` to `starNeighborhood G x`. -/
def WeakHom.starMap (p : WeakHom G H) (x : V) :
    WeakHom (starNeighborhood G x) (starNeighborhood H (p x)) where
  toFun w := ⟨p w.1, by
    rcases w.2 with hx | hxw
    · exact Or.inl (congrArg p hx)
    · exact (p.map_adj_or_eq hxw).imp Eq.symm _root_.id⟩
  map_adj_or_eq' {a b} hab := by
    rcases hab with ⟨ha, hxb⟩ | ⟨hb, hxa⟩
    · rcases p.map_adj_or_eq hxb with heq | hadj
      · exact Or.inl (Subtype.ext ((congrArg p ha).trans heq))
      · exact Or.inr (Or.inl ⟨congrArg p ha, hadj⟩)
    · rcases p.map_adj_or_eq hxa with heq | hadj
      · exact Or.inl (Subtype.ext ((congrArg p hb).trans heq).symm)
      · exact Or.inr (Or.inr ⟨congrArg p hb, hadj⟩)

/-- Definitional expansion of `WeakHom.starMap`. -/
theorem WeakHom.starMap_def (p : WeakHom G H) (x : V) (w : {w : V // w = x ∨ G.Adj x w}) :
    (p.starMap x w).1 = p w.1 := rfl
@[simp, grind =] theorem WeakHom.starMap_apply (p : WeakHom G H) (x : V)
    (w : {w : V // w = x ∨ G.Adj x w}) : (p.starMap x w).1 = p w.1 := rfl

/-- A weak morphism `p : WeakHom G H` is a **covering projection** if it is surjective and each
star restriction `p.starMap x` admits a two-sided `WeakHom` inverse. -/
def IsCovering (G : SimpleGraph V) (H : SimpleGraph W) (p : WeakHom G H) : Prop :=
  Function.Surjective p ∧
    ∀ x : V, ∃ l : WeakHom (starNeighborhood H (p x)) (starNeighborhood G x),
      l.comp (p.starMap x) = WeakHom.id _ ∧ (p.starMap x).comp l = WeakHom.id _

/-- Definitional expansion of `IsCovering`. -/
theorem isCovering_def (G : SimpleGraph V) (H : SimpleGraph W) (p : WeakHom G H) :
    IsCovering G H p = (Function.Surjective p ∧
      ∀ x : V, ∃ l : WeakHom (starNeighborhood H (p x)) (starNeighborhood G x),
        l.comp (p.starMap x) = WeakHom.id _ ∧ (p.starMap x).comp l = WeakHom.id _) := rfl

/-- A covering projection `IsCovering G H p` is equivalent to `p` being surjective,
edge-preserving, and uniquely lifting neighbors. -/
@[simp, grind =]
theorem isCovering_iff {G : SimpleGraph V} {H : SimpleGraph W} {p : WeakHom G H} :
    IsCovering G H p ↔
      Function.Surjective p ∧ p.PreservesEdges ∧
        ∀ x u, H.Adj (p x) u → ∃! y, G.Adj x y ∧ p y = u := by
  constructor
  · rintro ⟨hsurj, hloc⟩
    have hpres : p.PreservesEdges := fun {x y} hxy ↦ by
      obtain ⟨l, hlL, _⟩ := hloc x
      let x' : {w : V // w = x ∨ G.Adj x w} := ⟨x, Or.inl rfl⟩
      let y' : {w : V // w = x ∨ G.Adj x w} := ⟨y, Or.inr hxy⟩
      have hne : x' ≠ y' := fun h ↦ G.ne_of_adj hxy (congrArg Subtype.val h)
      have hpne : p x ≠ p y := fun hp ↦ hne <| by
        have hst : p.starMap x x' = p.starMap x y' := Subtype.ext hp
        simpa [← WeakHom.comp_apply, hlL] using congrArg l hst
      exact (p.map_adj_or_eq hxy).resolve_left hpne
    refine ⟨hsurj, hpres, fun x u hxu ↦ ?_⟩
    obtain ⟨l, hlL, hlR⟩ := hloc x
    let px' : {w : W // w = p x ∨ H.Adj (p x) w} := ⟨p x, Or.inl rfl⟩
    let u' : {w : W // w = p x ∨ H.Adj (p x) w} := ⟨u, Or.inr hxu⟩
    have hlpx : l px' = ⟨x, Or.inl rfl⟩ := by
      rw [← (Subtype.ext rfl : p.starMap x ⟨x, Or.inl rfl⟩ = px')]
      exact DFunLike.congr_fun hlL ⟨x, Or.inl rfl⟩
    have hpy' : p (l u').1 = u := congrArg Subtype.val (DFunLike.congr_fun hlR u')
    have hne_l : l px' ≠ l u' := fun h ↦ H.ne_of_adj hxu <| by
      have hpxr := DFunLike.congr_fun hlR px'; have hur := DFunLike.congr_fun hlR u'
      simp only [WeakHom.comp_apply, WeakHom.id_apply] at hpxr hur
      exact congrArg Subtype.val (hpxr.symm.trans ((congrArg (p.starMap x) h).trans hur))
    have hadj_star : (starNeighborhood G x).Adj (l px') (l u') :=
      (l.map_adj_or_eq (Or.inl ⟨rfl, hxu⟩ : (starNeighborhood H (p x)).Adj px' u')).resolve_left
        hne_l
    have hxy' : G.Adj x (l u').1 := by
      rw [hlpx] at hadj_star
      rcases hadj_star with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd (h : G.Adj x x) (G.loopless.irrefl x)
    refine ⟨(l u').1, ⟨hxy', hpy'⟩, fun y ⟨hxy, hpy⟩ ↦ ?_⟩
    have hmap : p.starMap x ⟨y, Or.inr hxy⟩ = u' := Subtype.ext hpy
    have hll := DFunLike.congr_fun hlL ⟨y, Or.inr hxy⟩
    simp only [WeakHom.comp_apply, WeakHom.id_apply] at hll
    exact congrArg Subtype.val (hll.symm.trans (congrArg l hmap))
  · rintro ⟨hsurj, hpres, hlift⟩
    refine ⟨hsurj, fun x ↦ ?_⟩
    classical
    have hbij : Function.Bijective (p.starMap x) := by
      constructor
      · intro a b hab
        have hpab : p a.1 = p b.1 := congrArg Subtype.val hab
        rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
        · exact Subtype.ext (ha.trans hb.symm)
        · exact absurd ((congrArg p ha).symm.trans hpab) (H.ne_of_adj (hpres hb))
        · exact absurd ((congrArg p hb).symm.trans hpab.symm) (H.ne_of_adj (hpres ha))
        · obtain ⟨_, _, hyu⟩ := hlift x (p a.1) (hpres ha)
          exact Subtype.ext ((hyu a.1 ⟨ha, rfl⟩).trans (hyu b.1 ⟨hb, hpab.symm⟩).symm)
      · rintro ⟨u, hu | hxu⟩
        · exact ⟨⟨x, Or.inl rfl⟩, Subtype.ext hu.symm⟩
        · obtain ⟨y, ⟨hxy, hpy⟩, _⟩ := hlift x u hxu
          exact ⟨⟨y, Or.inr hxy⟩, Subtype.ext hpy⟩
    let e := Equiv.ofBijective (p.starMap x) hbij
    let l : WeakHom (starNeighborhood H (p x)) (starNeighborhood G x) :=
      { toFun := e.symm
        map_adj_or_eq' := fun {a b} hab ↦ by
          have hx0 : e ⟨x, Or.inl rfl⟩ = ⟨p x, Or.inl rfl⟩ := Subtype.ext rfl
          have hlift_center : ∀ c, c.1 = p x → e.symm c = ⟨x, Or.inl rfl⟩ := fun c hc ↦
            e.injective (by rw [e.apply_symm_apply, hx0]; exact Subtype.ext hc)
          have hlift_nbr : ∀ c, H.Adj (p x) c.1 → G.Adj x (e.symm c).1 := fun c hc ↦
            (e.symm c).2.resolve_left fun hcx ↦ H.ne_of_adj hc <| by
              have hc' : p (e.symm c).1 = c.1 := congrArg Subtype.val (e.apply_symm_apply c)
              rwa [hcx] at hc'
          rcases hab with ⟨ha, hxb⟩ | ⟨hb, hxa⟩
          · exact Or.inr (Or.inl ⟨congrArg Subtype.val (hlift_center a ha), hlift_nbr b hxb⟩)
          · exact Or.inr (Or.inr ⟨congrArg Subtype.val (hlift_center b hb), hlift_nbr a hxa⟩) }
    exact ⟨l, by ext w; exact congrArg Subtype.val (e.symm_apply_apply w),
      by ext u; exact congrArg Subtype.val (e.apply_symm_apply u)⟩

/-- Equivalence between `IsCovering G H p` (star-neighborhood inverses) and the canonical
`SimpleGraph.IsStrongCovering` predicate together with surjectivity and edge preservation. -/
theorem isCovering_iff_isStrongCovering {G : SimpleGraph V} {H : SimpleGraph W} {p : WeakHom G H} :
    IsCovering G H p ↔
      Function.Surjective p ∧ p.PreservesEdges ∧ SimpleGraph.IsStrongCovering G H p := by
  rw [isCovering_iff, SimpleGraph.isStrongCovering_iff]
  exact ⟨fun ⟨hs, hp, hl⟩ ↦ ⟨hs, hp, fun _ _ h ↦ hp h, hl⟩,
    fun ⟨hs, hp, _, hl⟩ ↦ ⟨hs, hp, hl⟩⟩

/-- Every covering projection `IsCovering G H p` satisfies `SimpleGraph.IsStrongCovering`. -/
theorem IsCovering.isStrongCovering {p : WeakHom G H} (hcov : IsCovering G H p) :
    SimpleGraph.IsStrongCovering G H p :=
  (isCovering_iff_isStrongCovering.mp hcov).2.2

/-- A **$k$-fold covering** of `H` is a covering projection `p : WeakHom G H` whose fibers all
admit bijections to `Fin k`. -/
def IsKFoldCovering (G : SimpleGraph V) (H : SimpleGraph W) (p : WeakHom G H) (k : ℕ) : Prop :=
  IsCovering G H p ∧ ∀ v : W, Nonempty ((p ⁻¹' {v}) ≃ Fin k)

/-- Definitional expansion of `IsKFoldCovering`. -/
theorem isKFoldCovering_def (G : SimpleGraph V) (H : SimpleGraph W) (p : WeakHom G H) (k : ℕ) :
    IsKFoldCovering G H p k =
      (IsCovering G H p ∧ ∀ v : W, Nonempty ((p ⁻¹' {v}) ≃ Fin k)) := rfl
theorem isKFoldCovering_iff_isCovering {G : SimpleGraph V} {H : SimpleGraph W}
    {p : WeakHom G H} {k : ℕ} :
    IsKFoldCovering G H p k ↔ IsCovering G H p ∧ ∀ v : W, Nonempty ((p ⁻¹' {v}) ≃ Fin k) := Iff.rfl

/-- Logical characterization of a $k$-fold covering. -/
@[simp, grind =] theorem isKFoldCovering_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {p : WeakHom G H} {k : ℕ} :
    IsKFoldCovering G H p k ↔
      Function.Surjective p ∧ p.PreservesEdges ∧
        (∀ x u, H.Adj (p x) u → ∃! y, G.Adj x y ∧ p y = u) ∧
        ∀ v : W, Nonempty ((p ⁻¹' {v}) ≃ Fin k) := by simp [isKFoldCovering_def, and_assoc]

/-- Every $k$-fold covering is a covering projection. -/
theorem IsKFoldCovering.isCovering {p : WeakHom G H} {k : ℕ} (h : IsKFoldCovering G H p k) :
    IsCovering G H p := h.1
/-- Every fiber of a $k$-fold covering admits a bijection to `Fin k`. -/
theorem IsKFoldCovering.nonempty_fiberEquiv {p : WeakHom G H} {k : ℕ}
    (h : IsKFoldCovering G H p k) (v : W) : Nonempty ((p ⁻¹' {v}) ≃ Fin k) := h.2 v

namespace IsCovering

/-- A covering projection is surjective on vertices. -/
theorem surjective {p : WeakHom G H} (hcov : IsCovering G H p) : Function.Surjective p :=
  (isCovering_iff.mp hcov).1
/-- A covering projection preserves edges. -/
theorem preservesEdges {p : WeakHom G H} (hcov : IsCovering G H p) : p.PreservesEdges :=
  (isCovering_iff.mp hcov).2.1
/-- Every neighbor of `p x` in `H` lifts uniquely to a neighbor of `x` in `G`. -/
theorem existsUnique_adj_lift {p : WeakHom G H} (hcov : IsCovering G H p) (x : V) (u : W)
    (hxu : H.Adj (p x) u) : ∃! y : V, G.Adj x y ∧ p y = u :=
  (isCovering_iff.mp hcov).2.2 x u hxu

/-- Canonical fiber bijection `(p ⁻¹' {v}) ≃ (p ⁻¹' {w})` along an edge `H.Adj v w`, given by
unique neighbor lifting in `G`. -/
noncomputable def fiberEquivOfAdj {p : WeakHom G H} (hcov : IsCovering G H p)
    {v w : W} (hvw : H.Adj v w) : (p ⁻¹' {v}) ≃ (p ⁻¹' {w}) where
  toFun x := ⟨Classical.choose (hcov.existsUnique_adj_lift x.1 w
      ((x.2 : p x.1 = v).symm ▸ hvw)).exists,
    (Classical.choose_spec (hcov.existsUnique_adj_lift x.1 w
      ((x.2 : p x.1 = v).symm ▸ hvw)).exists).2⟩
  invFun y := ⟨Classical.choose (hcov.existsUnique_adj_lift y.1 v
      ((y.2 : p y.1 = w).symm ▸ hvw.symm)).exists,
    (Classical.choose_spec (hcov.existsUnique_adj_lift y.1 v
      ((y.2 : p y.1 = w).symm ▸ hvw.symm)).exists).2⟩
  left_inv x := by
    let hx := hcov.existsUnique_adj_lift x.1 w ((x.2 : p x.1 = v).symm ▸ hvw)
    let y : V := Classical.choose hx.exists
    have hy : G.Adj x.1 y ∧ p y = w := Classical.choose_spec hx.exists
    let hy' := hcov.existsUnique_adj_lift y v (hy.2.symm ▸ hvw.symm)
    exact Subtype.ext (hy'.unique (Classical.choose_spec hy'.exists) ⟨hy.1.symm, x.2⟩)
  right_inv y := by
    let hy := hcov.existsUnique_adj_lift y.1 v ((y.2 : p y.1 = w).symm ▸ hvw.symm)
    let x : V := Classical.choose hy.exists
    have hx : G.Adj y.1 x ∧ p x = v := Classical.choose_spec hy.exists
    let hx' := hcov.existsUnique_adj_lift x w (hx.2.symm ▸ hvw)
    exact Subtype.ext (hx'.unique (Classical.choose_spec hx'.exists) ⟨hx.1.symm, y.2⟩)

/-- Definitional expansion of `IsCovering.fiberEquivOfAdj`. -/
theorem fiberEquivOfAdj_def {p : WeakHom G H} (hcov : IsCovering G H p)
    {v w : W} (hvw : H.Adj v w) (x : p ⁻¹' {v}) :
    (hcov.fiberEquivOfAdj hvw x).1 =
      Classical.choose (hcov.existsUnique_adj_lift x.1 w ((x.2 : p x.1 = v).symm ▸ hvw)).exists :=
  rfl

@[simp] theorem fiberEquivOfAdj_symm {p : WeakHom G H} (hcov : IsCovering G H p)
    {v w : W} (hvw : H.Adj v w) : (hcov.fiberEquivOfAdj hvw).symm = hcov.fiberEquivOfAdj hvw.symm :=
  rfl

/-- The vertex `hcov.fiberEquivOfAdj hvw x` is adjacent to `x` in `G`. -/
theorem adj_fiberEquivOfAdj {p : WeakHom G H} (hcov : IsCovering G H p)
    {v w : W} (hvw : H.Adj v w) (x : p ⁻¹' {v}) :
    G.Adj x.1 (hcov.fiberEquivOfAdj hvw x).1 :=
  (Classical.choose_spec (hcov.existsUnique_adj_lift x.1 w
    ((x.2 : p x.1 = v).symm ▸ hvw)).exists).1

/-- `hcov.fiberEquivOfAdj hvw x = y` if and only if `x` and `y` are adjacent in `G`. -/
theorem fiberEquivOfAdj_eq_iff {p : WeakHom G H} (hcov : IsCovering G H p)
    {v w : W} (hvw : H.Adj v w) {x : p ⁻¹' {v}} {y : p ⁻¹' {w}} :
    hcov.fiberEquivOfAdj hvw x = y ↔ G.Adj x.1 y.1 :=
  ⟨fun h ↦ h ▸ hcov.adj_fiberEquivOfAdj hvw x, fun h ↦ Subtype.ext <|
    (hcov.existsUnique_adj_lift x.1 w ((x.2 : p x.1 = v).symm ▸ hvw)).unique
      (Classical.choose_spec (hcov.existsUnique_adj_lift x.1 w
        ((x.2 : p x.1 = v).symm ▸ hvw)).exists) ⟨h, y.2⟩⟩

end IsCovering
end Coverings

/-! ### 2. Voltage Representation of $k$-Fold Coverings -/

section VoltageRepresentation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {p : WeakHom G H} {k : ℕ}

/-- The **voltage permutation** `coveringVoltage hcov σ v w hvw : Equiv.Perm (Fin k)` associated to
an oriented edge `hvw : H.Adj v w` and fiber labelings `σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k`. -/
noncomputable def coveringVoltage (hcov : IsCovering G H p)
    (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k) (v w : W) (hvw : H.Adj v w) : Equiv.Perm (Fin k) :=
  ((σ v).symm.trans (hcov.fiberEquivOfAdj hvw)).trans (σ w)

/-- Definitional expansion of `coveringVoltage`. -/
theorem coveringVoltage_def (hcov : IsCovering G H p) (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k)
    (v w : W) (hvw : H.Adj v w) :
    coveringVoltage hcov σ v w hvw =
      ((σ v).symm.trans (hcov.fiberEquivOfAdj hvw)).trans (σ w) := rfl

@[simp, grind =]
theorem coveringVoltage_apply (hcov : IsCovering G H p) (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k)
    (v w : W) (hvw : H.Adj v w) (i : Fin k) :
    coveringVoltage hcov σ v w hvw i = σ w (hcov.fiberEquivOfAdj hvw ((σ v).symm i)) := rfl

/-- Reversing the orientation of an edge inverts its covering voltage permutation. -/
theorem coveringVoltage_symm (hcov : IsCovering G H p) (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k)
    {v w : W} (hvw : H.Adj v w) :
    (coveringVoltage hcov σ v w hvw)⁻¹ = coveringVoltage hcov σ w v hvw.symm := by
  ext i; rw [Equiv.Perm.inv_def]; simp [coveringVoltage_def]

/-- Vertex bijection `V ≃ W × Fin k` induced by `p : WeakHom G H` and fiber labelings
`σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k`. -/
def coveringVertexEquiv (p : WeakHom G H) (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k) :
    V ≃ W × Fin k where
  toFun v := (p v, σ (p v) ⟨v, rfl⟩)
  invFun x := ((σ x.1).symm x.2).1
  left_inv v := by change ((σ (p v)).symm (σ (p v) ⟨v, rfl⟩)).1 = v; simp
  right_inv x := by
    rcases x with ⟨w, i⟩; let y := (σ w).symm i; refine Prod.ext y.2 ?_
    have hcongr : ∀ {u : W} (hu : p y.1 = u), σ (p y.1) ⟨y.1, rfl⟩ = σ u ⟨y.1, hu⟩ := by
      rintro u rfl; rfl
    change σ (p y.1) ⟨y.1, rfl⟩ = i; rw [hcongr y.2]; exact (σ w).apply_symm_apply i

/-- Definitional expansion of `coveringVertexEquiv`. -/
theorem coveringVertexEquiv_def (p : WeakHom G H) (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k)
    (v : V) : coveringVertexEquiv p σ v = (p v, σ (p v) ⟨v, rfl⟩) := rfl
@[simp, grind =] theorem coveringVertexEquiv_apply (p : WeakHom G H)
    (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k) (v : V) :
    coveringVertexEquiv p σ v = (p v, σ (p v) ⟨v, rfl⟩) := rfl
@[simp, grind =] theorem coveringVertexEquiv_symm_apply (p : WeakHom G H)
    (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k) (w : W) (i : Fin k) :
    (coveringVertexEquiv p σ).symm (w, i) = ((σ w).symm i).1 := rfl

/-- Generalized voltage adjacency matrix `voltageAdjMatrix H φ ψ R` of a voltage assignment
`φ : ∀ v w : W, H.Adj v w → α` at `ψ : α`. -/
noncomputable def voltageAdjMatrix {α : Type*} (H : SimpleGraph W)
    (φ : ∀ v w : W, H.Adj v w → α) (ψ : α) (R : Type*) [Zero R] [One R] : Matrix W W R :=
  Matrix.of fun v w ↦ by classical exact if ∃ h : H.Adj v w, φ v w h = ψ then 1 else 0

/-- Definitional expansion of `voltageAdjMatrix`. -/
theorem voltageAdjMatrix_def {α : Type*} (H : SimpleGraph W)
    (φ : ∀ v w : W, H.Adj v w → α) (ψ : α) (R : Type*) [Zero R] [One R] :
    voltageAdjMatrix H φ ψ R = Matrix.of fun v w ↦ by
      classical exact if ∃ h : H.Adj v w, φ v w h = ψ then 1 else 0 := rfl

/-- Entrywise evaluation of `voltageAdjMatrix` with decidable adjacency and voltage equality. -/
theorem voltageAdjMatrix_apply {α : Type*} (H : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableEq α] (φ : ∀ v w : W, H.Adj v w → α) (ψ : α) (R : Type*) [Zero R] [One R]
    (v w : W) :
    voltageAdjMatrix H φ ψ R v w =
      if h : H.Adj v w then (if φ v w h = ψ then 1 else 0) else 0 := by
  classical
  rw [voltageAdjMatrix_def, Matrix.of_apply]
  by_cases hvw : H.Adj v w <;> simp [hvw]

/-- Evaluation of `voltageAdjMatrix` on an adjacent pair `hvw : H.Adj v w`. -/
theorem voltageAdjMatrix_apply_of_adj {α : Type*} {H : SimpleGraph W} [DecidableEq α]
    (φ : ∀ v w : W, H.Adj v w → α) (ψ : α) (R : Type*) [Zero R] [One R]
    {v w : W} (hvw : H.Adj v w) :
    voltageAdjMatrix H φ ψ R v w = if φ v w hvw = ψ then 1 else 0 := by
  classical
  rw [voltageAdjMatrix_def, Matrix.of_apply]
  by_cases heq : φ v w hvw = ψ <;> simp [hvw, heq]

/-- Evaluation of `voltageAdjMatrix` on a non-adjacent pair gives `0`. -/
theorem voltageAdjMatrix_apply_of_not_adj {α : Type*} {H : SimpleGraph W}
    (φ : ∀ v w : W, H.Adj v w → α) (ψ : α) (R : Type*) [Zero R] [One R]
    {v w : W} (hn : ¬ H.Adj v w) : voltageAdjMatrix H φ ψ R v w = 0 := by
  classical
  rw [voltageAdjMatrix_def, Matrix.of_apply]
  simp [hn]

/-- **Kronecker voltage representation of a $k$-fold covering**: reindexing `G.adjMatrix R` along
`coveringVertexEquiv p σ` decomposes it as `∑ ψ : Equiv.Perm (Fin k),
voltageAdjMatrix H (coveringVoltage hcov σ) ψ R ⊗ₖ ψ.permMatrix R`. -/
theorem adjMatrix_reindex_coveringVertexEquiv (hcov : IsCovering G H p)
    (σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k) (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    ((G.adjMatrix R).reindex (coveringVertexEquiv p σ) (coveringVertexEquiv p σ)) =
      ∑ ψ : Equiv.Perm (Fin k),
        voltageAdjMatrix H (coveringVoltage hcov σ) ψ R ⊗ₖ ψ.permMatrix R := by
  classical
  ext ⟨v, i⟩ ⟨w, j⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, coveringVertexEquiv_symm_apply,
    coveringVertexEquiv_symm_apply, adjMatrix_apply, Matrix.sum_apply]
  simp only [Matrix.kronecker_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases hvw : H.Adj v w
  · set φ₀ := coveringVoltage hcov σ v w hvw
    have hsum : (∑ ψ : Equiv.Perm (Fin k),
        voltageAdjMatrix H (coveringVoltage hcov σ) ψ R v w * if ψ i = j then (1 : R) else 0) =
        if φ₀ i = j then 1 else 0 := by
      rw [Finset.sum_eq_single φ₀]
      · simp [voltageAdjMatrix_apply_of_adj _ _ _ hvw, φ₀]
      · intro ψ _ hne; simp [voltageAdjMatrix_apply_of_adj _ _ _ hvw, hne.symm, φ₀]
      · intro hmem; exact absurd (Finset.mem_univ φ₀) hmem
    rw [hsum]
    have hadj_iff : G.Adj ((σ v).symm i).1 ((σ w).symm j).1 ↔ φ₀ i = j := by
      rw [← hcov.fiberEquivOfAdj_eq_iff hvw]; exact Equiv.eq_symm_apply (σ w)
    by_cases hadj : G.Adj ((σ v).symm i).1 ((σ w).symm j).1
    · simp [hadj, hadj_iff.mp hadj]
    · simp [hadj, mt hadj_iff.mpr hadj]
  · have hnot : ¬ G.Adj ((σ v).symm i).1 ((σ w).symm j).1 := fun hadj ↦ by
      have hp := hcov.preservesEdges hadj
      rw [((σ v).symm i).2, ((σ w).symm j).2] at hp; exact hvw hp
    simp only [hnot, ↓reduceIte]
    exact (Finset.sum_eq_zero fun ψ _ ↦ by
      rw [voltageAdjMatrix_apply_of_not_adj _ _ _ hvw, zero_mul]).symm

/-- Every $k$-fold covering admits a family of fiber labelings `σ` realizing the Kronecker
voltage decomposition Equation (2.21) of `G.adjMatrix R`. -/
theorem IsKFoldCovering.exists_adjMatrix_reindex (hkcov : IsKFoldCovering G H p k)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    ∃ σ : ∀ v : W, (p ⁻¹' {v}) ≃ Fin k,
      ((G.adjMatrix R).reindex (coveringVertexEquiv p σ) (coveringVertexEquiv p σ)) =
        ∑ ψ : Equiv.Perm (Fin k),
          voltageAdjMatrix H (coveringVoltage hkcov.isCovering σ) ψ R ⊗ₖ ψ.permMatrix R :=
  ⟨fun v ↦ Classical.choice (hkcov.nonempty_fiberEquiv v),
    adjMatrix_reindex_coveringVertexEquiv hkcov.isCovering _ R⟩

end VoltageRepresentation

/-! ### 3. Cycle Coverings (`C_{kn} → C_n`, `C_6 → C_3`, and `C_3 ≃ K_3`) -/

section CycleCoverings

private lemma cycleGraph_adj_iff_sub_or_add {m : ℕ} (hm : 2 ≤ m) [NeZero m] (x y : Fin m) :
    (cycleGraph m).Adj x y ↔ y = x - 1 ∨ y = x + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  change y ∈ (cycleGraph (r + 2)).neighborSet x ↔ y = x - 1 ∨ y = x + 1
  rw [cycleGraph_neighborSet]; simp

private lemma cycle_mod_succ_eq {n k : ℕ} (a : Fin (k * n)) :
    (a.val + 1) % (k * n) % n = (a.val + 1) % n :=
  Nat.mod_mod_of_dvd (a.val + 1) ⟨k, mul_comm k n⟩

private lemma fin_add_one_val_mod {m : ℕ} (hm : 2 ≤ m) [NeZero m] (a : Fin m) :
    (a + 1).val = (a.val + 1) % m := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]

/-- Standard $k$-fold covering projection `cycleCover n k : WeakHom (cycleGraph (k * n))
(cycleGraph n)`, mapping `x ↦ x % n`. -/
def cycleCover (n k : ℕ) : WeakHom (cycleGraph (k * n)) (cycleGraph n) where
  toFun x := match n with
    | 0 => Fin.elim0 (by simpa using x)
    | m + 1 => ⟨x.val % (m + 1), Nat.mod_lt x.val (Nat.succ_pos m)⟩
  map_adj_or_eq' {u v} huv := by
    match n, k with
    | 0, _ => exact u.elim0
    | 1, _ => exact Or.inl (Subsingleton.elim _ _)
    | m + 2, 0 => simp only [zero_mul] at u; exact u.elim0
    | m + 2, k' + 1 =>
      have hkn : 2 ≤ (k' + 1) * (m + 2) := by nlinarith
      have hne : NeZero ((k' + 1) * (m + 2)) := ⟨by omega⟩
      have hadj := (cycleGraph_adj_iff_sub_or_add hkn u v).mp huv
      have hstep : ∀ a : Fin ((k' + 1) * (m + 2)),
          (⟨(a + 1).val % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
            ⟨a.val % (m + 2), Nat.mod_lt _ (by omega)⟩ + 1 := fun a ↦ Fin.ext <| by
        rw [fin_add_one_val_mod hkn, fin_add_one_val_mod (by omega : 2 ≤ m + 2), Fin.val_mk,
          Fin.val_mk, cycle_mod_succ_eq, Nat.mod_add_mod]
      refine Or.inr ((cycleGraph_adj_iff_sub_or_add (by omega : 2 ≤ m + 2) _ _).mpr ?_)
      rcases hadj with rfl | rfl
      · left; apply eq_sub_of_add_eq; simpa [sub_add_cancel] using (hstep (u - 1)).symm
      · right; exact hstep u

/-- Definitional expansion of `cycleCover`. -/
theorem cycleCover_def (n k : ℕ) [NeZero n] (x : Fin (k * n)) :
    (cycleCover n k x).val = x.val % n := by
  cases n with | zero => exact absurd rfl (NeZero.ne 0) | succ m => rfl
@[simp, grind =] theorem cycleCover_apply (n k : ℕ) [NeZero n] (x : Fin (k * n)) :
    (cycleCover n k x).val = x.val % n := cycleCover_def n k x

private lemma cycleCover_add_one {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) [NeZero n]
    [NeZero (k * n)] (x : Fin (k * n)) : cycleCover n k (x + 1) = cycleCover n k x + 1 := by
  apply Fin.ext
  rw [cycleCover_apply, fin_add_one_val_mod hn, cycleCover_apply,
    fin_add_one_val_mod (by nlinarith : 2 ≤ k * n), cycle_mod_succ_eq]
  exact (Nat.mod_add_mod x.val n 1).symm

/-- For `n ≥ 2` and `k ≥ 1`, `cycleCover n k` preserves edges. -/
theorem preservesEdges_cycleCover {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (cycleCover n k).PreservesEdges := by
  intro u v huv
  have hneN : NeZero n := ⟨by omega⟩; have hneKN : NeZero (k * n) := ⟨by nlinarith⟩
  have hadj := (cycleGraph_adj_iff_sub_or_add (by nlinarith : 2 ≤ k * n) u v).mp huv
  refine (cycleGraph_adj_iff_sub_or_add hn _ _).mpr ?_
  rcases hadj with rfl | rfl
  · left; apply eq_sub_of_add_eq
    simpa [sub_add_cancel] using (cycleCover_add_one hn hk (u - 1)).symm
  · right; exact cycleCover_add_one hn hk u

/-- For all `n ≥ 3` and `k ≥ 1`, `cycleCover n k` is a $k$-fold covering of `cycleGraph n` by
`cycleGraph (k * n)`. -/
theorem isKFoldCovering_cycleCover {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    IsKFoldCovering (cycleGraph (k * n)) (cycleGraph n) (cycleCover n k) k := by
  have hneN : NeZero n := ⟨by omega⟩; have hneKN : NeZero (k * n) := ⟨by nlinarith⟩
  have hpres : (cycleCover n k).PreservesEdges := preservesEdges_cycleCover (by omega) hk
  rw [isKFoldCovering_iff]
  refine ⟨?_, hpres, ?_, ?_⟩
  · intro v; refine ⟨⟨v.val, by nlinarith [v.isLt]⟩, Fin.ext ?_⟩; simp [Nat.mod_eq_of_lt v.isLt]
  · intro x u hxu
    have hxu' := (cycleGraph_adj_iff_sub_or_add (by omega : 2 ≤ n) (cycleCover n k x) u).mp hxu
    have hsucc := cycleCover_add_one (by omega) hk x
    have hpred : cycleCover n k (x - 1) = cycleCover n k x - 1 := by
      apply eq_sub_of_add_eq; have h1 := cycleCover_add_one (by omega : 2 ≤ n) hk (x - 1)
      rw [show x - 1 + 1 = x by abel] at h1; exact h1.symm
    have hne : cycleCover n k x - 1 ≠ cycleCover n k x + 1 := fun heq ↦ by
      have h0 : (1 + 1 : Fin n) = 0 := by
        calc (1 + 1 : Fin n) = (cycleCover n k x + 1) - (cycleCover n k x - 1) := by abel
          _ = 0 := by rw [heq, sub_self]
      have h0' := congrArg Fin.val h0
      rw [fin_add_one_val_mod (by omega : 2 ≤ n), Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < n), Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at h0'; omega
    have hadj_pair := cycleGraph_adj_iff_sub_or_add (by nlinarith : 2 ≤ k * n) x
    rcases hxu' with rfl | rfl
    · refine ⟨x - 1, ⟨(hadj_pair (x - 1)).mpr (Or.inl rfl), hpred⟩, fun y ⟨hy, hpy⟩ ↦ ?_⟩
      rcases (hadj_pair y).mp hy with rfl | rfl <;> [rfl; exact absurd (hsucc ▸ hpy) hne.symm]
    · refine ⟨x + 1, ⟨(hadj_pair (x + 1)).mpr (Or.inr rfl), hsucc⟩, fun y ⟨hy, hpy⟩ ↦ ?_⟩
      rcases (hadj_pair y).mp hy with rfl | rfl <;> [exact absurd (hpred ▸ hpy) hne; rfl]
  · intro v
    refine ⟨{
      toFun := fun x ↦ ⟨x.1.val / n, Nat.div_lt_of_lt_mul (mul_comm k n ▸ x.1.isLt)⟩
      invFun := fun q ↦ ⟨⟨q.val * n + v.val, by
        have h1 : q.val + 1 ≤ k := q.isLt; nlinarith [v.isLt]⟩, by
        apply Fin.ext; rw [cycleCover_apply, Fin.val_mk]; simp [Nat.mod_eq_of_lt v.isLt]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| Fin.ext <| by
        have hxmod : x.val % n = v.val := by simpa [cycleCover_apply] using congrArg Fin.val hx
        dsimp; rw [← hxmod, mul_comm, Nat.div_add_mod]
      right_inv := fun q ↦ Fin.ext <| by
        dsimp; rw [mul_comm, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt v.isLt,
          add_zero] }⟩

/-- Explicit $2$-fold covering projection `C₆ → C₃`. -/
def cycleCover6To3 : WeakHom (cycleGraph 6) (cycleGraph 3) := cycleCover 3 2
/-- Definitional expansion of `cycleCover6To3`. -/
theorem cycleCover6To3_def : cycleCover6To3 = cycleCover 3 2 := rfl
@[simp, grind =] theorem cycleCover6To3_apply (x : Fin 6) :
    (cycleCover6To3 x).val = x.val % 3 := cycleCover_apply 3 2 x
/-- `cycleCover6To3` is a $2$-fold covering of `cycleGraph 3` by `cycleGraph 6`. -/
theorem isKFoldCovering_cycleCover6To3 :
    IsKFoldCovering (cycleGraph 6) (cycleGraph 3) cycleCover6To3 2 :=
  isKFoldCovering_cycleCover (by omega) (by omega)

/-- Explicit graph isomorphism `cycleGraph 3 ≃g completeGraph (Fin 3)` (`C₃ ≅ K₃`,
Example 2.9). -/
def cycleGraphThreeIsoCompleteGraphFinThree : cycleGraph 3 ≃g completeGraph (Fin 3) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' {u v} := by revert u v; decide

@[simp] theorem cycleGraphThreeIsoCompleteGraphFinThree_apply (u : Fin 3) :
    cycleGraphThreeIsoCompleteGraphFinThree u = u := rfl

end CycleCoverings

end Papers.arxiv_2507_14530

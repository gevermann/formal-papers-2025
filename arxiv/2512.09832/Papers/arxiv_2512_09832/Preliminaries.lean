module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import TauCeti.Combinatorics.SimpleGraph.RelationalConfiguration
public import TauCeti.ModelTheory.Counting.EquivalenceRelation

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Preliminaries for `Free(G)` Classes of Countable Graphs

This module establishes the foundational graph-theoretic definitions and results for
arXiv:2512.09832 ("Dichotomy results for classes of countable graphs"):

- `FreeGraphClass G` and `FreeClass G`: the class of countably infinite `G`-free simple graphs on
  `ℕ`, both as `Set (SimpleGraph ℕ)` and as an isomorphism-invariant Borel subset of the Polish
  space `TauCeti.RelationalConfiguration FirstOrder.Language.graph ℕ`.
- `freeClass_pathGraph_three_eq_modelsOf`: identification of `Free(P₃)` with the model class of
  `TauCeti.equivalenceRelationSentence`.
- `labeledChainSum` and `isCograph_labeledChainSum`: the labeled chain sum operation on graphs and
  its preservation of `P₄`-freeness (Section 2).
- `forbiddenGH_iff` (Lemma 3.8 / `lemma:forbiddenGH`): for finite graphs `G` and `H` with `H`
  nonempty, `G` is an induced subgraph of `H` iff `Free(G) ⊆ Free(H)`.
- `induced_pathGraph_four_iff_no_cycle` (Fact (a) in Section 4): a finite graph `G` embeds as an
  induced subgraph into `P₄` iff neither `G` nor `Gᶜ` contains an induced cycle `Cₘ` (`m ≥ 3`).
- `proper_induced_pathGraph_four`: every proper induced subgraph of `P₄` embeds into `P₃` or
  `P₃ᶜ`.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration

namespace Papers.arxiv_2512_09832

/-! ### 1. Forbidden induced subgraph classes `Free(G)` -/

section FreeClassDefs

variable {V W : Type*}

/-- The class of countably infinite `G`-free simple graphs on vertex set `ℕ`. -/
def FreeGraphClass (G : SimpleGraph V) : Set (SimpleGraph ℕ) :=
  {H : SimpleGraph ℕ | IsEmpty (G ↪g H)}

/-- The class `Free(G)` of countably infinite `G`-free graphs as a subset of the Polish space
`RelationalConfiguration Language.graph ℕ`. -/
def FreeClass (G : SimpleGraph V) : Set (RelationalConfiguration Language.graph ℕ) :=
  {c | ∃ hc : IsSimpleGraph c, IsEmpty (G ↪g c.toSimpleGraph hc)}

theorem mem_freeGraphClass_iff {G : SimpleGraph V} {H : SimpleGraph ℕ} :
    H ∈ FreeGraphClass G ↔ IsEmpty (G ↪g H) :=
  Iff.rfl

theorem mem_freeClass_iff {G : SimpleGraph V} {c : RelationalConfiguration Language.graph ℕ} :
    c ∈ FreeClass G ↔ ∃ hc : IsSimpleGraph c, IsEmpty (G ↪g c.toSimpleGraph hc) :=
  Iff.rfl

/-- A simple graph on `ℕ` belongs to `FreeGraphClass G` iff its relational configuration belongs
to `FreeClass G`. -/
theorem toRelationalConfiguration_mem_freeClass_iff {G : SimpleGraph V} {H : SimpleGraph ℕ} :
    H.toRelationalConfiguration ∈ FreeClass G ↔ H ∈ FreeGraphClass G := by
  have hsg : IsSimpleGraph H.toRelationalConfiguration :=
    isSimpleGraph_iff.mpr
      ⟨fun u v => by simp [SimpleGraph.eval_toRelationalConfiguration_adjAtom, adj_comm],
       fun v => by simp [SimpleGraph.eval_toRelationalConfiguration_adjAtom]⟩
  have hEq : H.toRelationalConfiguration.toSimpleGraph hsg = H := by
    ext u v
    simp [toSimpleGraph_adj, SimpleGraph.eval_toRelationalConfiguration_adjAtom]
  refine ⟨fun ⟨hc, hne⟩ => ?_, fun hne => ⟨hsg, hEq.symm ▸ hne⟩⟩
  have hEq' : H.toRelationalConfiguration.toSimpleGraph hc = H := by
    ext u v
    simp [toSimpleGraph_adj, SimpleGraph.eval_toRelationalConfiguration_adjAtom]
  exact hEq' ▸ hne

/-- `FreeClass G ⊆ FreeClass H` iff `FreeGraphClass G ⊆ FreeGraphClass H`. -/
theorem freeClass_subset_iff_freeGraphClass_subset {G : SimpleGraph V} {H : SimpleGraph W} :
    FreeClass G ⊆ FreeClass H ↔ FreeGraphClass G ⊆ FreeGraphClass H := by
  refine ⟨fun hsub K hK => ?_, fun hsub c ⟨hc, hne⟩ => ?_⟩
  · exact toRelationalConfiguration_mem_freeClass_iff.mp
      (hsub (toRelationalConfiguration_mem_freeClass_iff.mpr hK))
  · exact ⟨hc, hsub hne⟩

/-- `FreeClass G` is closed under isomorphism of relational configurations. -/
theorem isomorphismInvariant_freeClass (G : SimpleGraph V) :
    IsomorphismInvariant (FreeClass G) := by
  rw [isomorphismInvariant_iff]
  intro c d hcd ⟨hc, hne⟩
  obtain ⟨σ, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
  have hσ : IsSimpleGraph (σ • c) := hc.restrict (⇑σ⁻¹)
  refine ⟨hσ, ⟨fun f => hne.false ?_⟩⟩
  refine { toFun := fun v => σ⁻¹ (f v)
           inj' := fun a b hab => f.injective (σ⁻¹.injective hab)
           map_rel_iff' := fun {a b} => ?_ }
  rw [toSimpleGraph_adj, ← f.map_rel_iff, toSimpleGraph_adj]
  simp [eval_perm_smul]

/-- For every finite graph `G`, `FreeClass G` is a Borel (measurable) subset of
`RelationalConfiguration Language.graph ℕ`. -/
theorem measurableSet_freeClass [Finite V] (G : SimpleGraph V) :
    MeasurableSet (FreeClass G) := by
  classical
  have : Countable (V ↪ ℕ) :=
    Function.Injective.countable (f := fun e : V ↪ ℕ => (e : V → ℕ)) DFunLike.coe_injective
  have hEq : FreeClass G = {c | IsSimpleGraph c} ∩
      ⋂ f : V ↪ ℕ, ⋃ u : V, ⋃ v : V,
        {c | (c.eval (adjAtom (f u) (f v)) = true) ≠ G.Adj u v} := by
    ext c
    simp only [FreeClass, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨hc, hne⟩
      refine ⟨hc, fun f => ?_⟩
      by_contra h
      push Not at h
      exact hne.false ⟨f, fun {u v} => by simpa [toSimpleGraph_adj] using h u v⟩
    · rintro ⟨hc, hall⟩
      refine ⟨hc, ⟨fun e => ?_⟩⟩
      obtain ⟨u, v, huv⟩ := hall e.toEmbedding
      exact huv (by simpa [toSimpleGraph_adj] using e.map_rel_iff (a := u) (b := v))
  rw [hEq]
  refine measurableSet_setOf_isSimpleGraph.inter ?_
  refine MeasurableSet.iInter fun f =>
    MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_
  by_cases h : G.Adj u v
  · have : {c : RelationalConfiguration Language.graph ℕ |
        (c.eval (adjAtom (f u) (f v)) = true) ≠ G.Adj u v} =
        {c | c.eval (adjAtom (f u) (f v)) = false} := by
      ext c; cases c.eval (adjAtom (f u) (f v)) <;> simp [h]
    rw [this]
    exact measurable_eval (adjAtom (f u) (f v)) (measurableSet_singleton false)
  · have : {c : RelationalConfiguration Language.graph ℕ |
        (c.eval (adjAtom (f u) (f v)) = true) ≠ G.Adj u v} =
        {c | c.eval (adjAtom (f u) (f v)) = true} := by
      ext c; cases c.eval (adjAtom (f u) (f v)) <;> simp [h]
    rw [this]
    exact measurable_eval (adjAtom (f u) (f v)) (measurableSet_singleton true)

/-- Graph complementation induces a bijection between `FreeGraphClass G` and
`FreeGraphClass Gᶜ`. -/
theorem compl_mem_freeGraphClass_iff {G : SimpleGraph V} {H : SimpleGraph ℕ} :
    Hᶜ ∈ FreeGraphClass Gᶜ ↔ H ∈ FreeGraphClass G := by
  simp only [FreeGraphClass, Set.mem_ofPred_eq, ← not_nonempty_iff]
  refine not_congr ⟨fun ⟨e⟩ => ⟨⟨e.toEmbedding, fun {u v} => ?_⟩⟩,
    fun ⟨e⟩ => ⟨⟨e.toEmbedding, fun {u v} => ?_⟩⟩⟩
  · have h := e.map_rel_iff (a := u) (b := v)
    simp only [compl_adj, ne_eq, e.injective.eq_iff] at h
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv] at h; tauto
  · have h := e.map_rel_iff (a := u) (b := v)
    change Hᶜ.Adj (e u) (e v) ↔ Gᶜ.Adj u v
    simp only [compl_adj, ne_eq, e.injective.eq_iff, h]

/-- `FreeClass (pathGraph 4)` consists of the simple-graph configurations that are cographs. -/
theorem mem_freeClass_pathGraph_four_iff {c : RelationalConfiguration Language.graph ℕ} :
    c ∈ FreeClass (pathGraph 4) ↔ ∃ hc : IsSimpleGraph c, (c.toSimpleGraph hc).IsCograph :=
  Iff.rfl

/-- A simple graph is `P₃`-free iff adjacency is transitive on distinct vertices. -/
theorem isEmpty_pathGraph_three_iff {H : SimpleGraph V} :
    IsEmpty (pathGraph 3 ↪g H) ↔ ∀ x y z : V, H.Adj x y → H.Adj y z → x ≠ z → H.Adj x z := by
  constructor
  · intro h x y z hxy hyz hxz
    by_contra hnxz
    have hne_xy : x ≠ y := hxy.ne
    have hne_yz : y ≠ z := hyz.ne
    have hnzx : ¬ H.Adj z x := fun h' => hnxz h'.symm
    let f : Fin 3 → V := ![x, y, z]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne_xy hij).elim
      · exact (hxz hij).elim
      · exact (hne_xy hij.symm).elim
      · rfl
      · exact (hne_yz hij).elim
      · exact (hxz hij.symm).elim
      · exact (hne_yz hij.symm).elim
      · rfl
    refine h.false ⟨⟨f, hinj⟩, fun {i j} => ?_⟩
    change H.Adj (f i) (f j) ↔ (pathGraph 3).Adj i j
    fin_cases i <;> fin_cases j <;>
      simp [f, pathGraph_adj, hxy, hxy.symm, hyz, hyz.symm, hnxz, hnzx]
  · intro htrans
    refine ⟨fun e => ?_⟩
    have h01 : H.Adj (e 0) (e 1) := e.map_rel_iff.mpr (by decide)
    have h12 : H.Adj (e 1) (e 2) := e.map_rel_iff.mpr (by decide)
    have h02 : ¬ H.Adj (e 0) (e 2) := mt e.map_rel_iff.mp (by decide)
    have hne : e 0 ≠ e 2 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    exact h02 (htrans (e 0) (e 1) (e 2) h01 h12 hne)

/-- `Free(P₃)` coincides with the model class of `TauCeti.equivalenceRelationSentence` (the class of
equivalence structures presented as graphs). -/
theorem freeClass_pathGraph_three_eq_modelsOf :
    FreeClass (pathGraph 3) = modelsOf TauCeti.equivalenceRelationSentence := by
  classical
  ext c
  rw [mem_freeClass_iff, mem_modelsOf_equivalenceRelationSentence_iff]
  constructor
  · rintro ⟨hc, hne⟩
    have htrans := isEmpty_pathGraph_three_iff.mp hne
    have hc' := isSimpleGraph_iff.mp hc
    let r : Setoid ℕ :=
      { r x y := x = y ∨ (c.toSimpleGraph hc).Adj x y
        iseqv :=
          { refl _ := .inl rfl
            symm h := h.imp Eq.symm (fun hadj => hadj.symm)
            trans {x y z} hxy hyz := by
              rcases hxy with rfl | hxy
              · exact hyz
              rcases hyz with rfl | hyz
              · exact .inr hxy
              by_cases hxz : x = z
              · exact .inl hxz
              · exact .inr (htrans x y z hxy hyz hxz) } }
    refine ⟨r, ?_⟩
    ext a
    induction a using Atom.induction_adjAtom with
    | h u v =>
      rw [SimpleGraph.eval_toRelationalConfiguration_adjAtom]
      by_cases huv : c.eval (adjAtom u v) = true
      · rw [huv]
        have hne_uv : u ≠ v := by
          rintro rfl
          exact Bool.false_ne_true ((hc'.2 u).symm.trans huv)
        have hadj : (fromRel r).Adj u v :=
          ⟨hne_uv, .inl (.inr ((toSimpleGraph_adj c hc u v).mpr huv))⟩
        simpa using (decide_eq_true hadj).symm
      · have hfalse : c.eval (adjAtom u v) = false := Bool.eq_false_iff.mpr huv
        rw [hfalse]
        have hna : ¬ (fromRel r).Adj u v := by
          rintro ⟨hne_uv, (rfl | h) | (rfl | h)⟩
          · exact hne_uv rfl
          · exact huv ((toSimpleGraph_adj c hc u v).mp h)
          · exact hne_uv rfl
          · exact huv ((hc'.1 u v).trans ((toSimpleGraph_adj c hc v u).mp h))
        simpa using (decide_eq_false hna).symm
  · rintro ⟨r, rfl⟩
    have hsg : IsSimpleGraph (fromRel r).toRelationalConfiguration :=
      isSimpleGraph_iff.mpr
        ⟨fun u v => by simp [SimpleGraph.eval_toRelationalConfiguration_adjAtom, adj_comm],
         fun v => by simp [SimpleGraph.eval_toRelationalConfiguration_adjAtom]⟩
    refine ⟨hsg, isEmpty_pathGraph_three_iff.mpr fun x y z hxy hyz hxz => ?_⟩
    simp only [toSimpleGraph_adj, SimpleGraph.eval_toRelationalConfiguration_adjAtom,
      decide_eq_true_eq, fromRel_adj] at hxy hyz ⊢
    exact ⟨hxz, .inl (r.trans' (hxy.2.elim id r.symm') (hyz.2.elim id r.symm'))⟩

end FreeClassDefs

/-! ### 2. Sum over a labeled chain (Section 2) -/

section LabeledChainSum

/-- Given a family of graphs `(G i)_{i ∈ I}` over a linearly ordered index set `I` with a
`{0, 1}`-labeling `ℓ : I → Bool`, the *labeled chain sum* has vertex set `Σ i, V i`, preserves
internal adjacencies within each `G i`, and connects `⟨i, u⟩` to `⟨j, v⟩` for `i < j` iff
`ℓ i = true` (symmetrically for `j < i`). -/
def labeledChainSum {I : Type*} [LinearOrder I] {V : I → Type*}
    (ℓ : I → Bool) (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj x y :=
    (∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2) ∨
    (x.1 < y.1 ∧ ℓ x.1 = true) ∨
    (y.1 < x.1 ∧ ℓ y.1 = true)
  symm := ⟨fun x y h => by
    rcases x with ⟨ix, vx⟩
    rcases y with ⟨iy, vy⟩
    rcases h with ⟨hxy, hadj⟩ | ⟨hlt, hℓ⟩ | ⟨hlt, hℓ⟩
    · dsimp only at hxy hadj
      subst hxy
      exact .inl ⟨rfl, hadj.symm⟩
    · exact .inr (.inr ⟨hlt, hℓ⟩)
    · exact .inr (.inl ⟨hlt, hℓ⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, hadj⟩ | ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact (G x.1).loopless.irrefl _ hadj
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ hlt⟩

/-- Any labeled chain sum of cographs is a cograph (Section 2). -/
theorem isCograph_labeledChainSum {I : Type*} [LinearOrder I] {V : I → Type*}
    (ℓ : I → Bool) (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).IsCograph) :
    (labeledChainSum ℓ G).IsCograph := by
  rw [SimpleGraph.isCograph_iff_forall_four]
  intro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hadj_lt : ∀ x y : Σ i, V i, x.1 < y.1 →
      ((labeledChainSum ℓ G).Adj x y ↔ ℓ x.1 = true) := fun x y hxy => by
    constructor
    · rintro (⟨h, _⟩ | ⟨_, hℓ⟩ | ⟨h, _⟩)
      · exact absurd h (ne_of_lt hxy)
      · exact hℓ
      · exact absurd (lt_trans hxy h) (lt_irrefl _)
    · intro hℓ; exact .inr (.inl ⟨hxy, hℓ⟩)
  have hadj_gt : ∀ x y : Σ i, V i, y.1 < x.1 →
      ((labeledChainSum ℓ G).Adj x y ↔ ℓ y.1 = true) := fun x y hyx => by
    rw [adj_comm]; exact hadj_lt y x hyx
  have hmin : ∀ x y z w : Σ i, V i,
      x.1 < y.1 → x.1 < z.1 → x.1 < w.1 →
      ((labeledChainSum ℓ G).Adj x y ↔ (labeledChainSum ℓ G).Adj x z) ∧
      ((labeledChainSum ℓ G).Adj x y ↔ (labeledChainSum ℓ G).Adj x w) := fun x y z w hxy hxz hxw =>
    ⟨(hadj_lt x y hxy).trans (hadj_lt x z hxz).symm,
     (hadj_lt x y hxy).trans (hadj_lt x w hxw).symm⟩
  set m := min (min a.1 b.1) (min c.1 d.1)
  have ha_ge : m ≤ a.1 := (min_le_left _ _).trans (min_le_left _ _)
  have hb_ge : m ≤ b.1 := (min_le_left _ _).trans (min_le_right _ _)
  have hc_ge : m ≤ c.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd_ge : m ≤ d.1 := (min_le_right _ _).trans (min_le_right _ _)
  have hlt_or_eq : ∀ i : I, m ≤ i → i = m ∨ m < i := fun i h =>
    (lt_or_eq_of_le h).symm.imp Eq.symm id
  rcases hlt_or_eq a.1 ha_ge with ha | ha <;>
    rcases hlt_or_eq b.1 hb_ge with hb | hb <;>
    rcases hlt_or_eq c.1 hc_ge with hc | hc <;>
    rcases hlt_or_eq d.1 hd_ge with hd | hd
  · -- all 4 have index m: P4 in G m
    generalize hm_eq : m = m0 at ha hb hc hd
    rcases a with ⟨ia, va⟩; rcases b with ⟨ib, vb⟩; rcases c with ⟨ic, vc⟩
    rcases d with ⟨id', vd⟩
    dsimp only at ha hb hc hd
    subst ia ib ic id'
    have hmem : ∀ {u v : V m0}, (labeledChainSum ℓ G).Adj ⟨m0, u⟩ ⟨m0, v⟩ ↔ (G m0).Adj u v := by
      intro u v
      exact ⟨fun h => by
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (lt_irrefl _ h).elim
        · exact (lt_irrefl _ h).elim,
        fun h => .inl ⟨rfl, h⟩⟩
    exact (SimpleGraph.isCograph_iff_forall_four.mp (hG m0)) va vb vc vd
      ⟨hmem.mp hab, hmem.mp hbc, hmem.mp hcd,
       mt hmem.mpr hnac, mt hmem.mpr hnad, mt hmem.mpr hnbd⟩
  · have hℓ : ℓ m = true := by rw [← hc]; exact (hadj_lt c d (hc ▸ hd)).mp hcd
    exact hnad ((hadj_lt a d (ha ▸ hd)).mpr (ha ▸ hℓ))
  · have hℓ : ℓ m = true := by rw [← hb]; exact (hadj_lt b c (hb ▸ hc)).mp hbc
    exact hnac ((hadj_lt a c (ha ▸ hc)).mpr (ha ▸ hℓ))
  · have hℓ : ℓ m = true := by rw [← hb]; exact (hadj_lt b c (hb ▸ hc)).mp hbc
    exact hnac ((hadj_lt a c (ha ▸ hc)).mpr (ha ▸ hℓ))
  · have hℓ : ℓ m = true := by rw [← ha]; exact (hadj_lt a b (ha ▸ hb)).mp hab
    exact hnbd ((hadj_gt b d (hd ▸ hb)).mpr (hd ▸ hℓ))
  · have hℓ : ℓ m = true := by rw [← ha]; exact (hadj_lt a b (ha ▸ hb)).mp hab
    exact hnad ((hadj_lt a d (ha ▸ hd)).mpr (ha ▸ hℓ))
  · have hℓ : ℓ m = true := by rw [← ha]; exact (hadj_lt a b (ha ▸ hb)).mp hab
    exact hnac ((hadj_lt a c (ha ▸ hc)).mpr (ha ▸ hℓ))
  · have h := hmin a b c d (ha ▸ hb) (ha ▸ hc) (ha ▸ hd)
    exact hnac (h.1.mp hab)
  · have hℓ : ℓ m = true := by rw [← hb]; exact (hadj_gt a b (hb ▸ ha)).mp hab
    exact hnac ((hadj_gt a c (hc ▸ ha)).mpr (hc ▸ hℓ))
  · have hℓ : ℓ m = true := by rw [← hb]; exact (hadj_gt a b (hb ▸ ha)).mp hab
    exact hnbd ((hadj_lt b d (hb ▸ hd)).mpr (hb ▸ hℓ))
  · have hℓ : ℓ m = true := by rw [← hb]; exact (hadj_gt a b (hb ▸ ha)).mp hab
    exact hnad ((hadj_gt a d (hd ▸ ha)).mpr (hd ▸ hℓ))
  · have h := hmin b a c d (hb ▸ ha) (hb ▸ hc) (hb ▸ hd)
    exact hnbd (h.2.mp hab.symm)
  · have hℓ : ℓ m = true := by rw [← hc]; exact (hadj_gt b c (hc ▸ hb)).mp hbc
    exact hnbd ((hadj_gt b d (hd ▸ hb)).mpr (hd ▸ hℓ))
  · have h := hmin c a b d (hc ▸ ha) (hc ▸ hb) (hc ▸ hd)
    exact hnac (h.1.mpr hbc.symm).symm
  · have h := hmin d a b c (hd ▸ ha) (hd ▸ hb) (hd ▸ hc)
    exact hnad (h.2.mpr hcd.symm).symm
  · have hm : m = a.1 ∨ m = b.1 ∨ m = c.1 ∨ m = d.1 := by
      rcases min_choice (min a.1 b.1) (min c.1 d.1) with h1 | h1
      · rcases min_choice a.1 b.1 with h2 | h2
        · exact .inl (h1.trans h2)
        · exact .inr (.inl (h1.trans h2))
      · rcases min_choice c.1 d.1 with h2 | h2
        · exact .inr (.inr (.inl (h1.trans h2)))
        · exact .inr (.inr (.inr (h1.trans h2)))
    rcases hm with h | h | h | h
    · exact lt_irrefl _ (h ▸ ha)
    · exact lt_irrefl _ (h ▸ hb)
    · exact lt_irrefl _ (h ▸ hc)
    · exact lt_irrefl _ (h ▸ hd)

end LabeledChainSum

/-! ### 3. Lemma 3.8 (`lemma:forbiddenGH`) -/

section ForbiddenGH

/-- Helper: transporting a graph on an infinite countable type `W ⊕ ℕ` to `ℕ`. -/
private noncomputable def sumNatEquiv {W : Type*} [Finite W] : (W ⊕ ℕ) ≃ ℕ := by
  classical
  have : Infinite (W ⊕ ℕ) := Infinite.of_injective Sum.inr Sum.inr_injective
  let _ : Encodable (W ⊕ ℕ) := Encodable.ofCountable (W ⊕ ℕ)
  exact @Denumerable.eqv (W ⊕ ℕ) (Denumerable.ofEncodableOfInfinite (W ⊕ ℕ))

/-- **Lemma 3.8** (`lemma:forbiddenGH`): A finite graph `G` is an induced subgraph of a finite
nonempty graph `H` if and only if `Free(G) ⊆ Free(H)`. -/
theorem forbiddenGH_iff {V W : Type*} [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (G ↪g H) ↔ FreeClass G ⊆ FreeClass H := by
  rw [freeClass_subset_iff_freeGraphClass_subset]
  constructor
  · rintro ⟨e⟩ K hK
    exact ⟨fun f => hK.false (f.comp e)⟩
  · intro hsub
    by_contra hnot
    have hEmpty : IsEmpty (G ↪g H) := not_nonempty_iff.mp hnot
    have hNontriv : Nontrivial V := by
      by_contra hsubV
      rw [not_nontrivial_iff_subsingleton] at hsubV
      obtain ⟨w₀⟩ := ‹Nonempty W›
      refine hEmpty.false ⟨⟨fun _ => w₀, fun _ _ _ => Subsingleton.elim _ _⟩, fun {a b} => ?_⟩
      simp [Subsingleton.elim a b]
    let eNat : (W ⊕ ℕ) ≃ ℕ := sumNatEquiv
    by_cases hiso : ∃ u₀ : V, ∀ v : V, ¬ G.Adj u₀ v
    · obtain ⟨u₀, hu₀⟩ := hiso
      let K : SimpleGraph (W ⊕ ℕ) := H.join (⊤ : SimpleGraph ℕ)
      let K' : SimpleGraph ℕ := K.map eNat.toEmbedding
      have hIso : K ≃g K' := SimpleGraph.Iso.map eNat K
      have hK'_mem : K' ∈ FreeGraphClass G := by
        refine ⟨fun f => ?_⟩
        let g : G ↪g K := hIso.symm.toEmbedding.comp f
        have hInl : ∀ u : V, ∃ w : W, g u = .inl w := by
          intro u
          cases hgu : g u with
          | inl w => exact ⟨w, rfl⟩
          | inr n =>
            exfalso
            by_cases hu : u = u₀
            · subst hu
              obtain ⟨u₁, hu₁⟩ := exists_ne u
              have hne : g u ≠ g u₁ := fun h => hu₁ (g.injective h).symm
              have hadj : K.Adj (g u) (g u₁) := by
                cases hgu1 : g u₁ with
                | inl w => rw [hgu]; simp [K]
                | inr m =>
                  rw [hgu]
                  have hnm : n ≠ m := fun h => hne (by rw [hgu, hgu1, h])
                  simp [K, hnm]
              exact hu₀ u₁ (g.map_rel_iff.mp hadj)
            · have hne : g u₀ ≠ g u := fun h => hu (g.injective h).symm
              have hadj : K.Adj (g u₀) (g u) := by
                cases hgu0 : g u₀ with
                | inl w => rw [hgu]; simp [K]
                | inr m =>
                  rw [hgu]
                  have hmn : m ≠ n := fun h => hne (by rw [hgu0, hgu, h])
                  simp [K, hmn]
              exact hu₀ u (g.map_rel_iff.mp hadj)
        choose toW htoW using hInl
        refine hEmpty.false ⟨⟨toW, fun a b hab => g.injective (by rw [htoW a, htoW b, hab])⟩,
          fun {a b} => ?_⟩
        change H.Adj (toW a) (toW b) ↔ G.Adj a b
        have := g.map_rel_iff (a := a) (b := b)
        rw [htoW a, htoW b] at this
        simpa [K, SimpleGraph.join_adj] using this
      have hK'_H : IsEmpty (H ↪g K') := hsub hK'_mem
      exact hK'_H.false (hIso.toEmbedding.comp (SimpleGraph.Embedding.joinInl (G := H) (H := ⊤)))
    · push Not at hiso
      let K : SimpleGraph (W ⊕ ℕ) := H ⊕g (⊥ : SimpleGraph ℕ)
      let K' : SimpleGraph ℕ := K.map eNat.toEmbedding
      have hIso : K ≃g K' := SimpleGraph.Iso.map eNat K
      have hK'_mem : K' ∈ FreeGraphClass G := by
        refine ⟨fun f => ?_⟩
        let g : G ↪g K := hIso.symm.toEmbedding.comp f
        have hInl : ∀ u : V, ∃ w : W, g u = .inl w := by
          intro u
          obtain ⟨v, huv⟩ := hiso u
          have hadj : K.Adj (g u) (g v) := g.map_rel_iff.mpr huv
          cases hgu : g u with
          | inl w => exact ⟨w, rfl⟩
          | inr n =>
            rw [hgu] at hadj
            cases hgv : g v with
            | inl _ => rw [hgv] at hadj; cases hadj
            | inr _ => rw [hgv] at hadj; cases hadj
        choose toW htoW using hInl
        refine hEmpty.false ⟨⟨toW, fun a b hab => g.injective (by rw [htoW a, htoW b, hab])⟩,
          fun {a b} => ?_⟩
        have := g.map_rel_iff (a := a) (b := b)
        rw [htoW a, htoW b] at this
        exact this
      have hK'_H : IsEmpty (H ↪g K') := hsub hK'_mem
      let inlEmb : H ↪g K :=
        ⟨⟨Sum.inl, Sum.inl_injective⟩, fun {a b} => Iff.rfl⟩
      exact hK'_H.false (hIso.toEmbedding.comp inlEmb)

end ForbiddenGH

/-! ### 4. Induced cycles and induced subgraphs of `P₄` -/

section CycleCharacterization

/-- Every edge in `p.edges` connects `p.getVert t` and `p.getVert (t + 1)`
for some `t < p.length`. -/
private theorem mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ t < p.length, e = s(p.getVert t, p.getVert (t + 1)) := by
  induction p with
  | nil => simp
  | cons h q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.length_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simp [SimpleGraph.Walk.getVert_zero]⟩
      · exact ⟨t + 1, Nat.succ_lt_succ ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => exact .inl (by simp [SimpleGraph.Walk.getVert_zero])
      | succ t => exact .inr ⟨t, Nat.lt_of_succ_lt_succ ht, rfl⟩

/-- Helper: every finite graph that is not acyclic contains an induced cycle `Cₘ` (`m ≥ 3`). -/
theorem exists_induced_cycleGraph_of_not_isAcyclic {V : Type*}
    {G : SimpleGraph V} (h : ¬ G.IsAcyclic) :
    ∃ m ≥ 3, Nonempty (cycleGraph m ↪g G) := by
  classical
  unfold SimpleGraph.IsAcyclic at h
  push Not at h
  let P : ℕ → Prop := fun n => ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n
  have hP : ∃ n, P n := by
    obtain ⟨u, c, hc⟩ := h
    exact ⟨c.length, u, c, hc, rfl⟩
  let m := Nat.find hP
  obtain ⟨u, c, hc, hlen⟩ := Nat.find_spec hP
  have hm3 : m ≥ 3 := by have := hc.three_le_length; omega
  have hmin : ∀ {v : V} (c' : G.Walk v v), c'.IsCycle → m ≤ c'.length := fun c' hc' =>
    Nat.find_min' hP ⟨_, c', hc', rfl⟩
  let f : Fin m → V := fun i => c.getVert i.val
  have htail_nodup : c.support.tail.Nodup := hc.support_nodup
  have hsupp_len : c.support.length = m + 1 := by
    rw [SimpleGraph.Walk.length_support, hlen]
  have hf_get : ∀ i : Fin m, f i = c.support[i.val]'(by omega) := fun i =>
    SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : i.val ≤ c.length)
  have hf_inj : Function.Injective f := by
    intro i j hij
    rw [hf_get i, hf_get j] at hij
    have h0 : c.support[0]'(by omega) = u := by simp
    have hm_eq : c.support[m]'(by omega) = u := by
      have := SimpleGraph.Walk.getLast_support c
      rw [List.getLast_eq_getElem] at this
      simpa [hsupp_len] using this
    have htail_eq : ∀ k (hk1 : 1 ≤ k) (hkm : k ≤ m),
        c.support.tail[k - 1]'(by simp [hsupp_len]; omega) = c.support[k]'(by omega) := by
      intro k hk1 hkm
      rw [List.getElem_tail]
      congr 1
      omega
    have htail_m : c.support.tail[m - 1]'(by simp [hsupp_len]; omega) = u :=
      (htail_eq m (by omega) le_rfl).trans hm_eq
    have hinj_tail := List.nodup_iff_injective_getElem.mp htail_nodup
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · exfalso
        have h1 : c.support.tail[j.val - 1]'(by simp [hsupp_len]; omega) = u := by
          rw [htail_eq j.val (by omega) (le_of_lt j.isLt), ← hij]
          exact (by congr 1 : c.support[i.val]'(by omega) = c.support[0]'(by omega)).trans h0
        have hidx := hinj_tail (a₁ := ⟨j.val - 1, by simp [hsupp_len]; omega⟩)
          (a₂ := ⟨m - 1, by simp [hsupp_len]; omega⟩) (h1.trans htail_m.symm)
        simp only [Fin.mk.injEq] at hidx
        omega
    · by_cases hj0 : j.val = 0
      · exfalso
        have h1 : c.support.tail[i.val - 1]'(by simp [hsupp_len]; omega) = u := by
          rw [htail_eq i.val (by omega) (le_of_lt i.isLt), hij]
          exact (by congr 1 : c.support[j.val]'(by omega) = c.support[0]'(by omega)).trans h0
        have hidx := hinj_tail (a₁ := ⟨i.val - 1, by simp [hsupp_len]; omega⟩)
          (a₂ := ⟨m - 1, by simp [hsupp_len]; omega⟩) (h1.trans htail_m.symm)
        simp only [Fin.mk.injEq] at hidx
        omega
      · have h1 : c.support.tail[i.val - 1]'(by simp [hsupp_len]; omega) =
            c.support.tail[j.val - 1]'(by simp [hsupp_len]; omega) := by
          rw [htail_eq i.val (by omega) (le_of_lt i.isLt),
              htail_eq j.val (by omega) (le_of_lt j.isLt)]
          exact hij
        have hidx := hinj_tail (a₁ := ⟨i.val - 1, by simp [hsupp_len]; omega⟩)
          (a₂ := ⟨j.val - 1, by simp [hsupp_len]; omega⟩) h1
        simp only [Fin.mk.injEq] at hidx
        exact Fin.ext (by omega)
  have hadj_step : ∀ k : ℕ, k < m → G.Adj (c.getVert k) (c.getVert (k + 1)) := fun k hk =>
    c.adj_getVert_succ (by omega)
  have hget_m : c.getVert m = f ⟨0, by omega⟩ := by
    have hml : c.length = m := hlen
    conv_lhs => rw [← hml]
    rw [SimpleGraph.Walk.getVert_length]
    simp [f]
  have hcyc_adj : ∀ i j : Fin m, (cycleGraph m).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    rw [SimpleGraph.cycleGraph_adj'] at hij
    have hconsec : (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) ∨
        (i.val = 0 ∧ j.val = m - 1) ∨ (j.val = 0 ∧ i.val = m - 1) := by
      rcases hij with h1 | h1
      · simp only [Fin.val_sub] at h1
        by_cases hlt : j.val ≤ i.val
        · have : (m - j.val + i.val) % m = i.val - j.val := by
            have : m - j.val + i.val = m + (i.val - j.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          exact .inr (.inl (by omega))
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          exact .inr (.inr (.inl ⟨by omega, by omega⟩))
      · simp only [Fin.val_sub] at h1
        by_cases hlt : i.val ≤ j.val
        · have : (m - i.val + j.val) % m = j.val - i.val := by
            have : m - i.val + j.val = m + (j.val - i.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          exact .inl (by omega)
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          exact .inr (.inr (.inr ⟨by omega, by omega⟩))
    rcases hconsec with h | h | ⟨hi, hj⟩ | ⟨hj, hi⟩
    · have := hadj_step i.val i.isLt; simpa [f, h] using this
    · have := hadj_step j.val j.isLt; exact (by simpa [f, h] using this : G.Adj (f j) (f i)).symm
    · have := hadj_step (m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), hget_m] at this
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      have hjm : c.getVert (m - 1) = f j := by simp [f, hj]
      rw [hi0, ← hjm]; exact this.symm
    · have := hadj_step (m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), hget_m] at this
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      have him : c.getVert (m - 1) = f i := by simp [f, hi]
      rw [hj0, ← him]; exact this
  have hno_chord : ∀ i j : Fin m, G.Adj (f i) (f j) → (cycleGraph m).Adj i j := by
    intro i j hadj
    by_contra hnc
    have hne : i ≠ j := fun h => G.loopless.irrefl _ (h ▸ hadj)
    suffices hlt : ∀ a b : Fin m, a.val < b.val → G.Adj (f a) (f b) →
        ¬ (cycleGraph m).Adj a b → False by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
      · exact hlt i j h1 hadj hnc
      · exact hlt j i h1 hadj.symm (fun h' => hnc h'.symm)
    intro a b hab hadj_ab hnc_ab
    have hgap : a.val + 1 < b.val := by
      by_contra hg
      have heq : a.val + 1 = b.val := by omega
      apply hnc_ab
      rw [SimpleGraph.cycleGraph_adj']
      right
      simp only [Fin.val_sub]
      have : m - a.val + b.val = m + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnot_wrap : ¬ (a.val = 0 ∧ b.val = m - 1) := by
      rintro ⟨ha0, hbm⟩
      apply hnc_ab
      rw [SimpleGraph.cycleGraph_adj']
      left
      simp only [Fin.val_sub, ha0, hbm]
      rw [Nat.add_zero, Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt (by omega)]
    have hd_lt : b.val - a.val + 1 < m := by omega
    have hwalk : ∀ k (hk : a.val + k ≤ b.val),
        ∃ p : G.Walk (f a) (f ⟨a.val + k, by omega⟩),
          p.length = k ∧
          p.support = (List.range (k + 1)).map fun t => c.getVert (a.val + t) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨.nil, rfl, by simp [f]⟩
      | succ k ih =>
        intro hk
        obtain ⟨p, hplen, hpsupp⟩ := ih (by omega)
        have hstep : G.Adj (f ⟨a.val + k, by omega⟩) (f ⟨a.val + k + 1, by omega⟩) :=
          hadj_step (a.val + k) (by omega)
        refine ⟨p.concat hstep, by simp [hplen], ?_⟩
        rw [SimpleGraph.Walk.support_concat, hpsupp]
        conv_rhs => rw [List.range_succ, List.map_append]
        simp [f]
    obtain ⟨p, hplen, hpsupp⟩ := hwalk (b.val - a.val) (by omega)
    have htarget_fin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin m) = b :=
      Fin.ext (Nat.add_sub_of_le (le_of_lt hab))
    let p' : G.Walk (f a) (f b) := p.copy rfl (congrArg f htarget_fin)
    have hp'_len : p'.length = b.val - a.val := by
      simpa [p'] using hplen
    have hp'_supp : p'.support = (List.range (b.val - a.val + 1)).map
        fun t => c.getVert (a.val + t) := by
      simpa [p'] using hpsupp
    let cyc : G.Walk (f b) (f b) := SimpleGraph.Walk.cons hadj_ab.symm p'
    have hcyc_len : cyc.length = b.val - a.val + 1 := by simp [cyc, hp'_len]
    have hcyc_nodup : cyc.support.tail.Nodup := by
      simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons, hp'_supp]
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro t₁ ht₁ t₂ ht₂ hEq
      simp only [List.mem_range] at ht₁ ht₂
      have := hf_inj (a₁ := ⟨a.val + t₁, by omega⟩) (a₂ := ⟨a.val + t₂, by omega⟩) hEq
      simp only [Fin.mk.injEq] at this
      omega
    have hcyc_ne_nil : cyc ≠ .nil := by simp [cyc]
    have hcyc_isCycle : cyc.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, hcyc_ne_nil, hcyc_nodup⟩
      have hp'_nodup : p'.support.Nodup := by
        simpa [cyc, SimpleGraph.Walk.support_cons] using hcyc_nodup
      have hp'_isPath : p'.IsPath := SimpleGraph.Walk.IsPath.mk' hp'_nodup
      have hedg_not_mem : s(f b, f a) ∉ p'.edges := by
        intro hmem
        obtain ⟨t, ht, hst⟩ := (mem_edges_iff_exists_getVert p' _).mp hmem
        have hv : ∀ k (hk : k ≤ b.val - a.val), p'.getVert k = f ⟨a.val + k, by omega⟩ := by
          intro k hk
          rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega : k ≤ p'.length)]
          simp only [hp'_supp, List.getElem_map, List.getElem_range]
          rfl
        rw [hv t (by omega), hv (t + 1) (by omega)] at hst
        rcases Sym2.eq_iff.mp hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hb1 : b.val = a.val + t := congrArg Fin.val (hf_inj h1)
          have ha2 : a.val = a.val + (t + 1) := congrArg Fin.val (hf_inj h2)
          omega
        · have hb1 : b.val = a.val + (t + 1) := congrArg Fin.val (hf_inj h1)
          have ha2 : a.val = a.val + t := congrArg Fin.val (hf_inj h2)
          omega
      refine SimpleGraph.Walk.IsTrail.mk ?_
      simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hedg_not_mem, hp'_isPath.isTrail.edges_nodup⟩
    have hle := hmin cyc hcyc_isCycle
    omega
  exact ⟨m, hm3, ⟨⟨⟨f, hf_inj⟩, fun {i j} => ⟨hno_chord i j, hcyc_adj i j⟩⟩⟩⟩

/-- Every finite nonempty acyclic simple graph has at most `|V| - 1` edges. -/
private theorem card_edgeFinset_le_of_isAcyclic.{u} {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card + 1 ≤ Fintype.card V ∨ Fintype.card V = 0 := by
  classical
  suffices h : ∀ n (W : Type u) [Fintype W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n → H.IsAcyclic →
      H.edgeFinset.card + 1 ≤ n ∨ n = 0 from h (Fintype.card V) V G rfl hG
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; exact .inr rfl
  | succ n ih =>
    intro W _ H _ hcard hH
    left
    have hleaf : ∃ v : W, H.degree v ≤ 1 := by
      by_contra hall
      push Not at hall
      have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter
        fun k => ∃ (u v : W) (p : H.Walk u v), p.IsPath ∧ p.length = k
      have h0 : 0 ∈ S := by
        obtain ⟨u₀⟩ := hneW
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, u₀, u₀, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
      have hS_ne : S.Nonempty := ⟨0, h0⟩
      let k := S.max' hS_ne
      have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk_mem
      obtain ⟨_, u, v, p, hp, hplen⟩ := hk_mem
      have hdeg := hall v
      have hex_nbr : ∃ w : W, H.Adj v w ∧
          (∀ (x : W) (hadj : H.Adj x v) (q : H.Walk u x), p = q.concat hadj → w ≠ x) := by
        cases p with
        | nil =>
          have hpos : 0 < (H.neighborFinset u).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          refine ⟨w, (SimpleGraph.mem_neighborFinset H u w).mp hw, fun _ _ q h => ?_⟩
          have := congrArg SimpleGraph.Walk.length h
          simp at this
        | cons hadj_u q =>
          let x := (SimpleGraph.Walk.cons hadj_u q).getVert
            ((SimpleGraph.Walk.cons hadj_u q).length - 1)
          have hcard2 : 1 < (H.neighborFinset v).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
          obtain ⟨w, hw, hwx⟩ := Finset.exists_mem_ne hcard2 x
          refine ⟨w, (SimpleGraph.mem_neighborFinset H v w).mp hw, fun x' hadj' q' hEq => ?_⟩
          have hx' : x = x' := by
            simp only [x, hEq, SimpleGraph.Walk.length_concat, Nat.add_sub_cancel]
            rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
            simp
          exact hx' ▸ hwx
      obtain ⟨w, hvw, hw_not_prev⟩ := hex_nbr
      by_cases hw_mem : w ∈ p.support
      · set q := p.dropUntil w hw_mem with hq_def
        have hq_path : q.IsPath := hp.dropUntil hw_mem
        have hq_len_ge : 2 ≤ q.length := by
          by_contra hlt
          cases hq_eq : q with
          | nil => exact H.loopless.irrefl v hvw
          | cons hadj_w q2 =>
            cases q2 with
            | nil =>
              have hconcat : p = (p.takeUntil w hw_mem).concat hadj_w := by
                rw [SimpleGraph.Walk.concat_eq_append, ← hq_eq, hq_def]
                exact (SimpleGraph.Walk.take_spec p hw_mem).symm
              exact hw_not_prev w hadj_w (p.takeUntil w hw_mem) hconcat rfl
            | cons _ _ =>
              rw [hq_eq] at hlt
              simp only [SimpleGraph.Walk.length_cons] at hlt
              omega
        let cyc' : H.Walk v v := SimpleGraph.Walk.cons hvw q
        have hnodup' : cyc'.support.tail.Nodup := by
          simp only [cyc', SimpleGraph.Walk.support_cons, List.tail_cons]
          exact hq_path.support_nodup
        have hedg' : s(v, w) ∉ q.edges := by
          intro hm
          obtain ⟨t, ht, hst⟩ := (mem_edges_iff_exists_getVert q _).mp hm
          have hv_end : q.getVert q.length = v := SimpleGraph.Walk.getVert_length q
          have hw_start : q.getVert 0 = w := SimpleGraph.Walk.getVert_zero q
          have hinj : ∀ a b, a ≤ q.length → b ≤ q.length → q.getVert a = q.getVert b → a = b := by
            intro a b ha hb hEq
            rw [SimpleGraph.Walk.getVert_eq_support_getElem _ ha,
                SimpleGraph.Walk.getVert_eq_support_getElem _ hb] at hEq
            have := (List.nodup_iff_injective_getElem.mp hq_path.support_nodup)
              (a₁ := ⟨a, by rw [SimpleGraph.Walk.length_support]; omega⟩)
              (a₂ := ⟨b, by rw [SimpleGraph.Walk.length_support]; omega⟩) hEq
            simpa using this
          rcases Sym2.eq_iff.mp hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ht1 := hinj t q.length (by omega) le_rfl (h1.symm.trans hv_end.symm)
            omega
          · have ht0 := hinj t 0 (by omega) (Nat.zero_le _) (h2.symm.trans hw_start.symm)
            have ht1 := hinj (t + 1) q.length (by omega) le_rfl (h1.symm.trans hv_end.symm)
            omega
        have htrail' : cyc'.IsTrail := by
          refine SimpleGraph.Walk.IsTrail.mk ?_
          simp only [cyc', SimpleGraph.Walk.edges_cons, List.nodup_cons]
          exact ⟨hedg', hq_path.isTrail.edges_nodup⟩
        exact hH cyc' ((SimpleGraph.Walk.isCycle_def cyc').mpr ⟨htrail', by simp [cyc'], hnodup'⟩)
      · let p' : H.Walk u w := p.concat hvw
        have hp'_path : p'.IsPath := hp.concat hw_mem hvw
        have hp'_len : p'.length = k + 1 := by simp [p', hplen]
        have hlt_card : k + 1 < Fintype.card W + 1 := by
          have := hp'_path.length_lt
          omega
        have hk1_mem : k + 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt_card, u, w, p', hp'_path, hp'_len⟩
        have hle := Finset.le_max' S (k + 1) hk1_mem
        omega
    obtain ⟨v, hv⟩ := hleaf
    let W' := {w : W // w ≠ v}
    let H' : SimpleGraph W' := H.induce {w : W | w ≠ v}
    have hcard' : Fintype.card W' = n := by
      have h1 : Fintype.card {w : W // ¬ w = v} = Fintype.card W - Fintype.card {w : W // w = v} :=
        Fintype.card_subtype_compl (fun w : W => w = v)
      simp only [Fintype.card_unique] at h1
      change Fintype.card {w : W // ¬ w = v} = n
      omega
    have hH' : H'.IsAcyclic := by
      intro x c hc
      exact hH (c.map (SimpleGraph.Embedding.induce (G := H) _).toHom)
        (hc.map (SimpleGraph.Embedding.induce (G := H) _).injective)
    have hpart : H.edgeFinset.card =
        (H.edgeFinset.filter (fun e => v ∈ e)).card +
        (H.edgeFinset.filter (fun e => v ∉ e)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
          Finset.filter_union_filter_not_eq]
    have hinc : (H.edgeFinset.filter (fun e => v ∈ e)).card ≤ H.degree v := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_le_card fun e he => ?_
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      exact SimpleGraph.mem_incidenceFinset.mpr ⟨he.1, he.2⟩
    have hnoninc : (H.edgeFinset.filter (fun e => v ∉ e)).card ≤ H'.edgeFinset.card := by
      have hsub : H.edgeFinset.filter (fun e => v ∉ e) ⊆
          H'.edgeFinset.image (Sym2.map Subtype.val) := by
        intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases e with ⟨a, b⟩
        have ha : a ≠ v := fun h => he.2 (by simp [h])
        have hb : b ≠ v := fun h => he.2 (by simp [h])
        rw [Finset.mem_image]
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hIH := ih W' H' hcard' hH'
    rcases hIH with hle | hn0
    · omega
    · have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have h0 : H.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases e with ⟨a, b⟩
        rw [SimpleGraph.mem_edgeFinset] at he
        exact H.loopless.irrefl a (Subsingleton.elim b a ▸ he)
      rw [h0]; simp

/-- A finite graph `G` embeds as an induced subgraph into `P₄` iff both `G` and `Gᶜ` are acyclic. -/
theorem isAcyclic_and_compl_isAcyclic_iff_induced_pathGraph_four {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.IsAcyclic ∧ Gᶜ.IsAcyclic ↔ Nonempty (G ↪g pathGraph 4) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨hG, hGc⟩
    have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
      have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases e with ⟨a, b⟩
        rw [SimpleGraph.mem_edgeFinset] at he1 he2
        exact he2.2 he1
      have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
        ext e
        rcases e with ⟨a, b⟩
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.compl_adj, SimpleGraph.top_adj]
        by_cases hab : a = b
        · subst hab; simp
        · by_cases h : G.Adj a b <;> simp [hab, h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    have hleG := card_edgeFinset_le_of_isAcyclic hG
    have hleGc := card_edgeFinset_le_of_isAcyclic hGc
    have hcard_le : Fintype.card V ≤ 4 := by
      rcases hleG with h1 | h0
      · rcases hleGc with h2 | h0'
        · by_contra hgt
          have hn5 : 5 ≤ Fintype.card V := by omega
          have hch_all : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := by
            intro k
            induction k with
            | zero => rfl
            | succ m ih =>
              rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
              cases m with
              | zero => rfl
              | succ r =>
                simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]
                omega
          have hch := hch_all (Fintype.card V)
          have hmul : Fintype.card V * (Fintype.card V - 1) ≤ 4 * (Fintype.card V - 1) := by
            have : 2 * (Fintype.card V).choose 2 ≤ 4 * (Fintype.card V - 1) := by omega
            omega
          have : Fintype.card V ≤ 4 := Nat.le_of_mul_le_mul_right hmul (by omega)
          omega
        · omega
      · omega
    have hnoK3 : ∀ (H : SimpleGraph V), H.IsAcyclic →
        ∀ a b c : V, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) := by
      intro H hH a b c ⟨hab, hbc, hca⟩
      let cyc : H.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
      have hne_ab : a ≠ b := hab.ne
      have hne_bc : b ≠ c := hbc.ne
      have hne_ca : c ≠ a := hca.ne
      have hnodup : cyc.support.tail.Nodup := by
        simp [cyc, hne_bc, hne_ab.symm, hne_ca]
      have htrail : cyc.IsTrail := by
        refine SimpleGraph.Walk.IsTrail.mk ?_
        simp [cyc, hne_ab, hne_ab.symm, hne_bc, hne_ca, hne_ca.symm]
      exact hH cyc ((SimpleGraph.Walk.isCycle_def cyc).mpr ⟨htrail, by simp [cyc], hnodup⟩)
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    suffices hfin : ∀ n ≤ 4, ∀ (H : SimpleGraph (Fin n)),
        (∀ a b c : Fin n, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) →
        (∀ a b c : Fin n, ¬ (Hᶜ.Adj a b ∧ Hᶜ.Adj b c ∧ Hᶜ.Adj c a)) →
        (H.edgeFinset.card + 1 ≤ n ∨ n = 0) →
        (Hᶜ.edgeFinset.card + 1 ≤ n ∨ n = 0) →
        Nonempty (H ↪g pathGraph 4) by
      let H : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
      have hIso : G ≃g H := SimpleGraph.Iso.map eV G
      have hK3H : ∀ a b c : Fin (Fintype.card V), ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) :=
        fun a b c ⟨h1, h2, h3⟩ => hnoK3 G hG (hIso.symm a) (hIso.symm b) (hIso.symm c)
          ⟨hIso.symm.map_adj_iff.mpr h1, hIso.symm.map_adj_iff.mpr h2,
           hIso.symm.map_adj_iff.mpr h3⟩
      have hK3Hc : ∀ a b c : Fin (Fintype.card V), ¬ (Hᶜ.Adj a b ∧ Hᶜ.Adj b c ∧ Hᶜ.Adj c a) :=
        fun a b c ⟨h1, h2, h3⟩ => hnoK3 Gᶜ hGc (hIso.symm a) (hIso.symm b) (hIso.symm c)
          ⟨hIso.symm.compl.map_adj_iff.mpr h1, hIso.symm.compl.map_adj_iff.mpr h2,
           hIso.symm.compl.map_adj_iff.mpr h3⟩
      have hcardEq : ∀ (A : SimpleGraph V) (B : SimpleGraph (Fin (Fintype.card V)))
          {fA : Fintype A.edgeSet} {fB : Fintype B.edgeSet}
          (iso : A ≃g B), (@SimpleGraph.edgeFinset _ B fB).card =
            (@SimpleGraph.edgeFinset _ A fA).card := fun A B _ _ iso =>
        Finset.card_bij (fun e _ => e.map iso.symm)
          (fun e he => by
            rcases e with ⟨a, b⟩
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
            exact iso.symm.map_adj_iff.mpr he)
          (fun e₁ _ e₂ _ h => by
            have := congrArg (Sym2.map iso) h
            simpa [Sym2.map_map] using this)
          (fun e he => by
            rcases e with ⟨a, b⟩
            refine ⟨s(iso a, iso b), ?_, by simp⟩
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
            exact iso.map_adj_iff.mpr he)
      obtain ⟨f⟩ := hfin (Fintype.card V) hcard_le H hK3H hK3Hc
        (by convert hleG using 3; exact hcardEq G H hIso)
        (by convert hleGc using 3; exact hcardEq Gᶜ Hᶜ hIso.compl)
      exact ⟨f.comp hIso.toEmbedding⟩
    intro n hn H hK3 hK3c hEdge hEdgec
    interval_cases n
    · exact ⟨⟨⟨Fin.elim0, fun a => a.elim0⟩, fun {a} => a.elim0⟩⟩
    · exact ⟨⟨⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩, fun {a b} => by
        simp [Subsingleton.elim a b]⟩⟩
    · by_cases h01 : H.Adj 0 1
      · refine ⟨⟨⟨![0, 1], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;> simp [pathGraph_adj, h01, h01.symm]
      · have h10 : ¬ H.Adj 1 0 := fun h => h01 h.symm
        refine ⟨⟨⟨![0, 2], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;> simp [pathGraph_adj, h01, h10]
    · by_cases h01 : H.Adj 0 1 <;> by_cases h12 : H.Adj 1 2 <;> by_cases h02 : H.Adj 0 2
      · exact (hK3 0 1 2 ⟨h01, h12, h02.symm⟩).elim
      · have h20 : ¬ H.Adj 2 0 := fun h => h02 h.symm
        refine ⟨⟨⟨![0, 1, 2], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;>
          simp [pathGraph_adj, h01, h01.symm, h12, h12.symm, h02, h20]
      · have h21 : ¬ H.Adj 2 1 := fun h => h12 h.symm
        refine ⟨⟨⟨![1, 0, 2], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;>
          simp [pathGraph_adj, h01, h01.symm, h12, h21, h02, h02.symm]
      · have h21 : ¬ H.Adj 2 1 := fun h => h12 h.symm
        have h20 : ¬ H.Adj 2 0 := fun h => h02 h.symm
        refine ⟨⟨⟨![0, 1, 3], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;>
          simp [pathGraph_adj, h01, h01.symm, h12, h21, h02, h20]
      · have h10 : ¬ H.Adj 1 0 := fun h => h01 h.symm
        refine ⟨⟨⟨![0, 2, 1], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;>
          simp [pathGraph_adj, h01, h10, h12, h12.symm, h02, h02.symm]
      · have h10 : ¬ H.Adj 1 0 := fun h => h01 h.symm
        have h20 : ¬ H.Adj 2 0 := fun h => h02 h.symm
        refine ⟨⟨⟨![3, 0, 1], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;>
          simp [pathGraph_adj, h01, h10, h12, h12.symm, h02, h20]
      · have h10 : ¬ H.Adj 1 0 := fun h => h01 h.symm
        have h21 : ¬ H.Adj 2 1 := fun h => h12 h.symm
        refine ⟨⟨⟨![0, 3, 1], by decide⟩, fun {a b} => ?_⟩⟩
        fin_cases a <;> fin_cases b <;>
          simp [pathGraph_adj, h01, h10, h12, h21, h02, h02.symm]
      · exact (hK3c 0 1 2 ⟨⟨by decide, h01⟩, ⟨by decide, h12⟩,
          ⟨by decide, fun h => h02 h.symm⟩⟩).elim
    · have hsum4 : H.edgeFinset.card + Hᶜ.edgeFinset.card = 6 := by
        have hdisj : Disjoint H.edgeFinset Hᶜ.edgeFinset := by
          rw [Finset.disjoint_left]
          intro e he1 he2; rcases e with ⟨a, b⟩
          rw [SimpleGraph.mem_edgeFinset] at he1 he2; exact he2.2 he1
        have hunion : H.edgeFinset ∪ Hᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
          ext e; rcases e with ⟨a, b⟩
          simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.compl_adj, SimpleGraph.top_adj]
          by_cases hab : a = b
          · subst hab; simp
          · by_cases h : H.Adj a b <;> simp [hab, h]
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
            SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
        decide
      have hcard3 : H.edgeFinset.card = 3 := by
        rcases hEdge with h1 | h1 <;> rcases hEdgec with h2 | h2 <;> omega
      have hdeg_pos : ∀ v : Fin 4, 1 ≤ H.degree v := by
        intro v
        by_contra h0
        have hdv : H.degree v = 0 := by omega
        have hnotadj : ∀ x : Fin 4, ¬ H.Adj v x := fun x hx => by
          have : 0 < H.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset H v x).mpr hx⟩
          omega
        have hall : ∀ a b : Fin 4, a ≠ v → b ≠ v → a ≠ b → H.Adj a b := by
          intro a b ha hb hab
          by_contra hnab
          let P : Finset (Sym2 (Fin 4)) :=
            (Finset.univ.filter fun e : Sym2 (Fin 4) => ¬ e.IsDiag ∧ v ∉ e)
          have hPcard : P.card = 3 := by fin_cases v <;> decide
          have hsub : H.edgeFinset ⊆ P.erase s(a, b) := by
            intro e he
            rcases e with ⟨x, y⟩
            rw [SimpleGraph.mem_edgeFinset] at he
            refine Finset.mem_erase.mpr ⟨fun hEq => ?_, ?_⟩
            · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnab he
              · exact hnab he.symm
            · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
              refine ⟨he.ne, ?_⟩
              simp only [Sym2.mem_iff, not_or]
              exact ⟨fun h => hnotadj y (h ▸ he), fun h => hnotadj x (h ▸ he.symm)⟩
          have hmemP : s(a, b) ∈ P := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
              Sym2.mem_iff, not_or]
            exact ⟨hab, ha.symm, hb.symm⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmemP, hPcard, hcard3] at hle
          omega
        fin_cases v
        · exact hK3 1 2 3 ⟨hall 1 2 (by decide) (by decide) (by decide),
            hall 2 3 (by decide) (by decide) (by decide),
            hall 3 1 (by decide) (by decide) (by decide)⟩
        · exact hK3 0 2 3 ⟨hall 0 2 (by decide) (by decide) (by decide),
            hall 2 3 (by decide) (by decide) (by decide),
            hall 3 0 (by decide) (by decide) (by decide)⟩
        · exact hK3 0 1 3 ⟨hall 0 1 (by decide) (by decide) (by decide),
            hall 1 3 (by decide) (by decide) (by decide),
            hall 3 0 (by decide) (by decide) (by decide)⟩
        · exact hK3 0 1 2 ⟨hall 0 1 (by decide) (by decide) (by decide),
            hall 1 2 (by decide) (by decide) (by decide),
            hall 2 0 (by decide) (by decide) (by decide)⟩
      have hdeg_le2 : ∀ v : Fin 4, H.degree v ≤ 2 := by
        intro v
        by_contra h3
        have hdv : H.degree v = 3 := by
          have := H.degree_lt_card_verts v
          simp only [Fintype.card_fin] at this; omega
        have hall : ∀ x : Fin 4, x ≠ v → H.Adj v x := by
          intro x hxv
          have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := by
            intro y hy
            exact Finset.mem_erase.mpr
              ⟨((SimpleGraph.mem_neighborFinset H v y).mp hy).ne.symm, Finset.mem_univ _⟩
          have hEq := Finset.eq_of_subset_of_card_le hsub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hdv, Finset.card_erase_of_mem
              (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin])
          have hx : x ∈ H.neighborFinset v := hEq ▸ Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
          exact (SimpleGraph.mem_neighborFinset H v x).mp hx
        have hno : ∀ a b : Fin 4, a ≠ v → b ≠ v → a ≠ b → Hᶜ.Adj a b := fun a b ha hb hab =>
          ⟨hab, fun hadj => hK3 v a b ⟨hall a ha, hadj, (hall b hb).symm⟩⟩
        fin_cases v
        · exact hK3c 1 2 3 ⟨hno 1 2 (by decide) (by decide) (by decide),
            hno 2 3 (by decide) (by decide) (by decide),
            hno 3 1 (by decide) (by decide) (by decide)⟩
        · exact hK3c 0 2 3 ⟨hno 0 2 (by decide) (by decide) (by decide),
            hno 2 3 (by decide) (by decide) (by decide),
            hno 3 0 (by decide) (by decide) (by decide)⟩
        · exact hK3c 0 1 3 ⟨hno 0 1 (by decide) (by decide) (by decide),
            hno 1 3 (by decide) (by decide) (by decide),
            hno 3 0 (by decide) (by decide) (by decide)⟩
        · exact hK3c 0 1 2 ⟨hno 0 1 (by decide) (by decide) (by decide),
            hno 1 2 (by decide) (by decide) (by decide),
            hno 2 0 (by decide) (by decide) (by decide)⟩
      have hsum_deg : ∑ v : Fin 4, H.degree v = 6 := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcard3]
      have hex2 : ∃ b : Fin 4, H.degree b = 2 := by
        by_contra hno2
        push Not at hno2
        have hle1 : ∀ v : Fin 4, H.degree v ≤ 1 := fun v => by
          have := hdeg_le2 v; have := hno2 v; omega
        have hle4 : ∑ v : Fin 4, H.degree v ≤ 4 :=
          (Finset.sum_le_sum fun v _ => hle1 v).trans (by decide)
        omega
      obtain ⟨b, hb⟩ := hex2
      have hb_card : (H.neighborFinset b).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hb]
      obtain ⟨u₁, u₂, hu12, hbnbrs⟩ := Finset.card_eq_two.mp hb_card
      have hbu1 : H.Adj b u₁ :=
        (SimpleGraph.mem_neighborFinset H b u₁).mp (hbnbrs ▸ Finset.mem_insert_self _ _)
      have hbu2 : H.Adj b u₂ :=
        (SimpleGraph.mem_neighborFinset H b u₂).mp
          (hbnbrs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hnu12 : ¬ H.Adj u₁ u₂ := fun h => hK3 b u₁ u₂ ⟨hbu1, h, hbu2.symm⟩
      have hex_d : ∃ d : Fin 4, d ≠ b ∧ d ≠ u₁ ∧ d ≠ u₂ := by
        have hlt : ({b, u₁, u₂} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          calc ({b, u₁, u₂} : Finset (Fin 4)).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans (by
                  have := Finset.card_insert_le u₁ ({u₂} : Finset (Fin 4)); simp at this; omega)
            _ < 4 := by decide
        obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        exact ⟨d, hd⟩
      obtain ⟨d, hdb, hdu1, hdu2⟩ := hex_d
      have hnbd : ¬ H.Adj b d := fun h => by
        have : d ∈ ({u₁, u₂} : Finset (Fin 4)) :=
          hbnbrs ▸ (SimpleGraph.mem_neighborFinset H b d).mpr h
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hdu1 rfl
        · exact hdu2 rfl
      obtain ⟨w, hdw⟩ := Finset.card_pos.mp (by
        rw [SimpleGraph.card_neighborFinset_eq_degree H d]; exact hdeg_pos d)
      have hdw_adj : H.Adj d w := (SimpleGraph.mem_neighborFinset H d w).mp hdw
      have hw_cases : w = u₁ ∨ w = u₂ := by
        have hfour : ∀ x : Fin 4, x = b ∨ x = u₁ ∨ x = u₂ ∨ x = d := by
          intro x
          by_contra hx
          push Not at hx
          have hsub : ({b, u₁, u₂, d} : Finset (Fin 4)) ⊆ Finset.univ.erase x := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            rcases hy with rfl | rfl | rfl | rfl
            · exact Ne.symm hx.1
            · exact Ne.symm hx.2.1
            · exact Ne.symm hx.2.2.1
            · exact Ne.symm hx.2.2.2
          have hcard4 : ({b, u₁, u₂, d} : Finset (Fin 4)).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hdu2.symm]
            · simp [hu12, hdu1.symm]
            · simp [hbu1.ne, hbu2.ne, hdb.symm]
          have hle := Finset.card_le_card hsub
          rw [hcard4, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
              Fintype.card_fin] at hle
          omega
        rcases hfour w with rfl | rfl | rfl | hwd
        · exact absurd hdw_adj.symm hnbd
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd (hwd ▸ hdw_adj) (H.loopless.irrefl d)
      have hmk : ∀ v₀ v₁ v₂ v₃ : Fin 4,
          H.Adj v₀ v₁ → H.Adj v₁ v₂ → H.Adj v₂ v₃ →
          ¬ H.Adj v₀ v₂ → ¬ H.Adj v₀ v₃ → ¬ H.Adj v₁ v₃ →
          v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₃ → Nonempty (H ↪g pathGraph 4) := by
        intro v₀ v₁ v₂ v₃ h01 h12 h23 hn02 hn03 hn13 hne02 hne03 hne13
        have hn20 : ¬ H.Adj v₂ v₀ := fun h => hn02 h.symm
        have hn30 : ¬ H.Adj v₃ v₀ := fun h => hn03 h.symm
        have hn31 : ¬ H.Adj v₃ v₁ := fun h => hn13 h.symm
        let g : Fin 4 → Fin 4 := ![v₀, v₁, v₂, v₃]
        have hg_inj : Function.Injective g := by
          intro i j hij
          have hne01 := h01.ne; have hne12 := h12.ne; have hne23 := h23.ne
          fin_cases i <;> fin_cases j <;>
            dsimp only [g, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] at hij
          all_goals first
            | rfl
            | exact absurd hij hne01 | exact absurd hij.symm hne01
            | exact absurd hij hne12 | exact absurd hij.symm hne12
            | exact absurd hij hne23 | exact absurd hij.symm hne23
            | exact absurd hij hne02 | exact absurd hij.symm hne02
            | exact absurd hij hne03 | exact absurd hij.symm hne03
            | exact absurd hij hne13 | exact absurd hij.symm hne13
        let eG : Fin 4 ≃ Fin 4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        have hrel : ∀ i j : Fin 4, H.Adj (eG i) (eG j) ↔ (pathGraph 4).Adj i j := fun i j => by
          change H.Adj (g i) (g j) ↔ (pathGraph 4).Adj i j
          fin_cases i <;> fin_cases j <;>
            simp [g, pathGraph_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
              hn02, hn20, hn03, hn30, hn13, hn31]
        refine ⟨⟨eG.symm.toEmbedding, fun {x y} => ?_⟩⟩
        have := (hrel (eG.symm x) (eG.symm y)).symm
        simpa using this
      have hnot_both : ¬ (H.Adj d u₁ ∧ H.Adj d u₂) := by
        rintro ⟨h1, h2⟩
        have hsub : ({s(b, u₁), s(b, u₂), s(d, u₁), s(d, u₂)} : Finset (Sym2 (Fin 4))) ⊆
            H.edgeFinset := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rw [SimpleGraph.mem_edgeFinset]
          rcases he with rfl | rfl | rfl | rfl <;> assumption
        have h4 : ({s(b, u₁), s(b, u₂), s(d, u₁), s(d, u₂)} : Finset (Sym2 (Fin 4))).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton, Sym2.eq_iff, not_or]
            exact ⟨fun h => hu12 h.2, fun h => hdu2 h.1⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
            refine ⟨⟨fun h => hdb h.1.symm, fun h => hdu2 h.2.symm⟩,
              ⟨fun h => hdb h.1.symm, fun h => hbu2.ne h.1⟩⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
            refine ⟨⟨fun h => hu12 h.2, fun h => hbu1.ne h.2.symm⟩,
              ⟨fun h => hdb h.1.symm, fun h => hbu1.ne h.1⟩,
              ⟨fun h => hdb h.1.symm, fun h => hdu1 h.2.symm⟩⟩
        have hle := Finset.card_le_card hsub
        rw [h4, hcard3] at hle; omega
      rcases hw_cases with hwu1 | hwu2
      · rw [hwu1] at hdw_adj
        have hndu2 : ¬ H.Adj d u₂ := fun h => hnot_both ⟨hdw_adj, h⟩
        exact hmk u₂ b u₁ d hbu2.symm hbu1 hdw_adj.symm
          (fun h => hnu12 h.symm) (fun h => hndu2 h.symm) hnbd
          hu12.symm hdu2.symm hdb.symm
      · rw [hwu2] at hdw_adj
        have hndu1 : ¬ H.Adj d u₁ := fun h => hnot_both ⟨h, hdw_adj⟩
        exact hmk u₁ b u₂ d hbu1.symm hbu2 hdw_adj.symm
          hnu12 (fun h => hndu1 h.symm) hnbd
          hu12 hdu1.symm hdb.symm
  · rintro ⟨e⟩
    have hP4 : (pathGraph 4).IsAcyclic := by
      intro u c hc
      have hdeg2 : ∀ v ∈ c.support, 2 ≤ (pathGraph 4).degree v := by
        intro v hv
        have hrot := hc.rotate hv
        cases hrc : c.rotate v hv with
        | nil => exact absurd hrot.ne_nil (by simp [hrc])
        | cons hadj1 q =>
          rename_i w1
          have hq_len : 2 ≤ q.length := by
            have := hrot.three_le_length
            rw [hrc, SimpleGraph.Walk.length_cons] at this; omega
          have hq_ne : ¬ q.Nil := by intro h; cases h; simp at hq_len
          let w2 := q.penultimate
          have hadj2 : (pathGraph 4).Adj v w2 := (q.adj_penultimate hq_ne).symm
          have hne12 : w1 ≠ w2 := by
            intro hEq
            have hnodup := hrot.support_nodup
            rw [hrc, SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
            have h1 : q.support[0]'(by simp) = w1 := by simp
            have h2 : q.support[q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                w2 := by
              rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)]
            have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨0, by simp⟩)
              (a₂ := ⟨q.length - 1, by rw [SimpleGraph.Walk.length_support]; omega⟩)
              (h1.trans (hEq.trans h2.symm))
            simp only [Fin.mk.injEq] at hidx
            omega
          have hsub : ({w1, w2} : Finset (Fin 4)) ⊆ (pathGraph 4).neighborFinset v := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [SimpleGraph.mem_neighborFinset]
            rcases hx with rfl | rfl <;> assumption
          calc 2 = ({w1, w2} : Finset (Fin 4)).card := (Finset.card_pair hne12).symm
            _ ≤ ((pathGraph 4).neighborFinset v).card := Finset.card_le_card hsub
            _ = (pathGraph 4).degree v := SimpleGraph.card_neighborFinset_eq_degree _ _
      have hcard_tail : c.support.tail.length ≤ 2 := by
        have hsub : c.support.tail.toFinset ⊆ ({1, 2} : Finset (Fin 4)) := by
          intro v hv
          have hv_mem : v ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hv)
          have hd := hdeg2 v hv_mem
          fin_cases v
          · exact absurd hd (by decide)
          · simp
          · simp
          · exact absurd hd (by decide)
        calc c.support.tail.length
            = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hc.support_nodup).symm
          _ ≤ ({1, 2} : Finset (Fin 4)).card := Finset.card_le_card hsub
          _ = 2 := by decide
      have hlen3 := hc.three_le_length
      have hltail : c.support.tail.length = c.length := by
        rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
      omega
    refine ⟨fun u c hc => hP4 (c.map e.toHom) (hc.map e.injective), ?_⟩
    let ec : Gᶜ ↪g pathGraph 4 :=
      SimpleGraph.pathGraphFourComplIso.symm.toEmbedding.comp
        ⟨e.toEmbedding, fun {a b} => by
          change (pathGraph 4)ᶜ.Adj (e a) (e b) ↔ Gᶜ.Adj a b
          simp only [compl_adj, ne_eq, e.injective.eq_iff, e.map_rel_iff]⟩
    exact fun u c hc => hP4 (c.map ec.toHom) (hc.map ec.injective)

/-- **Fact (a)** (Section 4, `item:p4-cycle` / used in Theorems 3.9 and 4.12): a finite graph `G` is
an induced subgraph of `P₄` if and only if neither `G` nor `Gᶜ` contains an induced cycle `Cₘ`
(`m ≥ 3`). -/
theorem induced_pathGraph_four_iff_no_cycle {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nonempty (G ↪g pathGraph 4) ↔
      (∀ m ≥ 3, IsEmpty (cycleGraph m ↪g G)) ∧ (∀ m ≥ 3, IsEmpty (cycleGraph m ↪g Gᶜ)) := by
  rw [← isAcyclic_and_compl_isAcyclic_iff_induced_pathGraph_four]
  have hcyc : ∀ (H : SimpleGraph V), H.IsAcyclic ↔ ∀ m ≥ 3, IsEmpty (cycleGraph m ↪g H) := by
    intro H
    constructor
    · intro hH m hm
      refine ⟨fun e => ?_⟩
      have hwalk : ∀ k (hk : k < m),
          ∃ p : (cycleGraph m).Walk ⟨0, by omega⟩ ⟨k, hk⟩,
            p.length = k ∧
            p.support = (List.range (k + 1)).map fun t => ⟨t % m, Nat.mod_lt _ (by omega)⟩ := by
        intro k
        induction k with
        | zero =>
          intro hk
          refine ⟨.nil, rfl, ?_⟩
          simp [Nat.zero_mod]
        | succ k ih =>
          intro hk
          obtain ⟨p, hplen, hpsupp⟩ := ih (by omega)
          have hadj : (cycleGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
            rw [SimpleGraph.cycleGraph_adj']
            right
            simp only [Fin.val_sub]
            have : m - k + (k + 1) = m + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          refine ⟨p.concat hadj, by simp [hplen], ?_⟩
          rw [SimpleGraph.Walk.support_concat, hpsupp]
          conv_rhs => rw [List.range_succ, List.map_append]
          simp [Nat.mod_eq_of_lt hk]
      obtain ⟨p, hplen, hpsupp⟩ := hwalk (m - 1) (by omega)
      have hclose : (cycleGraph m).Adj ⟨m - 1, by omega⟩ ⟨0, by omega⟩ := by
        rw [SimpleGraph.cycleGraph_adj']
        right
        simp only [Fin.val_sub]
        rw [Nat.add_zero, Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt (by omega)]
      let cyc : (cycleGraph m).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
        SimpleGraph.Walk.cons hclose.symm p.reverse
      have hnodup : cyc.support.tail.Nodup := by
        simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons,
          SimpleGraph.Walk.support_reverse, hpsupp, List.nodup_reverse]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hEq
        simp only [List.mem_range] at ha hb
        have := congrArg Fin.val hEq
        simp only [Nat.mod_eq_of_lt (by omega : a < m),
          Nat.mod_eq_of_lt (by omega : b < m)] at this
        exact this
      have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by
        rw [hpsupp, List.nodup_map_iff_inj_on List.nodup_range]
        intro a ha b hb hEq
        simp only [List.mem_range] at ha hb
        have := congrArg Fin.val hEq
        simp only [Nat.mod_eq_of_lt (by omega : a < m),
          Nat.mod_eq_of_lt (by omega : b < m)] at this
        exact this)
      have hedg : s((⟨0, by omega⟩ : Fin m), ⟨m - 1, by omega⟩) ∉ p.reverse.edges := by
        intro hmem
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem
        obtain ⟨t, ht, hst⟩ := (mem_edges_iff_exists_getVert p _).mp hmem
        have hv : ∀ k (hk : k ≤ m - 1), p.getVert k = ⟨k, by omega⟩ := fun k hk => by
          rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega : k ≤ p.length)]
          simp only [hpsupp, List.getElem_map, List.getElem_range]
          ext; exact Nat.mod_eq_of_lt (by omega)
        rw [hv t (by omega), hv (t + 1) (by omega)] at hst
        rcases Sym2.eq_iff.mp hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : 0 = t := congrArg Fin.val h1
          have h2' : m - 1 = t + 1 := congrArg Fin.val h2
          omega
        · have h1' : 0 = t + 1 := congrArg Fin.val h1
          omega
      have htrail : cyc.IsTrail := by
        refine SimpleGraph.Walk.IsTrail.mk ?_
        simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
        exact ⟨hedg, hp_path.reverse.isTrail.edges_nodup⟩
      have hcyc_is : cyc.IsCycle :=
        (SimpleGraph.Walk.isCycle_def cyc).mpr ⟨htrail, by simp [cyc], hnodup⟩
      exact hH (cyc.map e.toHom) (hcyc_is.map e.injective)
    · intro hno
      by_contra hnot
      obtain ⟨m, hm, ⟨e⟩⟩ := exists_induced_cycleGraph_of_not_isAcyclic hnot
      exact (hno m hm).false e
  exact and_congr (hcyc G) (hcyc Gᶜ)

/-- Every proper induced subgraph of `P₄` is an induced subgraph of `P₃` or `P₃ᶜ` (used in
Theorem 4.13). -/
theorem proper_induced_pathGraph_four {V : Type*} {G : SimpleGraph V}
    (hsub : Nonempty (G ↪g pathGraph 4)) (hnot : IsEmpty (pathGraph 4 ↪g G)) :
    Nonempty (G ↪g pathGraph 3) ∨ Nonempty (G ↪g (pathGraph 3)ᶜ) := by
  classical
  obtain ⟨e⟩ := hsub
  have hnsurj : ¬ Function.Surjective e := by
    intro hsurj
    let iso : G ≃g pathGraph 4 :=
      { toEquiv := Equiv.ofBijective e ⟨e.injective, hsurj⟩
        map_rel_iff' := e.map_rel_iff }
    exact hnot.false iso.symm.toEmbedding
  unfold Function.Surjective at hnsurj
  push Not at hnsurj
  obtain ⟨k, hk⟩ := hnsurj
  have hmk : ∀ (H : SimpleGraph (Fin 3)) (f : Fin 4 → Fin 3),
      (∀ x y : Fin 4, x ≠ k → y ≠ k → f x = f y → x = y) →
      (∀ x y : Fin 4, x ≠ k → y ≠ k → (H.Adj (f x) (f y) ↔ (pathGraph 4).Adj x y)) →
      Nonempty (G ↪g H) := fun H f hinj hadj =>
    ⟨⟨⟨fun v => f (e v), fun a b hab => e.injective (hinj _ _ (hk a) (hk b) hab)⟩,
      fun {a b} => (hadj _ _ (hk a) (hk b)).trans e.map_rel_iff⟩⟩
  fin_cases k
  · exact .inl (hmk (pathGraph 3) ![0, 0, 1, 2] (by decide) (by decide))
  · exact .inr (hmk (pathGraph 3)ᶜ ![1, 0, 0, 2] (by decide) (by decide))
  · exact .inr (hmk (pathGraph 3)ᶜ ![0, 2, 0, 1] (by decide) (by decide))
  · exact .inl (hmk (pathGraph 3) ![0, 1, 2, 0] (by decide) (by decide))

end CycleCharacterization

end Papers.arxiv_2512_09832
